//! Literal facts for cg-pcre2's own prefilters (design 4.1 "Literals",
//! design 9 item 1): the literal strings every match starts with, the
//! longest literal string every match contains, and the units a leading
//! lookbehind puts before every match ([`behind_of`]).
//!
//! These are cg-pcre2's facts, not upstream's: no `pcre2_pattern_info` key
//! reports them, and they change no match result. The driver may use them
//! to skip start positions where they are unobservable (#187).
//!
//! The facts over-approximate what the pattern can match, at the code-unit
//! level. They are computed bottom up over the IR arena (children have
//! smaller indices than their parents), so nothing recurses (design 6
//! rule 5). Each node gets a [`Summary`]:
//!
//! - a finite set of literals ([`Lit`]), each either the whole match of
//!   the node ("exact") or a string the match starts with, or "any string";
//! - the range of its match length in code units;
//! - the string it always matches exactly, if any, else the strings it
//!   always starts and ends with and the longest string it always
//!   contains, with that string's distance range from the node's start.
//!
//! Zero-width items (anchors, `\b`, lookarounds, callouts, verbs) match the
//! empty string here, which only widens the set. Backreferences,
//! recursion, `\X` and wide classes match "any string" of their length
//! range. A conditional group is the alternation of its branches.
//! `(*ACCEPT)` can end the match anywhere, so it is "any string" for the
//! prefixes and the pattern gets no required literal. `\K` moves the
//! reported start, so a pattern with `\K` anywhere gets no facts.
//!
//! Every step is charged to a work counter ([`WORK_LIMIT`]). The work per
//! node is bounded by the set and length caps, and a pattern whose
//! analysis goes over the limit gets no facts. Strings are inline buffers
//! of at most [`MAX_LEN`] code units, and a node's summary lives in a pool
//! only until its parent has read it. Lengths use saturating (lower
//! bounds) or checked (upper bounds; overflow is unbounded) arithmetic.

use core::{fmt, slice};

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ir::{ClassSet, Condition, Ir, LookDirection, NodeId, NodeKind, VerbKind};

use crate::compile::char_units;
use crate::options::{CompileOptions, Info, NO_START_OPTIMIZE, OPTIM_START_OPTIMIZE, UTF};
use vstd::prelude::*;

verus! {

/// The most prefixes [`Literals::prefixes`] holds.
pub const MAX_PREFIXES: usize = 64;
/// The longest prefix or required literal, in code units.
pub const MAX_LEN: usize = 16;
/// A class of at most this many characters is expanded into its members.
const MAX_CLASS_EXPANSION: u32 = 8;
/// The work bound of one analysis, in steps: one per node, plus one per
/// literal built or compared. Over the bound, the facts are empty.
pub const WORK_LIMIT: u64 = 1 << 20;

/// The literal facts of a pattern (`Info::literals`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Literals {
    /// Literal strings, one of which every match starts with (at the
    /// reported match start), or `None`. At most [`MAX_PREFIXES`], each of
    /// one to [`MAX_LEN`] code units; sorted, and none is a prefix of
    /// another.
    pub prefixes: Option<Vec<Literal>>,
    /// The longest literal string every match contains, or `None`.
    pub required: Option<Required>,
    /// The code units just before every match's start, or `None`: the
    /// body of a positive lookbehind of literal characters at the head of
    /// a pattern outside UTF mode ([`behind_of`]), at most its last
    /// [`MAX_LEN`] units.
    pub behind: Option<Literal>,
}

/// A literal every match contains.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Required {
    /// The code units: one to [`MAX_LEN`] of them.
    pub bytes: Literal,
    /// The least distance of its start from the match start, in code units.
    pub min: usize,
    /// The greatest distance, `None` when unbounded.
    pub max: Option<usize>,
    /// The greatest distance on a UTF subject that was not checked, which
    /// may be invalid: `max`, but with a UTF-mode dot in the pattern (it
    /// takes any number of stray continuation units there, #361) only a
    /// fixed one (`max == min`).
    pub max_unchecked: Option<usize>,
}

/// The result of [`analyze`]: the facts and the work spent.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Analysis {
    /// The facts (empty when the work went over the limit).
    pub literals: Literals,
    /// The steps charged, at most the limit.
    pub steps: u64,
}

/// Fills `info.literals`. Runs after the study (`analysis::run`).
pub fn run(ir: &Ir, options: &CompileOptions, info: &mut Info)
    ensures
        final(info).all_options == old(info).all_options,
{
    info.literals = analyze(ir, options, WORK_LIMIT).literals;
}

/// Computes the literal facts of `ir` within `limit` steps.
///
/// The facts are empty when start-of-match optimization is off
/// (`PCRE2_NO_START_OPTIMIZE`, `(*NO_START_OPT)` or the optimization
/// flags), as the study's are, and when the pattern has `\K` ([`off`]).
pub fn analyze(ir: &Ir, options: &CompileOptions, limit: u64) -> Analysis {
    if off(ir, options) {
        return Analysis { literals: Literals::default(), steps: 0 };
    }
    analyze_on(ir, limit)
}

/// Whether start-of-match optimization is off for `ir`, so that its
/// literal facts are empty ([`analyze`]).
pub fn off(ir: &Ir, options: &CompileOptions) -> bool {
    ir.options.compile & NO_START_OPTIMIZE != 0
        || options.optimization_flags & OPTIM_START_OPTIMIZE == 0
        || ir.facts.has_reset_match_start
}

/// [`analyze`] for a pattern that [`off`] has passed: the facts the
/// prefilter's build computes for a pattern that left them to it
/// (`engine::compile`).
pub fn analyze_on(ir: &Ir, limit: u64) -> Analysis {
    let mut work = Work { steps: 0, limit };
    let literals = walk(ir, &mut work).unwrap_or_default();
    Analysis {
        literals,
        steps: work.steps,
    }
}

/// The step counter.
struct Work {
    steps: u64,
    limit: u64,
}

impl Work {
    /// Charges `n` steps; `None` when that goes over the limit.
    fn charge(&mut self, n: usize) -> Option<()> {
        let n = u64::try_from(n).ok()?;
        let steps = self.steps.checked_add(n)?;
        if steps > self.limit {
            return None;
        }
        self.steps = steps;
        Some(())
    }
}

/// A string of at most [`MAX_LEN`] code units, stored inline.
///
/// The units past the length are zero, so equality is that of the strings.
/// The derived order is by length, then content.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Literal {
    len: u8,
    buf: [u8; MAX_LEN],
}

impl fmt::Debug for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.render().as_str())
    }
}

impl Literal {
    /// The text `Debug` prints: `b"..."`, the code units as
    /// `<[u8]>::escape_ascii` prints them.
    fn render(&self) -> String {
        let bytes = self.as_bytes();
        let mut out = String::new();
        out.push_str("b\"");
        let mut i: usize = 0;
        while i < bytes.len()
            decreases bytes@.len() - i,
        {
            push_escaped(&mut out, bytes[i]);
            i += 1;
        }
        out.push('"');
        out
    }
}

/// Appends `b` as `u8::escape_ascii` prints it: `\t`, `\r`, `\n`, `\\`,
/// `\'` and `\"`, other printable ASCII as itself, anything else as `\xHH`.
fn push_escaped(out: &mut String, b: u8) {
    match b {
        b'\t' => out.push_str("\\t"),
        b'\r' => out.push_str("\\r"),
        b'\n' => out.push_str("\\n"),
        b'\\' => out.push_str("\\\\"),
        b'\'' => out.push_str("\\'"),
        b'"' => out.push_str("\\\""),
        0x20..=0x7e => out.push(char::from(b)),
        _ => {
            out.push_str("\\x");
            out.push(hex_digit(b / 16));
            out.push(hex_digit(b % 16));
        },
    }
}

/// The digit `d`, below 16, in lowercase hexadecimal.
fn hex_digit(d: u8) -> char
    requires
        d < 16,
{
    char::from(
        if d < 10 {
            b'0' + d
        } else {
            b'a' + (d - 10)
        },
    )
}

impl Literal {
    exec const EMPTY: Literal = Literal {
        len: 0,
        buf: [0; MAX_LEN],
    };

    /// The length is at most [`MAX_LEN`].
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.len <= MAX_LEN
    }

    /// The number of code units.
    pub closed spec fn spec_len(&self) -> nat {
        self.len as nat
    }

    /// The literal `s`, or `None` when it is longer than [`MAX_LEN`].
    pub fn new(s: &[u8]) -> Option<Literal> {
        let mut l = Literal::EMPTY;
        l.push(s).then_some(l)
    }

    /// The code units.
    pub fn as_bytes(&self) -> (r: &[u8])
        ensures
            r@.len() == self.spec_len(),
            self.spec_len() <= MAX_LEN,
    {
        proof {
            use_type_invariant(self);
        }
        self.buf.get(..self.len()).unwrap_or(&[])
    }

    fn as_slice(&self) -> (r: &[u8])
        ensures
            r@.len() == self.spec_len(),
            self.spec_len() <= MAX_LEN,
    {
        self.as_bytes()
    }

    /// The number of code units.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.spec_len(),
            r <= MAX_LEN,
    {
        proof {
            use_type_invariant(self);
        }
        usize::from(self.len)
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r <==> self.spec_len() == 0,
    {
        self.len == 0
    }

    fn set_len(&mut self, n: usize)
        ensures
            final(self).len == if n <= MAX_LEN { n } else { MAX_LEN },
    {
        self.len = u8::try_from(n.min(MAX_LEN)).unwrap_or(0);
    }

    /// Appends as much of `s` as fits; `false` when not all of it did.
    fn push(&mut self, s: &[u8]) -> bool {
        let at = self.len();
        let n = s.len().min(MAX_LEN - at);
        if let (Some(dst), Some(src)) = (self.buf.get_mut(at..at + n), s.get(..n)) {
            dst.copy_from_slice(src);
            self.set_len(at + n);
        }
        n == s.len()
    }

    /// Keeps the first `n` units.
    fn truncate(&mut self, n: usize)
        ensures
            final(self).len == if n < old(self).len { n } else { old(self).len as usize },
    {
        if n < self.len() {
            if let Some(rest) = self.buf.get_mut(n..) {
                rest.fill(0);
            }
            self.set_len(n);
        }
    }

    /// Drops the first `n` units.
    fn drop_front(&mut self, n: usize) {
        let len = self.len();
        let n = n.min(len);
        self.buf.copy_within(n..len, 0);
        let keep = len - n;
        if let Some(rest) = self.buf.get_mut(keep..) {
            rest.fill(0);
        }
        self.set_len(keep);
    }

    /// Keeps the longest common prefix with `other`.
    fn common_prefix(&mut self, other: &Literal) {
        // The leading units that agree (a `zip`, `take_while`, `count`).
        let (a, b) = (self.as_slice(), other.as_slice());
        let mut n = 0;
        while n < a.len() && n < b.len() && a.get(n) == b.get(n)
            invariant
                n <= a@.len(),
                n <= b@.len(),
            decreases a@.len() - n,
        {
            n += 1;
        }
        self.truncate(n);
    }

    /// Keeps the longest common suffix with `other`.
    fn common_suffix(&mut self, other: &Literal) {
        // The trailing units that agree (a `rev`, `zip`, `take_while`,
        // `count`).
        let (a, b) = (self.as_slice(), other.as_slice());
        let mut n = 0;
        while n < a.len() && n < b.len() && a.get(a.len() - 1 - n) == b.get(b.len() - 1 - n)
            invariant
                n <= a@.len(),
                n <= b@.len(),
            decreases a@.len() - n,
        {
            n += 1;
        }
        self.drop_front(self.len() - n);
    }
}

/// The last [`MAX_LEN`] units of `a` followed by `b`, and whether that is
/// all of them.
fn join_tail(a: Literal, b: Literal) -> (r: (Literal, bool))
    ensures
        r.1 <==> a.spec_len() + b.spec_len() <= MAX_LEN,
{
    let total = a.len() + b.len();
    let mut out = a;
    let all = total <= MAX_LEN;
    if !all {
        out.drop_front(total - MAX_LEN);
    }
    out.push(b.as_slice());
    (out, all)
}

/// A literal of a node's set: the whole match (`exact`) or a string the
/// match starts with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Lit {
    bytes: Literal,
    exact: bool,
}

/// A node's set of literals.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
enum LitSet {
    /// Any string.
    Any,
    One(Lit),
    /// Sorted and deduplicated.
    Many(Vec<Lit>),
}

impl LitSet {
    /// Exactly the empty string.
    exec const EMPTY: LitSet = LitSet::One(Lit {
        bytes: Literal::EMPTY,
        exact: true,
    });

    fn lits(&self) -> Option<&[Lit]> {
        match self {
            LitSet::Any => None,
            LitSet::One(l) => Some(slice::from_ref(l)),
            LitSet::Many(v) => Some(v),
        }
    }

    /// A copy of the set, or `None` when memory runs out, where a `clone`
    /// would abort.
    fn copy(&self) -> Option<LitSet> {
        match self {
            LitSet::Any => Some(LitSet::Any),
            LitSet::One(l) => Some(LitSet::One(*l)),
            LitSet::Many(v) => Some(LitSet::Many(crate::vm::verify::copy_vec(v.as_slice())?)),
        }
    }

    fn one(l: Lit) -> LitSet {
        if !l.exact && l.bytes.is_empty() {
            LitSet::Any
        } else {
            LitSet::One(l)
        }
    }

    /// Sorts and deduplicates `lits`. A set holding "starts with the empty
    /// string" is any string.
    // Verus does not take `if let` chains, so the nested `if`s stay.
    #[allow(clippy::collapsible_if)]
    fn from_vec(mut lits: Vec<Lit>) -> LitSet {
        lits.sort_unstable();
        dedup(&mut lits);
        if lits.iter().any(|l| !l.exact && l.bytes.is_empty()) {
            return LitSet::Any;
        }
        // One literal, or a set (a slice-pattern match).
        if lits.len() == 1 {
            if let Some(&l) = lits.first() {
                return LitSet::One(l);
            }
        }
        LitSet::Many(lits)
    }

    /// No literal can be extended.
    fn closed(&self) -> bool {
        self.lits().is_none_or(|ls| ls.iter().all(|l| !l.exact))
    }

    fn make_inexact(&mut self) {
        match self {
            LitSet::Any => {}
            LitSet::One(l) => {
                l.exact = false;
                *self = LitSet::one(*l);
            }
            LitSet::Many(v) => {
                // Each literal in turn (an `iter_mut` loop).
                let mut i = 0;
                while i < v.len()
                    decreases v@.len() - i,
                {
                    v[i].exact = false;
                    i += 1;
                }
                *self = LitSet::from_vec(core::mem::take(v));
            }
        }
    }
}

/// `Vec::dedup`: drops, in place, each element equal to the one kept
/// before it.
fn dedup<T: PartialEq + Copy>(v: &mut Vec<T>)
    ensures
        final(v)@.len() <= old(v)@.len(),
        forall|i: int| 0 <= i < final(v)@.len() ==> old(v)@.contains(#[trigger] final(v)@[i]),
{
    let ghost s = v@;
    let n = v.len();
    // `v[..w]` is what `Vec::dedup` keeps of `s[..r]`.
    let mut w: usize = 0;
    let mut r: usize = 0;
    while r < n
        invariant
            w <= r <= n == v@.len() == s.len(),
            forall|k: int| 0 <= k < w ==> s.contains(#[trigger] v@[k]),
            forall|k: int| r <= k < n ==> #[trigger] v@[k] == s[k],
        decreases n - r,
    {
        let x = v[r];
        if w == 0 || !(x == v[w - 1]) {
            proof {
                assert(s[r as int] == x);
            }
            v[w] = x;
            w += 1;
        }
        r += 1;
    }
    v.truncate(w);
}

} // verus!

verus! {

/// The literals of `acc` followed by `next`. Exact literals are extended
/// by each of `next`'s; when that would make the set too large, they are
/// cut where they are (made inexact) instead.
// Verus does not take `if let` chains, so the nested `if`s stay.
#[allow(clippy::collapsible_if)]
fn cross(mut acc: LitSet, next: &LitSet, work: &mut Work) -> Option<LitSet> {
    if acc.closed() || *next == LitSet::EMPTY {
        return Some(acc);
    }
    let Some(next) = next.lits() else {
        acc.make_inexact();
        return Some(acc);
    };
    let extend = |l: &Lit, n: &Lit| {
        let mut bytes = l.bytes;
        let all = bytes.push(n.bytes.as_slice());
        Lit {
            bytes,
            exact: n.exact && all,
        }
    };
    // A set followed by one literal: its exact literals are extended where
    // they are, which needs no second set.
    let mut acc = match acc {
        LitSet::Many(mut v) if next.len() == 1 && v.len() <= MAX_PREFIXES => {
            let Some(n) = next.first() else {
                return Some(LitSet::Many(v));
            };
            work.charge(v.len())?;
            let mut i = 0;
            while i < v.len()
                invariant
                    forall|a: &Lit, b: &Lit| extend.requires((a, b)),
                decreases v@.len() - i,
            {
                if v[i].exact {
                    let e = extend(&v[i], n);
                    v[i] = e;
                }
                i += 1;
            }
            return Some(LitSet::from_vec(v));
        },
        other => other,
    };
    let Some(cur) = acc.lits() else {
        return Some(acc);
    };
    // One literal on each side (a slice-pattern match).
    if cur.len() == 1 && next.len() == 1 {
        if let (Some(l), Some(n)) = (cur.first(), next.first()) {
            work.charge(1)?;
            return Some(LitSet::one(extend(l, n)));
        }
    }
    // The exact literals (a `filter(..).count()`).
    let mut exact = 0usize;
    let mut i = 0;
    while i < cur.len()
        invariant
            i <= cur@.len(),
            exact <= i,
        decreases cur@.len() - i,
    {
        if cur[i].exact {
            exact += 1;
        }
        i += 1;
    }
    let total = exact.checked_mul(next.len()).and_then(|n| n.checked_add(cur.len() - exact));
    let Some(total) = total.filter(|&n| n <= MAX_PREFIXES) else {
        acc.make_inexact();
        return Some(acc);
    };
    work.charge(total)?;
    // Room for `total`, which is how many the loop pushes; the proof does
    // not count them, so each push still follows `reserve_one`. Out of
    // memory gives up on the facts, as going over the work limit does.
    let mut out = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut out, total).ok()?;
    // Each literal in turn, an exact one extended by each of `next`'s (a
    // `for` loop with an `extend(..map(..))`).
    let mut i = 0;
    while i < cur.len()
        invariant
            forall|a: &Lit, b: &Lit| extend.requires((a, b)),
        decreases cur@.len() - i,
    {
        let l = &cur[i];
        if l.exact {
            let mut j = 0;
            while j < next.len()
                invariant
                    forall|a: &Lit, b: &Lit| extend.requires((a, b)),
                decreases next@.len() - j,
            {
                let e = extend(l, &next[j]);
                crate::budget::reserve_one(&mut out).ok()?;
                crate::budget::push_within(&mut out, e);
                j += 1;
            }
        } else {
            crate::budget::reserve_one(&mut out).ok()?;
            crate::budget::push_within(&mut out, *l);
        }
        i += 1;
    }
    Some(LitSet::from_vec(out))
}

/// The union of several sets, built one literal at a time into a sorted
/// set of at most [`MAX_PREFIXES`]. When it grows past that, its longest
/// literals are cut (made inexact) until it fits, and later literals are
/// cut to the same length as they arrive. A set that only fits as the
/// empty string is any string.
struct Union {
    lits: Vec<Lit>,
    cap: usize,
}

impl Union {
    /// Every literal is at most `cap` units long.
    spec fn capped(&self) -> bool {
        forall|k: int| 0 <= k < self.lits@.len() ==> #[trigger] self.lits@[k].bytes.spec_len() <= self.cap
    }

    fn new() -> (u: Union)
        ensures
            u.capped(),
    {
        Union {
            lits: Vec::new(),
            cap: MAX_LEN,
        }
    }

    /// Adds `lits`; `Some(false)` when the union became any string.
    fn add(&mut self, lits: &[Lit], work: &mut Work) -> Option<bool>
        requires
            old(self).capped(),
        ensures
            final(self).capped(),
    {
        // Each literal in turn (a `for &l in lits` loop).
        let mut k = 0;
        while k < lits.len()
            invariant
                self.capped(),
            decreases lits@.len() - k,
        {
            work.charge(1)?;
            let mut l = lits[k];
            if l.bytes.len() > self.cap {
                l.bytes.truncate(self.cap);
                l.exact = false;
            }
            if !l.exact && l.bytes.is_empty() {
                return Some(false);
            }
            if let Err(i) = self.lits.binary_search(&l) {
                // Out of memory gives up on the facts, as going over the
                // work limit does.
                crate::budget::reserve_one(&mut self.lits).ok()?;
                crate::budget::insert_within(&mut self.lits, i, l);
            }
            while self.lits.len() > MAX_PREFIXES
                invariant
                    self.capped(),
                decreases self.cap,
            {
                // The longest literal (a `map(..).max()`).
                let mut longest = 0;
                let mut j = 0;
                while j < self.lits.len()
                    invariant
                        self.capped(),
                        longest <= self.cap,
                    decreases self.lits@.len() - j,
                {
                    let n = self.lits[j].bytes.len();
                    if n > longest {
                        longest = n;
                    }
                    j += 1;
                }
                if longest <= 1 {
                    return Some(false);
                }
                work.charge(self.lits.len())?;
                self.cap = longest - 1;
                // Each literal cut to the cap (a `for l in &mut self.lits`
                // loop).
                let mut j = 0;
                while j < self.lits.len()
                    invariant
                        j <= self.lits@.len(),
                        forall|m: int| 0 <= m < j ==> #[trigger] self.lits@[m].bytes.spec_len() <= self.cap,
                    decreases self.lits@.len() - j,
                {
                    let mut l = self.lits[j];
                    if l.bytes.len() > self.cap {
                        l.bytes.truncate(self.cap);
                        l.exact = false;
                        self.lits[j] = l;
                    }
                    j += 1;
                }
                self.lits.sort_unstable();
                dedup(&mut self.lits);
            }
            k += 1;
        }
        Some(true)
    }

    fn finish(self, any: bool) -> LitSet {
        if any {
            LitSet::Any
        } else {
            LitSet::from_vec(self.lits)
        }
    }
}

} // verus!

verus! {

/// A length range in code units; `hi` `None` is unbounded. A `lo` that
/// saturates is still a lower bound, and an `hi` that would overflow is
/// unbounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Len {
    lo: u32,
    hi: Option<u32>,
}

impl Len {
    const ANY: Len = Len { lo: 0, hi: None };

    const fn fixed(n: u32) -> Len {
        Len { lo: n, hi: Some(n) }
    }

    const fn range(lo: u32, hi: u32) -> Len {
        Len { lo, hi: Some(hi) }
    }

    fn add(self, other: Len) -> Len {
        Len {
            lo: self.lo.saturating_add(other.lo),
            hi: add_hi(self.hi, other.hi),
        }
    }
}

fn add_hi(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    a?.checked_add(b?)
}

/// A string length (at most [`MAX_LEN`]) as a distance.
fn units(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// A string every match of a node contains, at a distance range from the
/// node's start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Req {
    bytes: Literal,
    min: u32,
    max: Option<u32>,
}

impl Req {
    fn at(bytes: Literal, at: Len) -> Req {
        Req {
            bytes,
            min: at.lo,
            max: at.hi,
        }
    }

    /// Moved by a start range `at`.
    fn shifted(self, at: Len) -> Req {
        Req {
            bytes: self.bytes,
            min: at.lo.saturating_add(self.min),
            max: add_hi(at.hi, self.max),
        }
    }
}

} // verus!

verus! {

/// Keeps the better of `best` and `cand`: the longer, then the one with
/// the smaller greatest distance, then the smaller least distance.
fn consider(best: &mut Option<Req>, cand: Option<Req>) {
    let Some(cand) = cand else { return };
    if cand.bytes.is_empty() {
        return;
    }
    // Whether `a` ranks before `b`: the order of `(Reverse(len),
    // max.is_none(), max.unwrap_or(0), min)` (a tuple comparison).
    let before = |a: &Req, b: &Req| -> bool {
        let (al, bl) = (a.bytes.len(), b.bytes.len());
        if al != bl {
            return al > bl;
        }
        let (an, bn) = (a.max.is_none(), b.max.is_none());
        if an != bn {
            return !an;
        }
        let (am, bm) = (a.max.unwrap_or(0), b.max.unwrap_or(0));
        if am != bm {
            return am < bm;
        }
        a.min < b.min
    };
    if best.as_ref().is_none_or(|b| before(&cand, b)) {
        *best = Some(cand);
    }
}

} // verus!

verus! {

/// What the analysis knows about one node.
#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Summary {
    /// A set of one exact literal means every match is exactly that
    /// string ([`Summary::exactly`]); the fields below are then unused.
    seq: LitSet,
    len: Len,
    /// Every match starts with this.
    prefix: Literal,
    /// Every match ends with this.
    suffix: Literal,
    /// Every match contains this.
    required: Option<Req>,
}

/// "Any string": a missing child.
exec static ANY: Summary = Summary::any(Len::ANY);
/// The empty string: a missing "no" branch.
exec static EMPTY: Summary = Summary::fixed(Literal::EMPTY);

impl Summary {
    /// Matches exactly `bytes`.
    const fn fixed(bytes: Literal) -> Summary {
        Summary {
            seq: LitSet::One(Lit { bytes, exact: true }),
            len: Len::fixed(bytes.len as u32),
            prefix: Literal::EMPTY,
            suffix: Literal::EMPTY,
            required: None,
        }
    }

    /// Any string of length `len`.
    const fn any(len: Len) -> Summary {
        Summary {
            seq: LitSet::Any,
            len,
            prefix: Literal::EMPTY,
            suffix: Literal::EMPTY,
            required: None,
        }
    }

    /// The string every match is exactly, if there is one.
    fn exactly(&self) -> Option<Literal> {
        match self.seq {
            LitSet::One(l) if l.exact => Some(l.bytes),
            _ => None,
        }
    }

    fn prefix(&self) -> Literal {
        self.exactly().unwrap_or(self.prefix)
    }

    fn suffix(&self) -> Literal {
        self.exactly().unwrap_or(self.suffix)
    }

    /// The suffix as a required string, for a node that starts at `at`.
    fn suffix_at(&self, at: Len) -> Option<Req> {
        let s = self.suffix();
        if s.is_empty() {
            return None;
        }
        let end = at.add(self.len);
        Some(Req {
            bytes: s,
            min: end.lo.saturating_sub(units(s.len())),
            max: end.hi.and_then(|h| h.checked_sub(units(s.len()))),
        })
    }
}


impl Summary {
    /// The best string every match contains: the recorded one, the prefix
    /// or the suffix.
    fn required(&self) -> Option<Req> {
        if let Some(f) = self.exactly() {
            return (!f.is_empty()).then(|| Req::at(f, Len::fixed(0)));
        }
        let mut best = self.required;
        consider(&mut best, Some(Req::at(self.prefix, Len::fixed(0))));
        consider(&mut best, self.suffix_at(Len::fixed(0)));
        best
    }
}

/// The summaries of nodes whose parent has not read them yet.
struct Pool {
    /// Each summary, with the next free entry when it is free.
    items: Vec<(Summary, usize)>,
    /// The first free entry of `items`, or `usize::MAX`.
    free: usize,
    /// For each node, its index in `items`, or `usize::MAX`.
    slot: Vec<usize>,
}

impl Pool {
    /// The summary of node `id`; "any string" for a node already released
    /// (one seen twice) or a bad id.
    fn get(&self, id: NodeId) -> &Summary {
        self.slot
            .get(id.index())
            .and_then(|&i| self.items.get(i))
            .map_or(&ANY, |(s, _)| s)
    }

    // Verus does not take `if let` chains, so the nested `if`s stay.
    #[allow(clippy::collapsible_if)]
    fn release(&mut self, id: NodeId) {
        // (A let chain.)
        if let Some(s) = self.slot.get_mut(id.index()) {
            if let Some((_, next)) = self.items.get_mut(*s) {
                *next = self.free;
                self.free = *s;
                *s = usize::MAX;
            }
        }
    }

    /// Stores the summary of the next node; `None` when memory runs out.
    /// `walk` reserves a slot per node up front, but the proof does not
    /// count the nodes, so each push follows `reserve_one`.
    fn push(&mut self, s: Summary) -> Option<()> {
        let i = match self.items.get_mut(self.free) {
            Some(item) => {
                let i = self.free;
                self.free = item.1;
                *item = (s, usize::MAX);
                i
            }
            None => {
                crate::budget::reserve_one(&mut self.items).ok()?;
                crate::budget::push_within(&mut self.items, (s, usize::MAX));
                self.items.len() - 1
            }
        };
        crate::budget::reserve_one(&mut self.slot).ok()?;
        crate::budget::push_within(&mut self.slot, i);
        Some(())
    }

    /// Gives the next node the summary of `child`; `None` when memory runs
    /// out.
    fn alias(&mut self, child: NodeId) -> Option<()> {
        // (A `map_or` over `get_mut`.)
        let i = match self.slot.get_mut(child.index()) {
            Some(s) => core::mem::replace(s, usize::MAX),
            None => usize::MAX,
        };
        crate::budget::reserve_one(&mut self.slot).ok()?;
        crate::budget::push_within(&mut self.slot, i);
        Some(())
    }
}

} // verus!

verus! {

/// The children a concatenation or an alternation reads, in order: nodes
/// in the pool, or a conditional's two branches.
#[derive(Clone, Copy)]
enum Kids<'a> {
    Nodes(&'a Pool, &'a [NodeId]),
    Two(&'a Summary, &'a Summary),
}

impl<'a> Kids<'a> {
    spec fn spec_len(&self) -> nat {
        match self {
            Kids::Nodes(_, ids) => ids@.len(),
            Kids::Two(..) => 2,
        }
    }

    fn len(&self) -> (r: usize)
        ensures
            r == self.spec_len(),
    {
        match self {
            Kids::Nodes(_, ids) => ids.len(),
            Kids::Two(..) => 2,
        }
    }

    /// Child `i`; "any string" past the end.
    fn get(&self, i: usize) -> &'a Summary {
        match self {
            Kids::Nodes(pool, ids) => match ids.get(i) {
                Some(&id) => pool.get(id),
                None => &ANY,
            },
            Kids::Two(a, b) => if i == 0 {
                a
            } else {
                b
            },
        }
    }
}

/// The analysis proper; `None` when the work goes over the limit.
// A `match` for `max_unchecked`, not `Option::filter`, whose closure
// Verus does not specify.
#[allow(clippy::manual_filter)]
fn walk(ir: &Ir, work: &mut Work) -> Option<Literals> {
    let utf = ir.options.compile & UTF != 0;
    // One character: a code unit, or one to four in UTF-8.
    let char_len = if utf {
        Len::range(1, 4)
    } else {
        Len::fixed(1)
    };
    // A UTF-mode dot: `.`, `\N`, or an item the VM runs as one (#375).
    let mut dot = false;
    let mut pool = Pool { items: Vec::new(), free: usize::MAX, slot: Vec::new() };
    pool.slot.try_reserve(ir.nodes.len()).ok()?;
    // Few summaries are live at once; growing past this is rare.
    pool.items.try_reserve(ir.nodes.len().min(32)).ok()?;
    // Each node in turn (a `for node in &ir.nodes` loop).
    let mut k = 0;
    while k < ir.nodes.len()
        decreases ir.nodes@.len() - k,
    {
        let node = &ir.nodes[k];
        k += 1;
        work.charge(1)?;
        let s = match &node.kind {
            NodeKind::Empty
            | NodeKind::Assertion(_)
            | NodeKind::Callout(_)
            | NodeKind::ScanSubstring { .. } => Summary::fixed(Literal::EMPTY),
            NodeKind::Lookaround(l) => {
                pool.release(l.child);
                Summary::fixed(Literal::EMPTY)
            },
            NodeKind::Verb(v) if v.kind == VerbKind::Accept => Summary::any(Len::fixed(0)),
            NodeKind::Verb(_) => Summary::fixed(Literal::EMPTY),
            NodeKind::ResetMatchStart => Summary::any(Len::fixed(0)),
            NodeKind::Literal(c) => match encode(*c, utf) {
                Some(b) => Summary::fixed(b),
                None => Summary::any(char_len),
            },
            NodeKind::CaselessLiteral(cc) => {
                // The character, then its other cases (a `once(..).chain(..)`).
                chars_summary(
                    &[cc.c],
                    &cc.others,
                    cc.others.len().saturating_add(1),
                    utf,
                    char_len,
                    work,
                )?
            },
            NodeKind::Class(set) => {
                dot = dot || utf && crate::compile::utf_allany(ir, NodeId::new(k - 1), &node.kind);
                class_summary(set, utf, char_len, work)?
            },
            NodeKind::Property(_) => {
                dot = dot || utf && crate::compile::utf_allany(ir, NodeId::new(k - 1), &node.kind);
                Summary::any(char_len)
            },
            NodeKind::AnyChar | NodeKind::AnyNotNewline => {
                dot = dot || utf;
                Summary::any(char_len)
            },
            NodeKind::AnyCodeUnit => Summary::any(Len::fixed(1)),
            NodeKind::AnyNewline => Summary::any(
                if utf {
                    Len::range(1, 4)
                } else {
                    Len::range(1, 2)
                },
            ),
            NodeKind::ExtendedGrapheme => Summary::any(Len { lo: 1, hi: None }),
            NodeKind::Backref(_) | NodeKind::Recurse(_) => Summary::any(Len::ANY),
            NodeKind::Group(child)
            | NodeKind::Capture { child, .. }
            | NodeKind::Atomic(child)
            | NodeKind::ScriptRun { child, .. } => {
                pool.alias(*child)?;
                continue;
            },
            NodeKind::Concat(items) => {
                let s = concat(Kids::Nodes(&pool, items), work)?;
                release_all(&mut pool, items);
                s
            },
            NodeKind::Alternation(items) => {
                let s = alternation(Kids::Nodes(&pool, items), work)?;
                release_all(&mut pool, items);
                s
            },
            NodeKind::Conditional(cond) => {
                if let Condition::Assertion { callout, assertion } = &cond.cond {
                    if let Some(c) = callout {
                        pool.release(*c);
                    }
                    pool.release(*assertion);
                }
                let s = if matches!(cond.cond, Condition::Define) {
                    // Never true: the group matches the empty string.
                    Summary::fixed(Literal::EMPTY)
                } else {
                    let no = match cond.no {
                        Some(n) => pool.get(n),
                        None => &EMPTY,
                    };
                    alternation(Kids::Two(pool.get(cond.yes), no), work)?
                };
                pool.release(cond.yes);
                if let Some(n) = cond.no {
                    pool.release(n);
                }
                s
            },
            NodeKind::Repeat(r) => {
                let s = repeat(pool.get(r.child), r.min, r.max, work)?;
                pool.release(r.child);
                s
            },
        };
        pool.push(s)?;
    }
    let root = pool.get(ir.root);
    let required = if ir.facts.has_accept {
        None
    } else {
        match root.required() {
            Some(r) => {
                let min = usize::try_from(r.min).unwrap_or(usize::MAX);
                let max = r.max.and_then(|m: u32| usize::try_from(m).ok());
                let max_unchecked = match max {
                    Some(m) => if dot && m != min {
                        None
                    } else {
                        Some(m)
                    },
                    None => None,
                };
                Some(Required { bytes: r.bytes, min, max, max_unchecked })
            },
            None => None,
        }
    };
    Some(Literals { prefixes: prefixes(&root.seq, work)?, required, behind: behind_of(ir) })
}

/// The units a match is always preceded by: the body of a positive
/// lookbehind that is the pattern or the first item of its top-level
/// sequence, when that body is a string of literal characters, outside
/// UTF mode (where such a lookbehind holds exactly when those units come
/// before the position). At most its last [`MAX_LEN`] units.
fn behind_of(ir: &Ir) -> Option<Literal> {
    if ir.options.compile & UTF != 0 {
        return None;
    }
    let first = match &ir.get(ir.root)?.kind {
        NodeKind::Concat(items) => *items.first()?,
        _ => ir.root,
    };
    let look = match &ir.get(first)?.kind {
        NodeKind::Lookaround(l) => l,
        _ => return None,
    };
    if look.direction != LookDirection::Behind || look.negated {
        return None;
    }
    let mut units: Vec<u8> = Vec::new();
    match &ir.get(look.child)?.kind {
        NodeKind::Literal(c) => units.push(u8::try_from(*c).ok()?),
        NodeKind::Concat(items) => {
            let mut k = 0;
            while k < items.len()
                decreases items@.len() - k,
            {
                match &ir.get(items[k])?.kind {
                    NodeKind::Literal(c) => units.push(u8::try_from(*c).ok()?),
                    _ => return None,
                }
                k += 1;
            }
        },
        _ => return None,
    }
    let from = if units.len() > MAX_LEN {
        units.len() - MAX_LEN
    } else {
        0
    };
    let lit = Literal::new(units.get(from..)?)?;
    if lit.is_empty() {
        None
    } else {
        Some(lit)
    }
}

/// Releases each of `items` (an `items.iter().for_each(..)`).
fn release_all(pool: &mut Pool, items: &[NodeId]) {
    let mut i = 0;
    while i < items.len()
        decreases items@.len() - i,
    {
        pool.release(items[i]);
        i += 1;
    }
}

/// One of the characters `head` then `rest`, or any character when one has
/// no encoding.
fn chars_summary(
    head: &[u32],
    rest: &[u32],
    count: usize,
    utf: bool,
    char_len: Len,
    work: &mut Work,
) -> Option<Summary> {
    // Room for `count`, the callers' bound on the characters; the proof
    // does not tie it to the loop, so each push still follows
    // `reserve_one`. Out of memory gives up on the facts, as going over
    // the work limit does.
    let mut lits = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut lits, count).ok()?;
    let mut len = Len::fixed(0);
    let (mut prefix, mut suffix) = (Literal::EMPTY, Literal::EMPTY);
    // Each character in turn (a `for c in chars` loop).
    let total = head.len().saturating_add(rest.len());
    let mut i = 0;
    while i < total
        decreases total - i,
    {
        let c = if i < head.len() {
            head[i]
        } else {
            rest.get(i - head.len()).copied().unwrap_or(0)
        };
        i += 1;
        work.charge(1)?;
        let Some(b) = encode(c, utf) else {
            return Some(Summary::any(char_len));
        };
        if lits.is_empty() {
            len = Len::fixed(units(b.len()));
            prefix = b;
            suffix = b;
        } else {
            len.lo = len.lo.min(units(b.len()));
            len.hi = len.hi.map(|h: u32| h.max(units(b.len())));
            prefix.common_prefix(&b);
            suffix.common_suffix(&b);
        }
        crate::budget::reserve_one(&mut lits).ok()?;
        crate::budget::push_within(&mut lits, Lit { bytes: b, exact: true });
    }
    let seq = LitSet::from_vec(lits);
    Some(
        match seq {
            LitSet::One(l) => Summary::fixed(l.bytes),
            LitSet::Many(ref v) if !v.is_empty() => {
                let mut s = Summary { seq, len, prefix, suffix, required: None };
                s.required = s.required();
                s
            },
            _ => Summary::any(char_len),
        },
    )
}

/// A class: its members when it is a small positive set of ranges, else
/// any character in its length range.
fn class_summary(set: &ClassSet, utf: bool, char_len: Len, work: &mut Work) -> Option<Summary> {
    if set.negated || !set.props.is_empty() {
        return Some(Summary::any(char_len));
    }
    let (Some(first), Some(last)) = (set.ranges.first(), set.ranges.last()) else {
        return Some(Summary::any(char_len));
    };
    let mut count: u32 = 0;
    // (A `for &(lo, hi) in &set.ranges` loop.)
    let mut k = 0;
    while k < set.ranges.len()
        decreases set.ranges@.len() - k,
    {
        let (lo, hi) = set.ranges[k];
        count = count.saturating_add(hi.saturating_sub(lo).saturating_add(1));
        k += 1;
    }
    if count > MAX_CLASS_EXPANSION {
        // UTF-8 lengths grow with the code point.
        let len = match (encode(first.0, utf), encode(last.1, utf)) {
            (Some(a), Some(b)) => Len::range(units(a.len()), units(b.len())),
            _ => char_len,
        };
        return Some(Summary::any(len));
    }
    // The members, at most `MAX_CLASS_EXPANSION` of them (a
    // `flat_map(|&(lo, hi)| lo..=hi)`).
    let mut members = [0u32; MAX_CLASS_EXPANSION as usize];
    let mut n = 0usize;
    let mut k = 0;
    while k < set.ranges.len()
        invariant
            n <= MAX_CLASS_EXPANSION,
        decreases set.ranges@.len() - k,
    {
        let (lo, hi) = set.ranges[k];
        let mut c = lo;
        while c <= hi && n < members.len()
            invariant
                n <= MAX_CLASS_EXPANSION,
            decreases hi - c + 1,
        {
            members[n] = c;
            n += 1;
            if c == hi {
                break;
            }
            c += 1;
        }
        k += 1;
    }
    chars_summary(
        members.get(..n).unwrap_or_default(),
        &[],
        MAX_CLASS_EXPANSION as usize,
        utf,
        char_len,
        work,
    )
}

// Verus does not take `if let` chains, so the nested `if`s stay.
#[allow(clippy::collapsible_if)]
fn concat(children: Kids<'_>, work: &mut Work) -> Option<Summary> {
    let mut seq = LitSet::EMPTY;
    let mut len = Len::fixed(0);
    let mut best: Option<Req> = None;
    // The string that ends where the next child starts.
    let mut run: Option<Req> = None;
    let mut prefix = Literal::EMPTY;
    let mut prefix_open = true;
    // Each child in turn (a `for c in children.clone()` loop).
    let mut k = 0;
    while k < children.len()
        decreases children.spec_len() - k,
    {
        let c = children.get(k);
        k += 1;
        work.charge(1)?;
        seq = cross(seq, &c.seq, work)?;
        match c.exactly() {
            Some(f) => {
                if prefix_open && !prefix.push(f.as_slice()) {
                    prefix_open = false;
                }
                if !f.is_empty() {
                    let r = match run.take() {
                        Some(r) => r,
                        None => Req::at(Literal::EMPTY, len),
                    };
                    let (bytes, all) = join_tail(r.bytes, f);
                    if all {
                        run = Some(Req { bytes, ..r });
                    } else {
                        // Keep the leading window as a candidate, and the
                        // trailing one as the run.
                        let mut lead = r.bytes;
                        lead.push(f.as_slice());
                        consider(&mut best, Some(Req { bytes: lead, ..r }));
                        let drop = units(r.bytes.len() + f.len() - MAX_LEN);
                        run = Some(
                            Req {
                                bytes,
                                min: r.min.saturating_add(drop),
                                max: match r.max {
                                    Some(m) => m.checked_add(drop),
                                    None => None,
                                },
                            },
                        );
                    }
                }
            },
            None => {
                let p = c.prefix();
                // The run continued by the child's prefix.
                match &run {
                    Some(r) if !p.is_empty() && r.bytes.len() < MAX_LEN => {
                        let mut bytes = r.bytes;
                        bytes.push(p.as_slice());
                        consider(&mut best, Some(Req { bytes, ..*r }));
                    },
                    Some(_) => {},
                    None => consider(&mut best, Some(Req::at(p, len))),
                }
                if prefix_open {
                    prefix.push(p.as_slice());
                    prefix_open = false;
                }
                consider(
                    &mut best,
                    c.required.map(|r: Req| r.shifted(len)),
                );
                consider(&mut best, run.take());
                run = c.suffix_at(len);
            },
        }
        len = len.add(c.len);
    }
    // (A let chain.)
    if let LitSet::One(l) = seq {
        if l.exact {
            // Every child is fixed and the whole fits.
            return Some(Summary::fixed(l.bytes));
        }
    }
    consider(&mut best, run);
    let mut suffix = Literal::EMPTY;
    // The children from the last (a `for c in children.rev()` loop).
    let mut k = children.len();
    while k > 0
        decreases k,
    {
        k -= 1;
        let c = children.get(k);
        let (s, all) = join_tail(c.suffix(), suffix);
        suffix = s;
        if c.exactly().is_none() || !all {
            break;
        }
    }
    Some(Summary { seq, len, prefix, suffix, required: best })
}

fn alternation(children: Kids<'_>, work: &mut Work) -> Option<Summary> {
    if children.len() == 0 {
        return Some(Summary::any(Len::ANY));
    }
    let first = children.get(0);
    let mut len = first.len;
    let mut prefix = first.prefix();
    let mut suffix = first.suffix();
    let mut common = first.required();
    // Each child in turn (a `for c in children.clone()` loop).
    let mut k = 0;
    while k < children.len()
        decreases children.spec_len() - k,
    {
        let c = children.get(k);
        k += 1;
        work.charge(1)?;
        len.lo = len.lo.min(c.len.lo);
        len.hi = match (len.hi, c.len.hi) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        prefix.common_prefix(&c.prefix());
        suffix.common_suffix(&c.suffix());
        common = match common.and_then(|a: Req| Some((a, c.required()?))) {
            Some((a, b)) if a.bytes == b.bytes => Some(
                Req {
                    bytes: a.bytes,
                    min: a.min.min(b.min),
                    max: match (a.max, b.max) {
                        (Some(x), Some(y)) => Some(x.max(y)),
                        _ => None,
                    },
                },
            ),
            _ => None,
        };
    }
    let mut union = Union::new();
    let mut any = false;
    // (A `for c in children` loop.)
    let mut k = 0;
    while k < children.len()
        invariant
            union.capped(),
        decreases children.spec_len() - k,
    {
        let c = children.get(k);
        k += 1;
        match c.seq.lits() {
            Some(lits) if union.add(lits, work)? => {},
            _ => {
                any = true;
                break;
            },
        }
    }
    // When every child is the same fixed string, the union is that one
    // exact string.
    let mut s = Summary { seq: union.finish(any), len, prefix, suffix, required: common };
    s.required = s.required();
    Some(s)
}

fn repeat(c: &Summary, min: u32, max: Option<u32>, work: &mut Work) -> Option<Summary> {
    if max == Some(0) || c.exactly() == Some(Literal::EMPTY) {
        return Some(Summary::fixed(Literal::EMPTY));
    }
    let min_n = usize::try_from(min).unwrap_or(usize::MAX);
    let len = Len {
        lo: c.len.lo.saturating_mul(min),
        hi: match (c.len.hi, max) {
            (Some(0), _) => Some(0),
            (Some(h), Some(m)) => h.checked_mul(m),
            _ => None,
        },
    };
    // The set: `min` copies (at least one), cut when more may follow. The
    // loop ends once nothing can be extended or nothing changes.
    let mut seq = c.seq.copy()?;
    let mut copy = 1;
    // (A `for _ in 1..min.max(1)` loop.)
    let top = min.max(1);
    while copy < top
        decreases top - copy,
    {
        copy += 1;
        if seq.closed() {
            break;
        }
        let next = cross(seq.copy()?, &c.seq, work)?;
        if next == seq {
            break;
        }
        seq = next;
    }
    if max != Some(min.max(1)) {
        seq.make_inexact();
    }
    if min == 0 {
        let mut union = Union::new();
        let any = match seq.lits() {
            Some(lits) => !(union.add(LitSet::EMPTY.lits()?, work)? && union.add(lits, work)?),
            None => true,
        };
        return Some(Summary { seq: union.finish(any), ..Summary::any(len) });
    }
    let Some(f) = c.exactly() else {
        return Some(
            Summary { seq, len, prefix: c.prefix, suffix: c.suffix, required: c.required },
        );
    };
    // Every copy is `f`: the match is `f` repeated at least `min` times.
    // Copies past `MAX_LEN` units add nothing to the prefix or suffix.
    // `f` is never empty here (the empty string returned above), so the
    // `max(1)` changes nothing; it lets Verus see the division is defined.
    let copies = (MAX_LEN / f.len().max(1)).saturating_add(1).min(min_n);
    work.charge(copies)?;
    let (mut head, mut tail) = (Literal::EMPTY, Literal::EMPTY);
    let mut whole = true;
    // (A `for _ in 0..copies` loop.)
    let mut i = 0;
    while i < copies
        decreases copies - i,
    {
        // (A `whole &= head.push(..)`.)
        let pushed = head.push(f.as_slice());
        whole = whole && pushed;
        tail = join_tail(tail, f).0;
        i += 1;
    }
    whole = whole && copies == min_n;
    if max == Some(min) && whole {
        return Some(Summary::fixed(head));
    }
    Some(
        Summary {
            seq,
            len,
            prefix: head,
            suffix: tail,
            required: Some(Req::at(head, Len::fixed(0))),
        },
    )
}

/// The final prefix set: every literal as a "starts with", sorted, with
/// those that extend another one dropped. `None` when a match can be
/// empty or start with anything, or when the set is empty.
fn prefixes(seq: &LitSet, work: &mut Work) -> Option<Option<Vec<Literal>>> {
    let Some(lits) = seq.lits() else {
        return Some(None);
    };
    work.charge(lits.len())?;
    if lits.is_empty() || lits.iter().any(|l: &Lit| l.bytes.is_empty()) {
        return Some(None);
    }
    // The strings (a `map(..).collect()`).
    // Out of memory gives up on the facts, as going over the work limit
    // does.
    let mut all: Vec<Literal> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut all, lits.len()).ok()?;
    let mut i = 0;
    while i < lits.len()
        invariant
            i <= lits@.len(),
            all@.len() == i,
            crate::budget::spec_capacity(&all) >= lits@.len(),
        decreases lits@.len() - i,
    {
        crate::budget::push_within(&mut all, lits[i].bytes);
        i += 1;
    }
    all.sort_unstable_by(|a: &Literal, b: &Literal| a.as_bytes().cmp(b.as_bytes()));
    // Sorted, the literals that extend `p` (or equal it) follow it
    // directly (a `retain`).
    let mut last: Option<Literal> = None;
    let mut w = 0;
    let mut r = 0;
    while r < all.len()
        invariant
            w <= r,
        decreases all@.len() - r,
    {
        let b = all[r];
        let keep = match last {
            Some(p) => !b.as_bytes().starts_with(p.as_bytes()),
            None => true,
        };
        if keep {
            last = Some(b);
            if let Some(slot) = all.get_mut(w) {
                *slot = b;
            }
            w += 1;
        }
        r += 1;
    }
    all.truncate(w);
    Some(Some(all))
}

/// The code units of character `c` ([`char_units`] at width 8): UTF-8 in
/// UTF mode (a surrogate as upstream's `ord2utf` encodes it), else one
/// code unit. `None` when `c` has no encoding.
fn encode(c: u32, utf: bool) -> Option<Literal> {
    let (units, n) = char_units(c, utf, Width::W8).ok()?;
    let mut out = Literal::EMPTY;
    let mut k: usize = 0;
    while k < n
        invariant
            n <= 4,
        decreases n - k,
    {
        out.push(&[u8::try_from(units[k]).ok()?]);
        k += 1;
    }
    Some(out)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::dedup;
    use crate::options::UTF;
    use crate::{CompileOptions, Regex};

    /// Only a UTF dot drops a variable distance on an unchecked subject.
    #[test]
    fn a_utf_dot_alone_drops_the_unchecked_distance() {
        for (pattern, options, want) in [
            (r"\d{1,3}\.x", UTF, Some(3)),
            (r"[a-z]{1,3}=x", UTF, Some(3)),
            (r".{1,3}=x", UTF, None),
            (r"\N{1,3}=x", UTF, None),
            (r"\p{Any}{1,3}=x", UTF, None),
            // Classes of every character, which the VM runs as `.`.
            (r"[\x00-\x{10ffff}]{1,3}=x", UTF, None),
            (r"[\s\S]{1,3}=x", UTF, None),
            (r"[\d\D]{1,3}=x", UTF, None),
            // A class that is not every character keeps its bound.
            (r"[^\n]{1,3}=x", UTF, Some(12)),
            (r".{1,3}=x", 0, Some(3)),
            (r"ab=x.", UTF, Some(0)),
        ] {
            let re: Regex =
                Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)).unwrap();
            let r = re.literals().required.unwrap();
            assert_eq!(r.max_unchecked, want, "{pattern} {options:#x}: {r:?}");
        }
    }

    /// `dedup` keeps what `Vec::dedup` keeps, on every list of up to six
    /// values from three.
    #[test]
    fn dedup_is_vec_dedup() {
        for len in 0..=6u32 {
            for code in 0..3u32.pow(len) {
                let v: Vec<u32> = (0..len).map(|i| code / 3u32.pow(i) % 3).collect();
                let mut want = v.clone();
                want.dedup();
                let mut got = v.clone();
                dedup(&mut got);
                assert_eq!(got, want, "{v:?}");
            }
        }
    }
}
