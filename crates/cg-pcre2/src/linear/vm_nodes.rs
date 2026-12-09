//! The one-pass matcher's NFA read from the VM's own program (OP1 layer B,
//! verus/theorems/OP1.md item 8).
//!
//! [`nodes_of`] turns a VM [`Program`] (not UCP) into the [`Node`]s the
//! one-pass construction reads, an instruction at a time, so the table
//! stands on the program the VM runs rather than on regex-automata's NFA
//! compiler (seam S-op1-1). In UTF mode a one-unit item's characters
//! become their UTF-8 automaton ([`chars_node`]): a lead-byte node, then
//! continuation-byte nodes a block at a time, blocks with the same
//! characters sharing their nodes. A dot is its character set where the
//! subject is valid UTF-8, and otherwise the lowering's `unit_dot`, by
//! what it is entered after ([`dot_states`]). It refuses (`None`, and the NFA
//! compiler's nodes are used) any program with an instruction outside the
//! set it maps:
//!
//! - one-unit items (`Char`, `CharCaseless`, `NotChar`,
//!   `NotCharCaseless`, `Any`, `AnyNotNewline`, a `Class` without
//!   properties) become `Ranges`, and `Literal` a chain of them;
//! - `Split` and `Jump` become `Union`s, `Match` and `Fail` themselves;
//! - a group's `RegSavePos` and `Capture` become the captures of its start
//!   and end slots (each register the start of one group only);
//! - the anchors become looks, as the lowering maps them; a tail `$` or
//!   `\Z` the lowering gave a synthetic group (`Facts::synthetic`) becomes
//!   `\z`, or the final newline captured by that group then `\z`;
//! - a `RepeatOne` of a one-unit item is unrolled: its minimum as copies,
//!   then an unbounded loop or up to [`MAX_COPIES`] optional copies,
//!   greedy or lazy.
//! - a counted group repeat (`RegSet`, `Repeat`, `RegIncr`, the body,
//!   `Jump` back, as [`counted`] checks) is unrolled under the same bound:
//!   a head node per count, and a copy of the body per iteration.
//!
//! Under a newline of more than one unit (CRLF, ANY, ANYCRLF) a dot and the
//! anchors that read the newline are refused, as the lowering refuses
//! them (#1270).
//!
//! A possessive `RepeatOne` (auto-possessification's) becomes the greedy
//! loop only where AP1's criterion holds of the nodes made
//! ([`onepass_walk::ap1_disjoint`], checked here: AP1's bridge, one
//! instruction at a time). Then `lemma_possessive_is_greedy` makes the
//! loop answer as the possessive repeat; elsewhere the program is refused.
//! The nodes are checked like any NFA's before the table is built
//! (`nodes_ok`, `validate`).

// Every `as` cast below is of a value Verus proves in range, or checked.
#![allow(clippy::cast_possible_truncation)]
// Comparisons, not `Range::contains`: vstd states it only through `contains_spec`.
#![allow(clippy::manual_range_contains)]

use vstd::prelude::*;

use super::onepass::Node;
use super::onepass_walk;
use crate::vm::{Anchor, CodeUnit, Inst, Newline, Program, RepeatMode};

verus! {

/// The most nodes a translation makes.
pub(crate) const MAX_NODES: usize = 16384;
/// The most ranges a class may list to be read. The read builds a class's
/// UTF-8 automaton afresh for each copy an unrolled repeat makes, at a cost
/// linear in its ranges, so a larger class goes to meta's NFA.
const MAX_CLASS_RANGES: usize = 64;
/// The most copies an unrolled bounded repeat makes, of its minimum and
/// of its optional part each.
pub(crate) const MAX_COPIES: u32 = 64;

/// regex-automata's look `repr`s, which [`super::onepass::look_bit`]
/// maps: `\A`, `\z`, multiline `^` and `$`, `\b`, `\B`.
const START: u32 = 1;
const END: u32 = 2;
const START_LINE: u32 = 4;
const END_LINE: u32 = 8;
const WORD: u32 = 64;
const NOT_WORD: u32 = 128;

/// A unit set as ranges `lo..=hi` to `next`: the units below 256 for
/// which `has` holds, merged.
fn ranges_of(has: &[bool; 256], next: usize) -> Vec<(u8, u8, usize)> {
    let mut out: Vec<(u8, u8, usize)> = Vec::new();
    let mut c: usize = 0;
    while c < 256
        invariant
            c <= 256,
        decreases 256 - c,
    {
        if has[c] {
            let lo = c;
            while c < 256 && has[c]
                invariant
                    lo <= c <= 256,
                decreases 256 - c,
            {
                c += 1;
            }
            out.push((lo as u8, (c - 1) as u8, next));
        } else {
            c += 1;
        }
    }
    out
}

/// The units a one-unit item matches, outside UTF mode: `None` for an
/// item that is not one, or reads more than a unit's value.
fn unit_set<U: CodeUnit>(prog: &Program<U>, inst: &Inst, newline: u8) -> Option<[bool; 256]> {
    let mut has = [false; 256];
    match *inst {
        Inst::Char(c) => {
            if c >= 256 {
                return None;
            }
            has[c as usize] = true;
        },
        Inst::CharCaseless(a, b) => {
            if a >= 256 || b >= 256 {
                return None;
            }
            has[a as usize] = true;
            has[b as usize] = true;
        },
        Inst::NotChar(c) => {
            has = [true; 256];
            if c < 256 {
                has[c as usize] = false;
            }
        },
        Inst::NotCharCaseless(a, b) => {
            has = [true; 256];
            if a < 256 {
                has[a as usize] = false;
            }
            if b < 256 {
                has[b as usize] = false;
            }
        },
        Inst::Any | Inst::AnyUnit => {
            has = [true; 256];
        },
        Inst::AnyNotNewline => {
            has = [true; 256];
            has[newline as usize] = false;
        },
        Inst::Class(k) => {
            let class = prog.classes.get(k as usize)?;
            if !class.props.is_empty() {
                return None;
            }
            let mut c: u32 = 0;
            while c < 256
                invariant
                    c <= 256,
                decreases 256 - c,
            {
                let mut hit = class.bit(c);
                let mut j: usize = 0;
                while j < class.ranges.len()
                    invariant
                        j <= class.ranges@.len(),
                    decreases class.ranges@.len() - j,
                {
                    let (lo, hi) = class.ranges[j];
                    if lo <= c && c <= hi {
                        hit = true;
                    }
                    j += 1;
                }
                has[c as usize] = hit != class.negated;
                c += 1;
            }
        },
        _ => return None,
    }
    Some(has)
}

/// A node at the end of `nodes`, its index, or `None` past [`MAX_NODES`].
fn add(nodes: &mut Vec<Node>, node: Node) -> (r: Option<usize>)
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        old(nodes)@.len() <= MAX_NODES ==> final(nodes)@.len() <= MAX_NODES,
        r matches Some(i) ==> i == old(nodes)@.len() && final(nodes)@ == old(nodes)@.push(node),
        r is None ==> final(nodes)@ == old(nodes)@,
{
    let i = nodes.len();
    if i >= MAX_NODES {
        return None;
    }
    nodes.push(node);
    Some(i)
}

/// A possessive repeat made greedy, to be checked against AP1's
/// criterion: the loop or optional node `u` over `x`, exiting to `e`, and
/// whether it loops.
pub(crate) type Possessive = (usize, usize, usize, bool);

/// What a one-unit item matches: units outside UTF mode, characters (as
/// sorted, disjoint, merged ranges) in it. (Made once per item.)
#[allow(clippy::large_enum_variant)]
enum Unit {
    Bytes([bool; 256]),
    Chars(Vec<(u32, u32)>),
    /// A UTF-mode dot as the VM runs it on any subject: one unit (not
    /// `except`, and a continuation unit only with `continuation`), then
    /// every continuation unit after it (the lowering's `unit_dot`).
    Dot { except: Option<u8>, continuation: bool },
}

/// The highest character.
const MAX_CHAR: u32 = 0x10ffff;

/// `v` with the range `lo..=hi` added, or `None` when memory runs out.
fn add_range(v: &mut Vec<(u32, u32)>, lo: u32, hi: u32) -> (r: Option<()>)
    requires
        super::class::ok(old(v)@),
        lo <= hi,
    ensures
        r is Some ==> super::class::ok(final(v)@),
{
    v.try_reserve(1).ok()?;
    let ghost v0 = v@;
    v.push((lo, hi));
    proof {
        assert forall|q: int| 0 <= q < v@.len() implies #[trigger] v@[q].0 <= v@[q].1 by {
            if q < v0.len() {
                assert(v@[q] == v0[q]);
            }
        }
    }
    Some(())
}

/// The characters a one-unit item matches in UTF mode: sorted, merged by
/// `cg-pcre2-syntax`'s `normalize` (and complemented by its `complement`), so the
/// work is a sort, not a scan per range. `None` for a class of more than
/// [`MAX_CLASS_RANGES`] ranges.
fn unit_chars<U: CodeUnit>(prog: &Program<U>, inst: &Inst, newline: u8) -> Option<Vec<(u32, u32)>> {
    let mut v: Vec<(u32, u32)> = Vec::new();
    let mut negated = false;
    match *inst {
        Inst::Char(c) => add_range(&mut v, c, c)?,
        Inst::CharCaseless(a, b) => {
            add_range(&mut v, a, a)?;
            add_range(&mut v, b, b)?;
        },
        Inst::NotChar(c) => {
            add_range(&mut v, c, c)?;
            negated = true;
        },
        Inst::NotCharCaseless(a, b) => {
            add_range(&mut v, a, a)?;
            add_range(&mut v, b, b)?;
            negated = true;
        },
        Inst::Any => {
            negated = true;
        },
        Inst::AnyNotNewline => {
            add_range(&mut v, newline as u32, newline as u32)?;
            negated = true;
        },
        Inst::Class(k) => {
            let class = prog.classes.get(k as usize)?;
            if !class.props.is_empty() || class.ranges.len() > MAX_CLASS_RANGES {
                return None;
            }
            let mut c: u32 = 0;
            while c < 256
                invariant
                    c <= 256,
                    super::class::ok(v@),
                decreases 256 - c,
            {
                if class.bit(c) {
                    add_range(&mut v, c, c)?;
                }
                c += 1;
            }
            let mut j: usize = 0;
            while j < class.ranges.len()
                invariant
                    j <= class.ranges@.len(),
                    super::class::ok(v@),
                decreases class.ranges@.len() - j,
            {
                let (lo, hi) = class.ranges[j];
                // An empty range adds nothing.
                if lo <= hi {
                    add_range(&mut v, lo, hi)?;
                }
                j += 1;
            }
            negated = class.negated;
        },
        _ => return None,
    }
    // Every character here is a scalar value in UTF mode, or at most 0xff
    // otherwise, so the clip to `MAX_CHAR` in `normalize` drops nothing.
    cg_pcre2_syntax::ir::normalize(&mut v, MAX_CHAR);
    if negated {
        cg_pcre2_syntax::ir::complement(&v, MAX_CHAR, 0).ok()
    } else {
        Some(v)
    }
}

/// The normalized `set` without the characters `lo..=hi`.
fn without(set: &[(u32, u32)], lo: u32, hi: u32) -> Vec<(u32, u32)>
    requires
        0 < lo <= hi < MAX_CHAR,
{
    let mut out: Vec<(u32, u32)> = Vec::new();
    let mut j: usize = 0;
    while j < set.len()
        invariant
            j <= set@.len(),
            0 < lo <= hi < MAX_CHAR,
        decreases set@.len() - j,
    {
        let (a, b) = set[j];
        if b < lo || a > hi {
            out.push((a, b));
        } else {
            if a < lo {
                out.push((a, lo - 1));
            }
            if b > hi {
                out.push((hi + 1, b));
            }
        }
        j += 1;
    }
    out
}

/// What a one-unit item matches, in the program's mode, entered in the
/// dot states `state` ([`dot_states`]). In UTF mode a dot (or a class of
/// every character, which the VM runs as one) is a character set where the
/// subject is valid UTF-8 (`utf_dot`: the linear engine refuses
/// `PCRE2_NO_UTF_CHECK`), and otherwise takes the units the VM takes on
/// any subject, which depend on what it is entered after: a dot entered
/// both after a character and after a dot is refused, as the lowering
/// refuses it. Under `PCRE2_MATCH_INVALID_UTF` (`invalid_utf`) the VM, as
/// pcre2, matches no item on an invalid sequence, a surrogate's units
/// among them: no set has the surrogates (and a dot is its character set,
/// `utf_dot`, as the lowering lowers no dot as units there).
fn unit_of<U: CodeUnit>(prog: &Program<U>, inst: &Inst, newline: u8, utf_dot: bool, invalid_utf: bool, state: u8) -> Option<Unit> {
    // A newline of more than one unit is no `newline` unit (#1270).
    if let Inst::AnyNotNewline = inst {
        if !one_unit(prog.newline) {
            return None;
        }
    }
    if prog.utf {
        let all = unit_chars(prog, inst, newline)?;
        let every = all.len() == 1 && all[0].0 == 0 && all[0].1 == MAX_CHAR;
        let set = if invalid_utf {
            without(&all, 0xd800, 0xdfff)
        } else {
            all
        };
        let except = match *inst {
            Inst::AnyNotNewline => Some(Some(newline)),
            Inst::Any => Some(None),
            _ => if every {
                Some(None)
            } else {
                None
            },
        };
        if let Some(except) = except {
            if !utf_dot {
                if state & AFTER_CHAR != 0 && state & AFTER_DOT != 0 {
                    return None;
                }
                return Some(Unit::Dot { except, continuation: state & AFTER_CHAR != 0 });
            }
        }
        Some(Unit::Chars(set))
    } else {
        Some(Unit::Bytes(unit_set(prog, inst, newline)?))
    }
}

/// The index of the normalized `set`'s first range that ends at `lo` or
/// later (`set.len()` if none): a binary search.
fn ending_from(set: &[(u32, u32)], lo: u32) -> (r: usize)
    ensures
        r <= set@.len(),
{
    let mut j: usize = 0;
    let mut top: usize = set.len();
    while j < top
        invariant
            j <= top <= set@.len(),
        decreases top - j,
    {
        let m = j + (top - j) / 2;
        if set[m].1 < lo {
            j = m + 1;
        } else {
            top = m;
        }
    }
    j
}

/// The first character of the normalized `set` at `lo` or later, if any.
fn first_from(set: &[(u32, u32)], lo: u32) -> Option<u32> {
    let j = ending_from(set, lo);
    if j < set.len() {
        let a = set[j].0;
        Some(if a > lo {
            a
        } else {
            lo
        })
    } else {
        None
    }
}

/// The ranges of the normalized `set` inside `lo..=hi`, from `lo`: a binary
/// search, then the ranges found.
fn clip(set: &[(u32, u32)], lo: u32, hi: u32) -> Vec<(u32, u32)>
    requires
        lo <= hi,
{
    let mut j = ending_from(set, lo);
    // The ranges up to the first that ends at `hi` or later.
    let last = ending_from(set, hi);
    let mut out: Vec<(u32, u32)> = Vec::with_capacity(if last < set.len() && j <= last {
        last - j + 1
    } else {
        set.len() - j
    });
    while j < set.len()
        invariant
            j <= set@.len(),
            lo <= hi,
        decreases set@.len() - j,
    {
        let (a, b) = set[j];
        if a > hi {
            break;
        }
        let s = if a > lo {
            a
        } else {
            lo
        };
        let e = if b < hi {
            b
        } else {
            hi
        };
        if s <= e {
            out.push((s - lo, e - lo));
        }
        j += 1;
    }
    out
}

/// The same ranges.
fn same(a: &[(u32, u32)], b: &[(u32, u32)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < a.len()
        invariant
            j <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - j,
    {
        if a[j] != b[j] {
            return false;
        }
        j += 1;
    }
    true
}

/// The nodes made for blocks of a character set's UTF-8 automaton, to
/// share: (continuation bytes, the block's ranges, the node).
type Memo = Vec<(u32, Vec<(u32, u32)>, usize)>;

/// The node made for `k` continuation bytes and the block ranges `rel`.
fn recall(memo: &Memo, k: u32, rel: &[(u32, u32)]) -> Option<usize> {
    let mut m: usize = 0;
    while m < memo.len()
        invariant
            m <= memo@.len(),
        decreases memo@.len() - m,
    {
        if memo[m].0 == k && same(&memo[m].1, rel) {
            return Some(memo[m].2);
        }
        m += 1;
    }
    None
}

/// The node reading the last continuation byte of a character whose
/// offset in its 64-character block is in `rel`, then going to `next`.
fn leaf(nodes: &mut Vec<Node>, memo: &mut Memo, rel: Vec<(u32, u32)>, next: usize) -> (r: Option<usize>)
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    if let Some(node) = recall(memo, 1, &rel) {
        return Some(node);
    }
    let mut list: Vec<(u8, u8, usize)> = Vec::with_capacity(rel.len());
    let mut j: usize = 0;
    while j < rel.len()
        invariant
            j <= rel@.len(),
            nodes@ == old(nodes)@,
            nodes@.len() <= MAX_NODES,
        decreases rel@.len() - j,
    {
        let (a, b) = rel[j];
        if a > b || b >= 64 {
            return None;
        }
        list.push(((0x80 + a) as u8, (0x80 + b) as u8, next));
        j += 1;
    }
    let node = add(nodes, Node::Ranges(list))?;
    memo.push((1, rel, node));
    Some(node)
}

/// The node reading a continuation byte that picks one of 64 blocks of
/// `size` characters (`rel`'s offsets), then the rest of the character
/// (`leaf` or [`mid`] below it, `k` the bytes left after this one).
fn mid(nodes: &mut Vec<Node>, memo: &mut Memo, rel: Vec<(u32, u32)>, k: u32, next: usize) -> (r: Option<usize>)
    requires
        1 <= k <= 2,
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    if let Some(node) = recall(memo, k + 1, &rel) {
        return Some(node);
    }
    let size: u32 = if k == 1 {
        64
    } else {
        4096
    };
    let mut list: Vec<(u8, u8, usize)> = Vec::new();
    let mut v: u32 = 0;
    while v < 64
        invariant
            v <= 64,
            1 <= k <= 2,
            size == (if k == 1 {
                64u32
            } else {
                4096u32
            }),
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
        decreases 64 - v,
    {
        proof {
            assert(v * size <= 63 * 4096) by (nonlinear_arith)
                requires
                    v < 64,
                    size <= 4096,
            ;
        }
        // Past the blocks that hold none of `rel`.
        match first_from(&rel, v * size) {
            None => break,
            Some(c) => {
                let w = c / size;
                if w >= 64 {
                    break;
                }
                if w > v {
                    v = w;
                }
            },
        }
        proof {
            assert(v * size <= 63 * 4096) by (nonlinear_arith)
                requires
                    v < 64,
                    size <= 4096,
            ;
        }
        let sub = clip(&rel, v * size, v * size + (size - 1));
        if !sub.is_empty() {
            let child = if k == 1 {
                leaf(nodes, memo, sub, next)?
            } else {
                mid_leaf(nodes, memo, sub, next)?
            };
            list.push(((0x80 + v) as u8, (0x80 + v) as u8, child));
        }
        v += 1;
    }
    let node = add(nodes, Node::Ranges(list))?;
    memo.push((k + 1, rel, node));
    Some(node)
}

/// [`mid`] for two bytes left, which picks among 64-character blocks.
fn mid_leaf(nodes: &mut Vec<Node>, memo: &mut Memo, rel: Vec<(u32, u32)>, next: usize) -> (r: Option<usize>)
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    if let Some(node) = recall(memo, 2, &rel) {
        return Some(node);
    }
    let mut list: Vec<(u8, u8, usize)> = Vec::new();
    let mut v: u32 = 0;
    while v < 64
        invariant
            v <= 64,
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
        decreases 64 - v,
    {
        // Past the blocks that hold none of `rel`.
        match first_from(&rel, v * 64) {
            None => break,
            Some(c) => {
                let w = c / 64;
                if w >= 64 {
                    break;
                }
                if w > v {
                    v = w;
                }
            },
        }
        let sub = clip(&rel, v * 64, v * 64 + 63);
        if !sub.is_empty() {
            let child = leaf(nodes, memo, sub, next)?;
            list.push(((0x80 + v) as u8, (0x80 + v) as u8, child));
        }
        v += 1;
    }
    let node = add(nodes, Node::Ranges(list))?;
    memo.push((2, rel, node));
    Some(node)
}

/// The lead bytes of the characters in `set` (absolute) of `len` (2 to
/// 4) bytes each, into `list`, with their continuation nodes.
fn leads(
    nodes: &mut Vec<Node>,
    memo: &mut Memo,
    set: &[(u32, u32)],
    len: u32,
    next: usize,
    list: &mut Vec<(u8, u8, usize)>,
) -> (r: Option<()>)
    requires
        2 <= len <= 4,
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    // The first lead byte, how many there are, and a lead's block size.
    let (first, count, block): (u32, u32, u32) = if len == 2 {
        (0xc0, 32, 64)
    } else if len == 3 {
        (0xe0, 16, 4096)
    } else {
        (0xf0, 5, 262144)
    };
    let mut b: u32 = 0;
    while b < count
        invariant
            b <= count,
            2 <= len <= 4,
            (first, count, block) == (if len == 2 {
                (0xc0u32, 32u32, 64u32)
            } else if len == 3 {
                (0xe0u32, 16u32, 4096u32)
            } else {
                (0xf0u32, 5u32, 262144u32)
            }),
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
        decreases count - b,
    {
        proof {
            assert(b * block <= 31 * 262144) by (nonlinear_arith)
                requires
                    b < 32,
                    block <= 262144,
            ;
        }
        // Past the blocks that hold none of `set`.
        match first_from(set, b * block) {
            None => break,
            Some(c) => {
                let w = c / block;
                if w >= count {
                    break;
                }
                if w > b {
                    b = w;
                }
            },
        }
        proof {
            assert(b * block <= 31 * 262144) by (nonlinear_arith)
                requires
                    b < 32,
                    block <= 262144,
            ;
        }
        let base = b * block;
        let sub = clip(set, base, base + (block - 1));
        if !sub.is_empty() {
            let child = if len == 2 {
                leaf(nodes, memo, sub, next)?
            } else if len == 3 {
                mid_leaf(nodes, memo, sub, next)?
            } else {
                mid(nodes, memo, sub, 2, next)?
            };
            list.push(((first + b) as u8, (first + b) as u8, child));
        }
        b += 1;
    }
    Some(())
}

/// `v`'s ranges moved up by `by`, or `None` past `top`.
fn shift(v: &[(u32, u32)], by: u32, top: u32) -> (r: Option<Vec<(u32, u32)>>)
    requires
        by <= top,
{
    let mut out: Vec<(u32, u32)> = Vec::new();
    let mut j: usize = 0;
    while j < v.len()
        invariant
            j <= v@.len(),
            by <= top,
        decreases v@.len() - j,
    {
        let (a, b) = v[j];
        if a > b || b > top - by {
            return None;
        }
        out.push((a + by, b + by));
        j += 1;
    }
    Some(out)
}

/// The node reading one character of the normalized `set` in UTF-8, then
/// going to `next`: its lead byte's, the continuation bytes' nodes added.
fn chars_node(nodes: &mut Vec<Node>, set: &[(u32, u32)], next: usize) -> (r: Option<Node>)
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    // The characters UTF-8 encodes in 1, 2, 3 and 4 bytes. The surrogates
    // are among the 3-byte ones: on a subject the UTF check did not see
    // (`PCRE2_NO_UTF_CHECK`) the VM decodes a surrogate's three units as its
    // code point, so a set that holds it matches there as the VM does.
    // Under `PCRE2_MATCH_INVALID_UTF` no set holds them ([`unit_of`]).
    let one = clip(set, 0, 0x7f);
    let two = shift(&clip(set, 0x80, 0x7ff), 0x80, 0x7ff)?;
    let three = shift(&clip(set, 0x800, 0xffff), 0x800, 0xffff)?;
    let four = shift(&clip(set, 0x10000, MAX_CHAR), 0x10000, MAX_CHAR)?;
    let mut list: Vec<(u8, u8, usize)> = Vec::new();
    let mut j: usize = 0;
    while j < one.len()
        invariant
            j <= one@.len(),
            nodes@ == old(nodes)@,
            nodes@.len() <= MAX_NODES,
        decreases one@.len() - j,
    {
        let (a, b) = one[j];
        if a > b || b > 0x7f {
            return None;
        }
        list.push((a as u8, b as u8, next));
        j += 1;
    }
    let mut memo: Memo = Vec::new();
    leads(nodes, &mut memo, &two, 2, next, &mut list)?;
    leads(nodes, &mut memo, &three, 3, next, &mut list)?;
    leads(nodes, &mut memo, &four, 4, next, &mut list)?;
    Some(Node::Ranges(list))
}

/// The node reading one of `unit`'s units or characters, then going to
/// `next`.
fn unit_node(nodes: &mut Vec<Node>, unit: &Unit, next: usize) -> (r: Option<Node>)
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    match unit {
        Unit::Bytes(has) => Some(Node::Ranges(ranges_of(has, next))),
        Unit::Chars(set) => chars_node(nodes, set, next),
        Unit::Dot { except, continuation } => dot_node(nodes, *except, *continuation, next),
    }
}

/// The lowering's `unit_dot`: the first unit (one that starts a character
/// or is no character's, a continuation unit too with `continuation`, not
/// `except`), then every continuation unit after it, then `next`.
fn dot_node(nodes: &mut Vec<Node>, except: Option<u8>, continuation: bool, next: usize) -> (r: Option<Node>)
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    // The continuation units: `rest` takes one back to itself, or leaves.
    let rest = add(nodes, Node::Fail)?;
    let cont = add(nodes, Node::Ranges(vec![(0x80, 0xbf, rest)]))?;
    if rest < nodes.len() {
        nodes.set(rest, Node::Union(vec![cont, next]));
    }
    let mut has = [false; 256];
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
        decreases 256 - b,
    {
        has[b] = b < 0x80 || b >= 0xc0 || continuation;
        b += 1;
    }
    if let Some(nl) = except {
        has[nl as usize] = false;
    }
    Some(Node::Ranges(ranges_of(&has, rest)))
}

/// [`dot_states`]' states: entered right after a dot (or at the match
/// start), where the next unit starts a character or is past the end.
const AFTER_DOT: u8 = 1;
/// Entered right after a character, which a stray continuation unit may
/// follow on a subject that is not valid UTF-8.
const AFTER_CHAR: u8 = 2;

/// Whether instruction `inst` is a UTF-mode dot.
fn is_dot<U: CodeUnit>(prog: &Program<U>, inst: &Inst) -> bool {
    match *inst {
        Inst::Any | Inst::AnyNotNewline => true,
        Inst::Class(_) => match unit_chars(prog, inst, 0) {
            Some(set) => set.len() == 1 && set[0].0 == 0 && set[0].1 == MAX_CHAR,
            None => false,
        },
        _ => false,
    }
}

/// The states each instruction is entered in (the lowering's
/// `dot_entries` over the program): the match start after nothing, a
/// dot's successor after a dot, another consuming item's after a
/// character, and an instruction that consumes nothing passes on its
/// state. A repeated item's first iteration is entered in the repeat's
/// state, its others after the item. `None` past the work bound.
fn dot_states<U: CodeUnit>(prog: &Program<U>) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(v) ==> v@.len() == prog.insts@.len(),
{
    let n = prog.insts.len();
    if n == 0 || n >= MAX_NODES {
        return None;
    }
    let mut dots: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == prog.insts@.len(),
            dots@.len() == i,
            n < MAX_NODES,
        decreases n - i,
    {
        dots.push(is_dot(prog, &prog.insts[i]));
        i += 1;
    }
    let mut states: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            states@.len() == i,
            n < MAX_NODES,
            n == prog.insts@.len(),
            dots@.len() == n,
        decreases n - i,
    {
        states.push(0);
        i += 1;
    }
    states.set(0, AFTER_DOT);
    // Passes until nothing changes: each pass that changes adds a bit, of
    // two per instruction.
    let bound: u64 = 2 * (n as u64) + 1;
    let mut pass: u64 = 0;
    while pass <= bound
        invariant
            bound == 2 * (n as u64) + 1,
            pass <= bound + 1,
            n == prog.insts@.len(),
            n < MAX_NODES,
            states@.len() == n,
            dots@.len() == n,
        decreases bound + 1 - pass,
    {
        let mut changed = false;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n == prog.insts@.len(),
                n < MAX_NODES,
                states@.len() == n,
                dots@.len() == n,
            decreases n - i,
        {
            let s = states[i];
            // The state after it, and where it goes (`second` a second
            // successor, `n` for none).
            let (after, first, second): (u8, usize, usize) = match prog.insts[i] {
                Inst::Match | Inst::Fail => (0, n, n),
                Inst::Split { first, second } => (s, first as usize, second as usize),
                Inst::Jump(t) => (s, t as usize, n),
                Inst::Repeat { exit, .. } => (s, i + 1, exit as usize),
                Inst::RepeatOne { min, .. } => {
                    let item = if i + 1 < n && dots[i + 1] {
                        AFTER_DOT
                    } else {
                        AFTER_CHAR
                    };
                    (item | if min == 0 {
                        s
                    } else {
                        0
                    }, i + 2, n)
                },
                Inst::Literal(k) => match prog.literals.get(k as usize) {
                    Some(l) => (if l.is_empty() {
                        s
                    } else {
                        AFTER_CHAR
                    }, i + 1, n),
                    None => (AFTER_CHAR, i + 1, n),
                },
                Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Class(_)
                | Inst::AnyUnit | Inst::Prop { .. } | Inst::CaselessSet(_) => (if dots[i] {
                    AFTER_DOT
                } else {
                    AFTER_CHAR
                }, i + 1, n),
                Inst::Any | Inst::AnyNotNewline => (AFTER_DOT, i + 1, n),
                _ => (s, i + 1, n),
            };
            if first < n && states[first] | after != states[first] {
                states.set(first, states[first] | after);
                changed = true;
            }
            if second < n && states[second] | after != states[second] {
                states.set(second, states[second] | after);
                changed = true;
            }
            i += 1;
        }
        if !changed {
            return Some(states);
        }
        pass += 1;
    }
    None
}

/// [`unroll_units`], but a dot whose first iteration may take a stray
/// continuation unit takes one only in that iteration (the lowering's
/// `unroll_first`): its others follow a dot.
fn unroll(
    nodes: &mut Vec<Node>,
    loops: &mut Vec<Possessive>,
    unit: &Unit,
    min: u32,
    max: u32,
    mode: RepeatMode,
    exit: usize,
) -> Option<usize>
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    if let Unit::Dot { except, continuation: true } = unit {
        if max > 1 {
            if let RepeatMode::Possessive = mode {
                return None;
            }
            let rest = Unit::Dot { except: *except, continuation: false };
            let tail_min = if min > 0 {
                min - 1
            } else {
                0
            };
            let tail_max = if max == u32::MAX {
                u32::MAX
            } else {
                max - 1
            };
            let tail = unroll_units(nodes, loops, &rest, tail_min, tail_max, mode, exit)?;
            let item = unit_node(nodes, unit, tail)?;
            let first = add(nodes, item)?;
            if min > 0 {
                return Some(first);
            }
            let alts = match mode {
                RepeatMode::Lazy => vec![exit, first],
                _ => vec![first, exit],
            };
            return add(nodes, Node::Union(alts));
        }
    }
    unroll_units(nodes, loops, unit, min, max, mode, exit)
}

/// The units of a one-unit item, unrolled `min` times then up to `max`
/// (an unbounded loop at `u32::MAX`), to `exit`: the entry node. A
/// possessive loop is noted in `loops`.
fn unroll_units(
    nodes: &mut Vec<Node>,
    loops: &mut Vec<Possessive>,
    unit: &Unit,
    min: u32,
    max: u32,
    mode: RepeatMode,
    exit: usize,
) -> Option<usize>
    requires
        old(nodes)@.len() <= MAX_NODES,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    if min > MAX_COPIES || (max != u32::MAX && (max < min || max - min > MAX_COPIES)) {
        return None;
    }
    let mut cont = exit;
    if max == u32::MAX {
        // The loop `u`, `x` taking a unit back to it.
        let u = add(nodes, Node::Fail)?;
        let item = unit_node(nodes, unit, u)?;
        let x = add(nodes, item)?;
        let alts = match mode {
            RepeatMode::Lazy => vec![cont, x],
            _ => vec![x, cont],
        };
        if u < nodes.len() {
            nodes.set(u, Node::Union(alts));
        }
        if let RepeatMode::Possessive = mode {
            loops.push((u, x, cont, true));
        }
        cont = u;
    } else {
        // A possessive repeat with more than one optional unit has no
        // greedy form AP1's consequence covers.
        let possessive = matches!(mode, RepeatMode::Possessive);
        if possessive && max - min > 1 {
            return None;
        }
        let mut k: u32 = 0;
        while k < max - min
            invariant
                k <= max - min,
                nodes@.len() >= old(nodes)@.len(),
                nodes@.len() <= MAX_NODES,
            decreases max - min - k,
        {
            let item = unit_node(nodes, unit, cont)?;
            let x = add(nodes, item)?;
            let alts = match mode {
                RepeatMode::Lazy => vec![cont, x],
                _ => vec![x, cont],
            };
            let o = add(nodes, Node::Union(alts))?;
            if possessive {
                loops.push((o, x, cont, false));
            }
            cont = o;
            k += 1;
        }
    }
    let mut k: u32 = 0;
    while k < min
        invariant
            k <= min,
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
        decreases min - k,
    {
        let item = unit_node(nodes, unit, cont)?;
        cont = add(nodes, item)?;
        k += 1;
    }
    Some(cont)
}

/// Where an instruction's targets go in one copy of a counted repeat's
/// body: a target in `lo..hi` (the body) to its copy from `base`, the
/// repeat's head `head` (the body's jump back) to `back`, any other to
/// itself.
#[derive(Clone, Copy)]
struct Remap {
    lo: usize,
    hi: usize,
    base: usize,
    head: usize,
    back: usize,
}

impl Remap {
    spec fn wf(&self) -> bool {
        self.lo <= self.hi && self.base <= MAX_NODES && self.hi - self.lo <= MAX_NODES
    }

    /// No copy: every target to itself.
    fn none() -> (r: Remap)
        ensures
            r.wf(),
    {
        Remap { lo: 0, hi: 0, base: 0, head: usize::MAX, back: 0 }
    }

    fn to(&self, t: usize) -> usize
        requires
            self.wf(),
    {
        if t == self.head {
            self.back
        } else if self.lo <= t && t < self.hi {
            // (Past `usize::MAX`, a target no node has, which the
            // construction refuses.)
            match self.base.checked_add(t - self.lo) {
                Some(x) => x,
                None => usize::MAX,
            }
        } else {
            t
        }
    }
}

/// What every instruction's translation reads.
struct Ctx<'a> {
    group_of: &'a [u32],
    synthetic: Option<u32>,
    newline: u8,
    ascii_word: bool,
    /// The subject is valid UTF-8 (`Facts::utf_dot`).
    utf_dot: bool,
    /// `PCRE2_MATCH_INVALID_UTF` (`Facts::invalid_utf`).
    invalid_utf: bool,
    /// Each instruction's [`dot_states`].
    states: &'a [u8],
}

/// The node for instruction `i` with its targets through `map`, adding
/// the nodes it needs (a literal's chain, a tail `$`'s newline, an
/// unrolled `RepeatOne`); `None` for an instruction outside the set.
fn node_for<U: CodeUnit>(
    prog: &Program<U>,
    nodes: &mut Vec<Node>,
    loops: &mut Vec<Possessive>,
    ctx: &Ctx,
    i: usize,
    map: Remap,
) -> (r: Option<Node>)
    requires
        i < prog.insts@.len(),
        map.wf(),
        old(nodes)@.len() <= MAX_NODES,
        prog.captures <= 16,
        ctx.synthetic matches Some(g) ==> g <= 16,
        forall|k: int| 0 <= k < ctx.group_of@.len() ==> #[trigger] ctx.group_of@[k] <= prog.captures,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    let n = prog.insts.len();
    let next = map.to(i + 1);
    let newline = ctx.newline;
    let node = match prog.insts[i] {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any | Inst::AnyNotNewline
        | Inst::Class(_) => {
            let state = if i < ctx.states.len() {
                ctx.states[i]
            } else {
                0
            };
            let unit = unit_of(prog, &prog.insts[i], newline, ctx.utf_dot, ctx.invalid_utf, state)?;
            unit_node(nodes, &unit, next)?
        },
        Inst::Literal(k) => {
            let lit = prog.literals.get(k as usize)?;
            let m = lit.len();
            if m == 0 {
                Node::Union(vec![next])
            } else {
                // The chain from the last unit back: `cont` is where unit
                // `j` goes.
                let mut cont = next;
                let mut j = m;
                while j > 1
                    invariant
                        1 <= j <= m == lit@.len(),
                        nodes@.len() >= old(nodes)@.len(),
                        nodes@.len() <= MAX_NODES,
                    decreases j,
                {
                    j -= 1;
                    let v = lit[j].value();
                    if v >= 256 {
                        return None;
                    }
                    cont = add(nodes, Node::Ranges(vec![(v as u8, v as u8, cont)]))?;
                }
                let v = lit[0].value();
                if v >= 256 {
                    return None;
                }
                Node::Ranges(vec![(v as u8, v as u8, cont)])
            }
        },
        Inst::Assert(anchor) => match anchor {
            Anchor::SubjectStart | Anchor::Circ => Node::Look(START, next),
            Anchor::SubjectEnd | Anchor::Dollar { endonly: true } => Node::Look(END, next),
            // The line looks and a tail `$` read a one-unit newline.
            Anchor::CircMultiline { .. } => if one_unit(prog.newline) {
                Node::Look(START_LINE, next)
            } else {
                return None;
            },
            Anchor::DollarMultiline => if one_unit(prog.newline) {
                Node::Look(END_LINE, next)
            } else {
                return None;
            },
            Anchor::Dollar { endonly: false } | Anchor::SubjectEndOrNewline => {
                if !one_unit(prog.newline) {
                    return None;
                }
                // `\z`, or the final newline captured by the synthetic
                // group, then `\z` (the lowering's `tail_end`).
                let g = ctx.synthetic? as usize;
                let end = add(nodes, Node::Look(END, next))?;
                let close = add(nodes, Node::Capture(2 * g + 1, end))?;
                let nl = add(nodes, Node::Ranges(vec![(newline, newline, close)]))?;
                let open = add(nodes, Node::Capture(2 * g, nl))?;
                Node::Union(vec![end, open])
            },
            _ => return None,
        },
        Inst::WordBoundary { negated } => {
            if !ctx.ascii_word {
                return None;
            }
            Node::Look(if negated { NOT_WORD } else { WORD }, next)
        },
        Inst::Split { first, second } => Node::Union(vec![map.to(first as usize), map.to(second as usize)]),
        Inst::Jump(t) => Node::Union(vec![map.to(t as usize)]),
        Inst::RegSavePos { reg } => match ctx.group_of.get(reg as usize) {
            Some(&g) => if g == 0 {
                return None;
            } else {
                Node::Capture(2 * (g as usize), next)
            },
            None => return None,
        },
        Inst::Capture { group, .. } => {
            if group > prog.captures {
                return None;
            }
            Node::Capture(2 * (group as usize) + 1, next)
        },
        // A counted repeat's count (`counted` checked where they are).
        Inst::RegSet { .. } | Inst::RegIncr { .. } => Node::Union(vec![next]),
        Inst::Match => Node::Match,
        Inst::Fail => Node::Fail,
        Inst::RepeatOne { min, max, mode } => {
            if i + 1 >= n {
                return None;
            }
            // The first iteration is entered in the repeat's state.
            let state = if i < ctx.states.len() {
                ctx.states[i]
            } else {
                0
            };
            let unit = unit_of(prog, &prog.insts[i + 1], newline, ctx.utf_dot, ctx.invalid_utf, state)?;
            let entry = unroll(nodes, loops, &unit, min, max, mode, map.to(i + 2))?;
            Node::Union(vec![entry])
        },
        _ => return None,
    };
    Some(node)
}

/// The counted repeats of a program: for each instruction, the head of
/// the counted repeat whose body it is in (`usize::MAX` for none). A head
/// `h` is a `Repeat` after a `RegSet` of its register to 0, its body
/// `h + 1..exit` starts with that register's `RegIncr` and ends with a
/// `Jump(h)`, and holds no other count; `None` for any other use of the
/// counting instructions.
fn counted<U: CodeUnit>(prog: &Program<U>) -> (r: Option<Vec<usize>>)
    ensures
        r matches Some(v) ==> v@.len() == prog.insts@.len(),
{
    let n = prog.insts.len();
    if n >= MAX_NODES {
        return None;
    }
    let mut inside: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            inside@.len() == i,
        decreases n - i,
    {
        inside.push(usize::MAX);
        i += 1;
    }
    // Each count instruction must be one of a repeat's.
    let mut owned: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            owned@.len() == i,
        decreases n - i,
    {
        owned.push(false);
        i += 1;
    }
    let mut h: usize = 0;
    while h < n
        invariant
            h <= n == prog.insts@.len(),
            n < MAX_NODES,
            inside@.len() == n,
            owned@.len() == n,
        decreases n - h,
    {
        if let Inst::Repeat { reg, exit, .. } = prog.insts[h] {
            let e = exit as usize;
            if h == 0 || e <= h + 2 || e > n {
                return None;
            }
            match prog.insts[h - 1] {
                Inst::RegSet { reg: r, value: 0 } if r == reg => {},
                _ => return None,
            }
            match prog.insts[h + 1] {
                Inst::RegIncr { reg: r } if r == reg => {},
                _ => return None,
            }
            match prog.insts[e - 1] {
                Inst::Jump(t) if t as usize == h => {},
                _ => return None,
            }
            let mut j = h + 1;
            while j < e
                invariant
                    h + 1 <= j <= e <= n == prog.insts@.len(),
                    inside@.len() == n,
                    owned@.len() == n,
                decreases e - j,
            {
                if inside[j] != usize::MAX {
                    return None;
                }
                inside.set(j, h);
                j += 1;
            }
            owned.set(h - 1, true);
            owned.set(h, true);
            owned.set(h + 1, true);
        }
        h += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == prog.insts@.len(),
            inside@.len() == n,
            owned@.len() == n,
        decreases n - i,
    {
        let count = matches!(prog.insts[i], Inst::RegSet { .. } | Inst::RegIncr { .. } | Inst::Repeat { .. });
        if count && !owned[i] {
            return None;
        }
        // A body holds no other repeat.
        if let Inst::Repeat { .. } = prog.insts[i] {
            if inside[i] != usize::MAX {
                return None;
            }
        }
        i += 1;
    }
    Some(inside)
}

/// The nodes of the counted repeat at `h` (body `h + 1..e`, repeated
/// `min` to `max` times, greedy or lazy): `h` becomes the head before the
/// first iteration; the heads after each are new nodes, and so are the
/// body's copies after the first, which keeps the instructions' own
/// indices and returns to the head after one iteration (`h1`, returned).
fn counted_nodes<U: CodeUnit>(
    prog: &Program<U>,
    nodes: &mut Vec<Node>,
    loops: &mut Vec<Possessive>,
    ctx: &Ctx,
    h: usize,
) -> (r: Option<usize>)
    requires
        h < prog.insts@.len(),
        old(nodes)@.len() <= MAX_NODES,
        old(nodes)@.len() > h,
        prog.captures <= 16,
        ctx.synthetic matches Some(g) ==> g <= 16,
        forall|k: int| 0 <= k < ctx.group_of@.len() ==> #[trigger] ctx.group_of@[k] <= prog.captures,
    ensures
        final(nodes)@.len() >= old(nodes)@.len(),
        final(nodes)@.len() <= MAX_NODES,
{
    let (min, max, greedy, e) = match prog.insts[h] {
        Inst::Repeat { min, max, greedy, exit, .. } => (min, max, greedy, exit as usize),
        _ => return None,
    };
    let n = prog.insts.len();
    if e <= h + 1 || e > n {
        return None;
    }
    let len = e - (h + 1);
    let unbounded = max == u32::MAX;
    // The iterations made: up to `max`, or `min` and the looping one.
    let copies = if unbounded {
        if min >= MAX_COPIES {
            return None;
        }
        min + 1
    } else {
        if max < min || max > MAX_COPIES || max == 0 {
            return None;
        }
        max
    };
    if len > MAX_NODES {
        return None;
    }
    // Heads: `heads[k]` is the head after `k` iterations (`heads[0]` is
    // `h`); bodies: `entries[c - 1]` is copy `c`'s first node.
    let mut heads: Vec<usize> = Vec::new();
    heads.push(h);
    let mut k: u32 = 1;
    while k <= copies
        invariant
            1 <= k <= copies + 1,
            heads@.len() == k as int,
            h < old(nodes)@.len(),
            forall|m: int| 0 <= m < heads@.len() ==> #[trigger] heads@[m] < nodes@.len(),
            copies <= MAX_COPIES,
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
        decreases copies + 1 - k,
    {
        let x = add(nodes, Node::Fail)?;
        heads.push(x);
        k += 1;
    }
    let mut entries: Vec<usize> = Vec::new();
    entries.push(h + 1);
    let mut c: u32 = 2;
    while c <= copies
        invariant
            2 <= c <= copies + 1,
            entries@.len() == c - 1,
            prog.captures <= 16,
            ctx.synthetic matches Some(g) ==> g <= 16,
            forall|k: int| 0 <= k < ctx.group_of@.len() ==> #[trigger] ctx.group_of@[k] <= prog.captures,
            unbounded ==> min < copies,
            forall|m: int| 0 <= m < heads@.len() ==> #[trigger] heads@[m] < nodes@.len(),
            copies <= MAX_COPIES,
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
            h + 1 + len == e <= n == prog.insts@.len(),
            len <= MAX_NODES,
            heads@.len() == copies + 1,
        decreases copies + 1 - c,
    {
        let base = nodes.len();
        let mut j: usize = 0;
        while j < len
            invariant
                j <= len,
                nodes@.len() == base + j,
                nodes@.len() <= MAX_NODES,
                base >= old(nodes)@.len(),
                forall|m: int| 0 <= m < heads@.len() ==> #[trigger] heads@[m] < nodes@.len(),
            decreases len - j,
        {
            add(nodes, Node::Fail)?;
            j += 1;
        }
        let back = if unbounded && c == copies {
            heads[min as usize]
        } else {
            heads[c as usize]
        };
        let map = Remap { lo: h + 1, hi: e, base, head: h, back };
        let mut j: usize = 0;
        while j < len
            invariant
                j <= len,
                h + 1 + len == e <= n == prog.insts@.len(),
                map.wf(),
                prog.captures <= 16,
                ctx.synthetic matches Some(g) ==> g <= 16,
                forall|k: int| 0 <= k < ctx.group_of@.len() ==> #[trigger] ctx.group_of@[k] <= prog.captures,
                forall|m: int| 0 <= m < heads@.len() ==> #[trigger] heads@[m] < nodes@.len(),
                base + len <= nodes@.len(),
                nodes@.len() >= old(nodes)@.len(),
                nodes@.len() <= MAX_NODES,
            decreases len - j,
        {
            let node = node_for(prog, nodes, loops, ctx, h + 1 + j, map)?;
            nodes.set(base + j, node);
            j += 1;
        }
        entries.push(base);
        c += 1;
    }
    // The heads: before iteration `k + 1`, take it, or leave.
    let last = if unbounded {
        min
    } else {
        max
    };
    let mut k: u32 = 0;
    while k <= last
        invariant
            k <= last + 1,
            last <= copies,
            copies <= MAX_COPIES,
            unbounded ==> last == min && min < copies,
            !unbounded ==> last == max && max == copies && min <= max,
            heads@.len() == copies + 1,
            entries@.len() == copies,
            nodes@.len() >= old(nodes)@.len(),
            nodes@.len() <= MAX_NODES,
            forall|m: int| 0 <= m < heads@.len() ==> #[trigger] heads@[m] < nodes@.len(),
        decreases last + 1 - k,
    {
        let node = if k == max {
            Node::Union(vec![e])
        } else if k < min {
            Node::Union(vec![entries[k as usize]])
        } else {
            let more = entries[k as usize];
            if greedy {
                Node::Union(vec![more, e])
            } else {
                Node::Union(vec![e, more])
            }
        };
        nodes.set(heads[k as usize], node);
        k += 1;
    }
    // Where the first iteration returns.
    Some(if unbounded && copies == 1 {
        heads[min as usize]
    } else {
        heads[1]
    })
}

/// A newline convention of one unit: LF, CR or NUL. Under another a dot
/// and the anchors that read the newline are refused ([`node_for`]).
fn one_unit(nl: Newline) -> (r: bool)
    ensures
        r == (nl is Lf || nl is Cr || nl is Nul),
{
    matches!(nl, Newline::Lf | Newline::Cr | Newline::Nul)
}

/// [`admits`]: the program-wide conditions [`nodes_of`] checks before it
/// reads an instruction.
pub(crate) open spec fn spec_admits<U>(prog: Program<U>, synthetic: Option<u32>) -> bool {
    &&& !prog.ucp
    &&& 0 < prog.insts@.len() < MAX_NODES
    &&& match synthetic {
        Some(g) => prog.captures < 16 && g == prog.captures + 1 && g <= (super::onepass::WIDE / 2) as u32,
        None => prog.captures <= (super::onepass::WIDE / 2) as u32,
    }
}

/// Whether [`nodes_of`] may read `prog`: no UCP, fewer instructions than [`MAX_NODES`], and groups (with
/// `synthetic`, the one the lowering adds) that a [`super::onepass::WIDE`]
/// table holds. Field reads only, so a caller can ask it before it keeps
/// a copy of the program for the read ([`super::Linear::set_program`]).
pub(crate) fn admits<U: CodeUnit>(prog: &Program<U>, synthetic: Option<u32>) -> (r: bool)
    ensures
        r == spec_admits(*prog, synthetic),
{
    if prog.ucp {
        return false;
    }
    let n = prog.insts.len();
    if n == 0 || n >= MAX_NODES {
        return false;
    }
    let groups = match synthetic {
        Some(g) => {
            if prog.captures >= 16 || g != prog.captures + 1 {
                return false;
            }
            g
        },
        None => prog.captures,
    };
    groups <= (super::onepass::WIDE / 2) as u32
}

/// A `u8` copy of `prog` for [`nodes_of`], which [`super::Linear`] keeps
/// until its one-pass table is first built: the instructions, classes,
/// literals, lists, sets, tables and flags. The group names, verb names
/// and callouts, which [`nodes_of`] does not read, are left empty. Only
/// an 8-bit pattern has a linear program (design 4.9 rule 6), so the
/// literals' units are bytes. `None` when memory runs out.
pub(crate) fn narrowed<U: CodeUnit>(prog: &Program<U>) -> (r: Option<Program<u8>>)
    ensures
        r matches Some(r) ==> {
            &&& r.insts@ == prog.insts@
            &&& r.captures == prog.captures
            &&& r.regs == prog.regs
            &&& r.literals@.len() == prog.literals@.len()
            &&& r.utf == prog.utf
            &&& r.ucp == prog.ucp
            &&& r.newline == prog.newline
        },
{
    let insts = crate::vm::verify::copy_vec(prog.insts.as_slice())?;
    let classes = copy_classes(prog.classes.as_slice())?;
    let literals = narrowed_literals(prog.literals.as_slice())?;
    let lists = crate::vm::verify::copy_vecs(prog.lists.as_slice())?;
    let sets = crate::vm::verify::copy_vecs(prog.sets.as_slice())?;
    Some(Program {
        insts,
        captures: prog.captures,
        regs: prog.regs,
        names: Vec::new(),
        classes,
        literals,
        lists,
        sets,
        verb_names: Vec::new(),
        callouts: Vec::new(),
        utf: prog.utf,
        ucp: prog.ucp,
        newline: prog.newline,
        bsr: prog.bsr,
        compile_options: prog.compile_options,
        extra_options: prog.extra_options,
        tables: prog.tables.clone(),
    })
}

/// [`narrowed`]'s classes, each copied; `None` when memory runs out.
fn copy_classes(classes: &[crate::vm::prog::Class]) -> (r: Option<Vec<crate::vm::prog::Class>>) {
    let mut out: Vec<crate::vm::prog::Class> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut out, classes.len()).ok()?;
    let mut i: usize = 0;
    while i < classes.len()
        invariant
            i <= classes@.len(),
            out@.len() == i,
            crate::budget::spec_capacity(&out) >= classes@.len(),
        decreases classes@.len() - i,
    {
        let c = crate::vm::verify::copy_class(&classes[i])?;
        crate::budget::push_within(&mut out, c);
        i += 1;
    }
    Some(out)
}

/// [`narrowed`]'s literals: each unit's value as a byte. `None` when
/// memory runs out.
fn narrowed_literals<U: CodeUnit>(lits: &[Vec<U>]) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        r matches Some(r) ==> r@.len() == lits@.len(),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut out, lits.len()).ok()?;
    let mut i: usize = 0;
    while i < lits.len()
        invariant
            i <= lits@.len(),
            out@.len() == i,
            crate::budget::spec_capacity(&out) >= lits@.len(),
        decreases lits@.len() - i,
    {
        let lit = &lits[i];
        let mut units: Vec<u8> = Vec::new();
        crate::vm::verify::vec_try_reserve_exact(&mut units, lit.len()).ok()?;
        let mut j: usize = 0;
        while j < lit.len()
            invariant
                j <= lit@.len(),
                units@.len() == j,
                crate::budget::spec_capacity(&units) >= lit@.len(),
            decreases lit@.len() - j,
        {
            crate::budget::push_within(&mut units, lit[j].value() as u8);
            j += 1;
        }
        crate::budget::push_within(&mut out, units);
        i += 1;
    }
    Some(out)
}

/// The NFA of a non-UTF VM program, as the one-pass construction reads it:
/// its nodes (one per instruction, at its index, then the unrolled and
/// expanded ones), start state 0, unit classes and explicit slots; `None`
/// for a program with an instruction it does not map, or a possessive
/// repeat AP1's criterion does not allow as greedy. `synthetic` is the
/// lowering's synthetic group for a tail `$` or `\Z`; `ascii_word`
/// whether the tables' word characters are ASCII's; `utf_dot` and
/// `invalid_utf` the lowering's facts of those names.
pub(crate) fn nodes_of<U: CodeUnit>(
    prog: &Program<U>,
    newline: u8,
    synthetic: Option<u32>,
    ascii_word: bool,
    utf_dot: bool,
    invalid_utf: bool,
) -> Option<
    (Vec<Node>, usize, [u8; 256], usize),
> {
    if !admits(prog, synthetic) {
        return None;
    }
    let n = prog.insts.len();
    let groups = match synthetic {
        Some(g) => g,
        None => prog.captures,
    };
    // The group whose start each register holds.
    let mut group_of: Vec<u32> = Vec::new();
    let mut r: u32 = 0;
    while r < prog.regs && r < 4096
        invariant
            forall|k: int| 0 <= k < group_of@.len() ==> #[trigger] group_of@[k] == 0,
        decreases prog.regs - r,
    {
        group_of.push(0);
        r += 1;
    }
    if prog.regs > 4096 {
        return None;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == prog.insts@.len(),
            forall|k: int| 0 <= k < group_of@.len() ==> #[trigger] group_of@[k] <= prog.captures,
        decreases n - i,
    {
        if let Inst::Capture { group, reg } = prog.insts[i] {
            if group == 0 || group > prog.captures {
                return None;
            }
            match group_of.get(reg as usize) {
                Some(&g) => if g != 0 && g != group {
                    return None;
                },
                None => return None,
            }
            if (reg as usize) < group_of.len() {
                group_of.set(reg as usize, group);
            }
        }
        i += 1;
    }
    let mut nodes: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            nodes@.len() == i,
            n < MAX_NODES,
        decreases n - i,
    {
        nodes.push(Node::Fail);
        i += 1;
    }
    let inside = counted(prog)?;
    let states = if prog.utf {
        dot_states(prog)?
    } else {
        Vec::new()
    };
    let ctx = Ctx { group_of: &group_of, synthetic, newline, ascii_word, utf_dot, invalid_utf, states: &states };
    // The head after one iteration of each counted repeat, which its body
    // returns to.
    let mut after: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            after@.len() == i,
        decreases n - i,
    {
        after.push(0);
        i += 1;
    }
    let mut loops: Vec<Possessive> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == prog.insts@.len(),
            nodes@.len() >= n,
            nodes@.len() <= MAX_NODES,
            inside@.len() == n,
            after@.len() == n,
            prog.captures <= 16,
            groups <= 16,
            ctx.synthetic == synthetic,
            ctx.group_of@ == group_of@,
            synthetic matches Some(g) ==> g <= 16,
            forall|k: int| 0 <= k < group_of@.len() ==> #[trigger] group_of@[k] <= prog.captures,
        decreases n - i,
    {
        if let Inst::Repeat { .. } = prog.insts[i] {
            let h1 = counted_nodes(prog, &mut nodes, &mut loops, &ctx, i)?;
            after.set(i, h1);
        } else {
            let h = inside[i];
            let map = if h < n {
                let e = match prog.insts[h] {
                    Inst::Repeat { exit, .. } => exit as usize,
                    _ => return None,
                };
                if e < h + 1 || e - (h + 1) > MAX_NODES || h + 1 > MAX_NODES {
                    return None;
                }
                // The first iteration keeps the instructions' indices.
                Remap { lo: h + 1, hi: e, base: h + 1, head: h, back: after[h] }
            } else {
                Remap::none()
            };
            let node = node_for(prog, &mut nodes, &mut loops, &ctx, i, map)?;
            nodes.set(i, node);
        }
        i += 1;
    }
    // AP1's bridge: a possessive loop is the greedy loop only where the
    // criterion holds of the nodes made.
    let mut k: usize = 0;
    while k < loops.len()
        invariant
            k <= loops@.len(),
        decreases loops@.len() - k,
    {
        let (u, x, e, looping) = loops[k];
        let ok = if looping {
            onepass_walk::possessive_ok(&nodes, u, x, e, newline)
        } else {
            onepass_walk::optional_ok(&nodes, u, x, e, newline)
        };
        if !ok {
            return None;
        }
        k += 1;
    }
    let classes = classes_of(&nodes);
    Some((nodes, 0, classes, 2 * (groups as usize)))
}

/// The units' classes: units no range boundary separates share one.
fn classes_of(nodes: &[Node]) -> [u8; 256] {
    // A boundary before unit `b`: some range starts at `b` or ends at
    // `b - 1`.
    let mut cut = [false; 257];
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            i <= nodes@.len(),
        decreases nodes@.len() - i,
    {
        if let Node::Ranges(list) = &nodes[i] {
            let mut j: usize = 0;
            while j < list.len()
                invariant
                    j <= list@.len(),
                decreases list@.len() - j,
            {
                let (lo, hi, _) = list[j];
                cut[lo as usize] = true;
                cut[hi as usize + 1] = true;
                j += 1;
            }
        }
        i += 1;
    }
    let mut classes = [0u8; 256];
    let mut class: u8 = 0;
    let mut b: usize = 1;
    while b < 256
        invariant
            1 <= b <= 256,
        decreases 256 - b,
    {
        if cut[b] && class < 255 {
            class += 1;
        }
        classes[b] = class;
        b += 1;
    }
    classes
}

} // verus!
