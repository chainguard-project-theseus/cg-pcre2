//! The study (upstream's `pcre2_study.c` and the first/required code unit
//! logic of `pcre2_compile.c`): first code unit, start bitmap, required
//! code unit, minimum length, `MATCHEMPTY` and anchoring (design 4.1).
//!
//! PCRE's start-of-match optimizations are observable (`/I` output,
//! callouts, match-limit counts), so this follows upstream's rules, quirks
//! included, on the IR instead of on bytecode. Each rule below names the
//! upstream function it ports.
//!
//! - **Compile facts** (`compile_branch()`/`compile_regex()`): the first
//!   and required code units with their `REQ_CASELESS`/`REQ_VARY` flags,
//!   the zero-repeat back-off, and whether each group can match an empty
//!   string (`PCRE2_MATCH_EMPTY` for the whole pattern). Upstream's global
//!   "a varying repeat has been passed" flag (`req_varyopt`) is positional:
//!   it is set for every item that starts at or after the end of the first
//!   repeat whose minimum and maximum differ.
//! - **Anchoring** (`is_anchored()`, `is_startline()`): every branch
//!   starts with `^`, `\A` or `\G` (anchored), or with multiline `^`
//!   (start of line). A leading `.*` anchors under DOTALL and means "start
//!   of line" without it, unless it is inside an atomic group, an
//!   assertion or a capture that a backreference uses, the pattern has
//!   `(*PRUNE)` or `(*SKIP)`, or dotstar anchoring is off.
//! - **Asserted first code unit** (`find_firstassertedcu()`).
//! - **Start bitmap** (`set_start_bits()` and the two-character caseless
//!   reduction in `study()`), in `PCRE2_INFO_FIRSTBITMAP`'s layout.
//! - **Minimum length** (`find_minlength()`), with its 1000-call limit,
//!   the backreference cache and the recursion checks.
//!
//! The group-level facts are computed bottom-up over the IR arena
//! (children have smaller indices than parents), which needs no recursion.
//! The minimum length follows references to other groups, so it runs top
//! down with an explicit frame stack (design 6). Upstream's bytecode
//! shapes that the IR does not have are reconstructed where they matter:
//! a group repeated `n` times is `n` copies, an unlimited repeat of a group
//! that can match empty is an `S` bracket, and `x{0}` is omitted. The
//! class shapes come from the IR ([`ClassShape`]): a class of one negated
//! character is `OP_NOT`, one of two case partners (`[aA]`) is the first
//! one written matched caselessly, a `\d`-style escape is a type opcode
//! whose start bits come from the tables' `cbits`, and an extended class
//! upstream keeps as `OP_ECLASS` has no start bits. Repeated copies of a
//! group are charged to the call limits as copies of the first
//! evaluation, with a bounded repeat's nested `OP_BRAZERO` copies, the
//! `OP_BRA`s that nest them and an `OP_ONCE` wrap one call each in the
//! start bits (#1976); the minimum length measures each copy of a repeated
//! bracket, each one a call, since each reads the backreference cache the
//! copy before it left (#1384, #2076), until a later copy writes nothing
//! to the cache: the copies after it read the same cache, so they count
//! as that copy, its length and its calls.

// The `verus!` macro spells `let-else` patterns' fields out in full.
#![allow(non_shorthand_field_patterns)]
// Verus does not take `if let` chains, so nested `if`s stand in for them.
#![allow(clippy::collapsible_if)]
// Facts from before a loop (the IR is well formed) hold inside it.
#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]

use core::cell::Cell;

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ir::{
    Anchor, CharType, ClassSet, ClassShape, Condition, Greed, Ir, Length, LookDirection, Node,
    NodeId, NodeKind, Repeat, VerbKind, max_char_for,
};
use cg_pcre2_unicode::case::{caseless_set, is_turkish_i, other_case};

#[cfg(not(verus_keep_ghost))]
use super::measure::ids_len;
#[cfg(verus_keep_ghost)]
use super::measure::*;
use crate::codes;
use crate::compile::measure::{child_at, child_count};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::bit_set;
use crate::options::{
    ANCHORED, CASELESS, CodeUnitKind, CompileOptions, EXTRA_CASELESS_RESTRICT,
    EXTRA_TURKISH_CASING, Info, MATCH_INVALID_UTF, MATCH_UNSET_BACKREF, NO_AUTO_POSSESS,
    NO_DOTSTAR_ANCHOR, NO_START_OPTIMIZE, OPTIM_AUTO_POSSESS, OPTIM_DOTSTAR_ANCHOR,
    OPTIM_START_OPTIMIZE, UCP, UTF,
};
use crate::regex::CompileError;
#[cfg(verus_keep_ghost)]
use crate::tables::c_flip;
use crate::tables::{CBITS_LENGTH, CBITS_OFFSET, FCC_OFFSET};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::forest::{ksum, lemma_forest_size, sized, sizes_ge, wsum};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{below_all, kids, lemma_kids_below, tree};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{bit, children_below, covers};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{ascii_set, pair_of, pair_shapes, set_chars, shapes_ok};
use vstd::prelude::*;

pub(crate) mod bits;

verus! {

/// Upstream's `REQ_UNSET`: no character matched yet.
const REQ_UNSET: u32 = 0xffff_ffff;
/// Upstream's `REQ_NONE`: no fixed code unit.
const REQ_NONE: u32 = 0xffff_fffe;
/// The code unit is matched caselessly.
const REQ_CASELESS: u32 = 1;
/// The code unit follows a variable-length item.
const REQ_VARY: u32 = 2;

/// `find_minlength()`'s and `set_start_bits()`'s call limit.
const CALL_LIMIT: u32 = 1000;
/// Upstream's `MAX_CACHE_BACKREF`: no minimum length above this many
/// backreferenced groups.
const MAX_CACHE_BACKREF: u32 = 128;
/// The largest minimum length (a 16-bit field upstream).
const MAX_MINLENGTH: i32 = 65535;

/// The most quantifiers one item of `compile_facts` sits directly inside,
/// which bounds `item_facts` and `single_facts`' recursion by a constant
/// (RN1). The parser refuses a quantifier on a quantified item, and no
/// pattern in cg-pcre2's tests reaches depth 1 (the arm that goes deeper
/// follows upstream).
const REPEAT_NEST: u32 = 32;
/// Upstream's `cbit_space`, `cbit_digit` and `cbit_word`: where the maps
/// are in the tables' `cbits`.
const CBIT_SPACE: usize = 0;
const CBIT_DIGIT: usize = 64;
const CBIT_WORD: usize = 160;

pub(super) fn internal() -> CompileError {
    CompileError {
        code: codes::ERROR_INTERNAL_BAD_CODE,
        offset: 0,
    }
}

fn heap_failed() -> (r: CompileError)
    ensures
        r.code == codes::ERROR_HEAP_FAILED,
{
    CompileError {
        code: codes::ERROR_HEAP_FAILED,
        offset: 0,
    }
}

#[inline]
pub(super) fn try_push<T>(v: &mut Vec<T>, value: T) -> (r: Result<(), CompileError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(value),
        r is Err ==> final(v)@ == old(v)@,
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
{
    // The push goes into room `reserve_one` made, so it cannot abort on an
    // allocation failure (verus/theorems/HL5.md).
    if crate::budget::reserve_one(v).is_err() {
        return Err(heap_failed());
    }
    crate::budget::push_within(v, value);
    Ok(())
}

/// `len` copies of `value`, for any `Copy` value: a reservation, then a
/// `push` per element. [`filled`] is faster where its precondition holds.
pub(super) fn try_filled<T: Copy>(len: usize, value: T) -> (r: Result<Vec<T>, CompileError>)
    ensures
        r matches Ok(v) ==> v@.len() == len && forall|i: int| 0 <= i < len ==> #[trigger] v@[i] == value,
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
{
    let mut v = Vec::new();
    if crate::vm::verify::vec_try_reserve_exact(&mut v, len).is_err() {
        return Err(heap_failed());
    }
    // `len` copies of `value` (a `v.resize(len, value)`, which clones; every
    // caller's `T` is `Copy`).
    while v.len() < len
        invariant
            v@.len() <= len,
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] == value,
            crate::budget::spec_capacity(&v) >= len,
        decreases len - v@.len(),
    {
        crate::budget::push_within(&mut v, value);
    }
    Ok(v)
}

/// `len` copies of `value` for a type whose clone of `value` is `value`
/// (every integer, `bool`, `None`): one reservation and one `resize`.
/// Prefer it to [`try_filled`] for such values; that one pushes element by
/// element, which checks the capacity each time, and is for the values
/// whose `clone` Verus does not know to be a copy (arrays, tuples, this
/// module's structs).
pub(super) fn filled<T: Copy>(len: usize, value: T) -> (r: Result<Vec<T>, CompileError>)
    requires
        forall|w: T| #[trigger] cloned(value, w) ==> w == value,
    ensures
        r matches Err(e) ==> e.code == crate::codes::ERROR_HEAP_FAILED,
        r matches Ok(v) ==> v@.len() == len && forall|i: int| 0 <= i < len ==> #[trigger] v@[i] == value,
{
    let mut v: Vec<T> = Vec::new();
    if crate::vm::verify::vec_try_reserve_exact(&mut v, len).is_err() {
        return Err(heap_failed());
    }
    crate::budget::resize_within(&mut v, len, value);
    proof {
        assert forall|i: int| 0 <= i < len implies #[trigger] v@[i] == value by {
            assert(cloned(value, v@[i]));
        }
    }
    Ok(v)
}

/// A first or required code unit and its flags (`REQ_*`), as upstream's
/// `firstcu`/`firstcuflags` pairs. The unit is kept even when the flags
/// say it is not set, because upstream compares it later.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cu {
    unit: u32,
    flags: u32,
}

impl Cu {
    const UNSET: Cu = Cu {
        unit: 0,
        flags: REQ_UNSET,
    };

    spec fn spec_is_set(self) -> bool {
        self.flags < REQ_NONE
    }

    #[verifier::when_used_as_spec(spec_is_set)]
    fn is_set(self) -> (r: bool)
        ensures
            r == self.spec_is_set(),
    {
        self.flags < REQ_NONE
    }

    fn none(self) -> (r: Cu)
        ensures
            r == (Cu { unit: self.unit, flags: REQ_NONE }),
    {
        Cu {
            unit: self.unit,
            flags: REQ_NONE,
        }
    }
}

/// The UTF-8 encoding of `c`, as upstream's `PRIV(ord2utf)` (surrogates
/// and out-of-range values included).
fn ord2utf(c: u32) -> ([u8; 4], usize) {
    let b = |v: u32| (v & 0xff) as u8;
    if c < 0x80 {
        ([b(c), 0, 0, 0], 1)
    } else if c < 0x800 {
        ([b(0xc0 | (c >> 6)), b(0x80 | (c & 0x3f)), 0, 0], 2)
    } else if c < 0x1_0000 {
        (
            [
                b(0xe0 | (c >> 12)),
                b(0x80 | ((c >> 6) & 0x3f)),
                b(0x80 | (c & 0x3f)),
                0,
            ],
            3,
        )
    } else {
        (
            [
                b(0xf0 | ((c >> 18) & 0x07)),
                b(0x80 | ((c >> 12) & 0x3f)),
                b(0x80 | ((c >> 6) & 0x3f)),
                b(0x80 | (c & 0x3f)),
            ],
            4,
        )
    }
}

/// A 256-bit start bitmap (`PCRE2_INFO_FIRSTBITMAP` layout: bit `c & 7` of
/// byte `c / 8`).
type Bitmap = [u8; 32];

fn set_bit(map: &mut Bitmap, c: u32)
    ensures
        forall|x: u32| #[trigger] bit_set(*final(map), x) <==> bit_set(*old(map), x) || (x == c && c < 256),
{
    let ghost m0 = *map;
    if let Some(byte) = map.get_mut((c / 8) as usize) {
        assert(c & 7 < 8) by (bit_vector);
        *byte |= 1 << (c & 7);
    }
    proof {
        broadcast use vstd::array::group_array_axioms;

        assert forall|x: u32| #[trigger] bit_set(*map, x) <==> bit_set(m0, x) || (x == c && c < 256) by {
            assert(c < 256 <==> c / 8 < 32) by (bit_vector);
            assert(x < 256 ==> x >> 3 == x / 8 && x & 7 < 8) by (bit_vector);
            if x < 256 {
                let b = m0[(x >> 3) as int];
                if c < 256 && x / 8 == c / 8 {
                    assert(map[(x >> 3) as int] == b | (1u8 << (c & 7)));
                    assert(((b | (1u8 << (c & 7))) & (1u8 << (x & 7)) != 0) == ((b & (1u8 << (x & 7)) != 0) || (x & 7) == (c
                        & 7))) by (bit_vector)
                        requires
                            x & 7 < 8,
                            c & 7 < 8,
                    ;
                    assert(x / 8 == c / 8 ==> ((x & 7) == (c & 7) <==> x == c)) by (bit_vector);
                } else {
                    assert(map[(x >> 3) as int] == b);
                }
            }
        }
    }
}

/// Whether `c` is in the bitmap of the characters below 256
/// ([`ClassSet::bitmap_below_256`]): bit `c % 64` of word `c / 64`.
fn member_below_256(words: &[u64; 4], c: u32) -> (r: bool)
    ensures
        c < 256 ==> r == bit(*words, c as int),
{
    match words.get((c / 64) as usize) {
        Some(w) => {
            let r = (*w >> (c % 64)) & 1 != 0;
            proof {
                let ww = *w;
                assert(c % 64 < 64);
                assert(((ww >> (c % 64)) & 1 != 0) == ((ww >> ((c % 64) as u64)) & 1u64 == 1u64)) by (bit_vector)
                    requires
                        c % 64 < 64,
                ;
                assert(c < 256 ==> (c / 64) as int == (c as int) / 64 && (c % 64) as int == (c as int) % 64);
            }
            r
        },
        None => false,
    }
}


/// What a one-character IR item compiles to upstream, as far as the study
/// cares.
#[derive(Clone, Copy, Debug)]
enum Leaf<'a> {
    /// `OP_CHAR`/`OP_CHARI`.
    Char { c: u32, caseless: bool },
    /// `OP_PROP PT_CLIST`: a caseless character with several other cases,
    /// as its Unicode caseless set (all of it, also without UTF).
    CaseSet(&'static [u32]),
    /// A class, or a `\d`-style type.
    Class(&'a ClassSet, Option<Esc>),
    /// `.` (`OP_ANY`), or any character (`OP_ALLANY`: DOTALL `.`,
    /// `\p{Any}`, `[^]`, `\C` without UTF).
    Dot { all: bool },
    /// `\C` in UTF mode (`OP_ANYBYTE`).
    AnyByte,
    /// `\R` (`OP_ANYNL`).
    AnyNl,
    /// A negated one-character class (`OP_NOT`, `OP_NOTI`, or
    /// `OP_NOTPROP PT_CLIST`).
    NotChar,
    /// An extended class upstream keeps as `OP_ECLASS` (or reduces to an
    /// `OP_XCLASS` with property tests).
    Eclass,
    /// A property test (`OP_PROP`/`OP_NOTPROP`).
    Prop,
    /// `\X` (`OP_EXTUNI`).
    Extuni,
    /// A class that matches nothing (`[]`, `\P{Any}`).
    Empty,
}


/// A `\d`-style escape as upstream's type opcodes see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Esc {
    /// `\d`, `\s`, `\w` (`OP_DIGIT` and friends), with the offset of the
    /// type's map in the tables' `cbits`.
    Type(usize),
    /// `\D`, `\S`, `\W`.
    NotType(usize),
    /// `\h` (`OP_HSPACE`).
    H,
    /// `\H`.
    NotH,
    /// `\v` (`OP_VSPACE`).
    V,
    /// `\V`.
    NotV,
}


/// The type opcode a type escape compiles to, outside `PCRE2_UCP`.
fn escape(t: CharType) -> (r: Option<Esc>)
    ensures
        t == CharType::Digit ==> r == Some(Esc::Type(CBIT_DIGIT)),
{
    Some(match t {
        CharType::Digit => Esc::Type(CBIT_DIGIT),
        CharType::NotDigit => Esc::NotType(CBIT_DIGIT),
        CharType::Space => Esc::Type(CBIT_SPACE),
        CharType::NotSpace => Esc::NotType(CBIT_SPACE),
        CharType::Word => Esc::Type(CBIT_WORD),
        CharType::NotWord => Esc::NotType(CBIT_WORD),
        CharType::HSpace => Esc::H,
        CharType::NotHSpace => Esc::NotH,
        CharType::VSpace => Esc::V,
        CharType::NotVSpace => Esc::NotV,
        _ => return None,
    })
}


/// A group-like node's compile facts (`compile_regex()`'s results).
#[derive(Clone, Copy, Debug)]
struct GroupFacts {
    first: Cu,
    req: Cu,
    /// Upstream's `group_return`: negative when the group can match an
    /// empty string.
    ret: i8,
}

/// `set_start_bits()` results.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ssb {
    Fail,
    Done,
    Continue,
}

/// A group's start bits: the result, the bits it set and how many calls
/// upstream makes to find them (its limit is [`CALL_LIMIT`]).
#[derive(Clone, Copy, Debug)]
struct GroupBits {
    rc: Ssb,
    bits: Bitmap,
    calls: u32,
}

/// A group-like node: its branches, as lists of items.
#[derive(Clone, Copy, Debug)]
enum Body {
    /// A bracket around `NodeId` (its alternatives, or one branch).
    Plain(NodeId),
    /// A conditional group: the condition, then "yes" and maybe "no".
    Cond(NodeId),
}

// `Cell`, opaque, for the `{0}` landing flag (verus/theorems/AW2.md,
// S-s2-13).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExCell<T: ?Sized>(Cell<T>);

/// A cleared flag (`Cell::new(false)`).
///
/// Trusted (seam S-s2-13): `Cell`.
#[verifier::external_body]
fn new_flag() -> Cell<bool> {
    Cell::new(false)
}

/// Sets `flag` (`Cell::set`).
///
/// Trusted (seam S-s2-13): `Cell`.
#[verifier::external_body]
fn flag_set(flag: &Cell<bool>) {
    flag.set(true)
}

/// Whether `flag` is set (`Cell::get`).
///
/// Trusted (seam S-s2-13): `Cell`.
#[verifier::external_body]
fn flag_get(flag: &Cell<bool>) -> bool {
    flag.get()
}

/// `v` is [`Study::next_significant`]'s table for a branch of `len` items:
/// one entry per position and the end, each at or after its position.
spec fn next_ok(v: Seq<(usize, Option<NodeId>)>, len: int) -> bool {
    &&& v.len() == len + 1
    &&& forall|p: int| 0 <= p < v.len() ==> p <= (#[trigger] v[p]).0 <= len
}

/// [`next_ok`] for a table not yet built (`None`) or built.
spec fn next_ok_opt(o: Option<Vec<(usize, Option<NodeId>)>>, len: int) -> bool {
    match o {
        Some(v) => next_ok(v@, len),
        None => true,
    }
}

/// The node a body's items are at or below.
spec fn body_bound(b: Body) -> nat {
    match b {
        Body::Plain(x) => x.spec_index(),
        Body::Cond(x) => x.spec_index(),
    }
}

/// The repeats written possessive (`\s{1,2}+`), one flag per node, taken
/// before auto-possessification makes more of them possessive. Upstream
/// wraps a written possessive repeat that has no possessive opcode in
/// `OP_ONCE` when it compiles it, and auto-possessification never does.
#[derive(Clone, Debug, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct WrittenPossessive(Vec<bool>);

impl WrittenPossessive {
    /// The possessive repeats of `ir` as they are now.
    pub fn of(ir: &Ir) -> (r: Result<WrittenPossessive, CompileError>)
        ensures
            crate::compile::subset::heap_err(r),
    {
        let mut flags = Vec::new();
        if crate::vm::verify::vec_try_reserve_exact(&mut flags, ir.nodes.len()).is_err() {
            return Err(heap_failed());
        }
        // (An `extend` over a `map` of the nodes.)
        let mut k: usize = 0;
        while k < ir.nodes.len()
            invariant
                k <= ir.nodes@.len(),
                flags@.len() == k,
                crate::budget::spec_capacity(&flags) >= ir.nodes@.len(),
            decreases ir.nodes@.len() - k,
        {
            let possessive = match &ir.nodes[k].kind {
                NodeKind::Repeat(r) => r.greed == Greed::Possessive,
                _ => false,
            };
            crate::budget::push_within(&mut flags, possessive);
            k += 1;
        }
        Ok(WrittenPossessive(flags))
    }

    fn get(&self, id: NodeId) -> bool {
        match self.0.get(id.index()) {
            Some(b) => *b,
            None => false,
        }
    }
}

/// The body of group-like node `id` in `ir`, or `None`.
fn body_of(ir: &Ir, id: NodeId) -> (r: Result<Option<Body>, CompileError>)
    requires
        ir.wf(),
    ensures
        r matches Ok(Some(b)) ==> body_bound(b) <= id.spec_index(),
        id.spec_index() < ir.nodes@.len() ==> r == Ok::<Option<Body>, CompileError>(sbody(ir.nodes@, id.spec_index() as int)),
{
    proof {
        NodeId::lemma_index_max(id);
        NodeId::lemma_index(id, id.spec_index() as usize);
    }
    let node = match ir.get(id) {
        Some(n) => n,
        None => return Err(internal()),
    };
    Ok(match &node.kind {
        NodeKind::Group(c)
        | NodeKind::Atomic(c)
        | NodeKind::Capture { child: c, .. }
        | NodeKind::ScanSubstring { child: c, .. }
        | NodeKind::ScriptRun { child: c, .. } => Some(Body::Plain(*c)),
        NodeKind::Lookaround(l) => Some(Body::Plain(l.child)),
        // Not group bodies themselves, but treated as non-capturing
        // brackets if they are ever quantified.
        NodeKind::Alternation(_) | NodeKind::Concat(_) => Some(Body::Plain(id)),
        NodeKind::Conditional(_) => Some(Body::Cond(id)),
        _ => None,
    })
}

/// The branches of one body: a range of [`Bodies::branches`]. `bound` is
/// the body's [`body_bound`], which every item is at or below.
#[derive(Clone, Copy)]
struct List {
    start: u32,
    end: u32,
    // Read only by the proofs.
    #[allow(dead_code)]
    bound: Ghost<nat>,
}

impl List {
    /// How many branches the list has.
    spec fn spec_len(self) -> int {
        if self.end >= self.start {
            self.end - self.start
        } else {
            0
        }
    }

    fn len(self) -> (r: usize)
        ensures
            r == self.spec_len(),
    {
        self.end.saturating_sub(self.start) as usize
    }
}

/// The items of each branch of `l` in `b`'s pool.
spec fn bview_of(b: Bodies, l: List) -> Seq<Seq<NodeId>> {
    Seq::new(
        l.spec_len() as nat,
        |k: int| b.items@.subrange(b.branches@[l.start + k].0 as int, b.branches@[l.start + k].1 as int),
    )
}

/// Branch `k` of `branches` is a range of `items` whose items are at or
/// below `bound`.
spec fn branch_in(items: Seq<NodeId>, branches: Seq<(u32, u32)>, k: int, bound: nat) -> bool {
    &&& branches[k].0 <= branches[k].1 <= items.len()
    &&& forall|j: int| branches[k].0 <= j < branches[k].1 ==> (#[trigger] items[j]).spec_index() <= bound
}

/// `l` is a range of `branches`, each at or below `l`'s bound.
spec fn list_in(items: Seq<NodeId>, branches: Seq<(u32, u32)>, l: List) -> bool {
    &&& l.start <= l.end <= branches.len()
    &&& forall|k: int| l.start <= k < l.end ==> #[trigger] branch_in(items, branches, k, l.bound@)
}

/// Every body's branches as lists of items, built once and read by every
/// pass: nested sequences are flattened and empty nodes dropped. The items
/// of all branches are one pool, each branch is a range of it and each
/// body a range of the branches, so the passes allocate nothing per body.
struct Bodies {
    items: Vec<NodeId>,
    /// Each branch: its range of `items`.
    branches: Vec<(u32, u32)>,
    /// Per node `id`: the branches of `Body::Plain(id)`.
    plain: Vec<List>,
    /// Per conditional node `id`: the branches of `Body::Cond(id)`.
    cond: Vec<List>,
}

impl Bodies {
    /// `l` is a range of the branches, each at or below `l`'s bound.
    spec fn list_ok(&self, l: List) -> bool {
        list_in(self.items@, self.branches@, l)
    }

    /// A body's slot: unbuilt, or its list, bounded by the body's node.
    spec fn slot_ok(&self, l: List, bound: nat) -> bool {
        l.start == u32::MAX || (self.list_ok(l) && l.bound@ == bound)
    }

    /// Every built list is sound and bounded by its body's node.
    spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.plain@.len() ==> #[trigger] self.slot_ok(self.plain@[i], i as nat)
        &&& forall|i: int| 0 <= i < self.cond@.len() ==> #[trigger] self.slot_ok(self.cond@[i], i as nat)
    }

    /// The pool and the branches only grow from `old`.
    spec fn grows(&self, old: &Self) -> bool {
        &&& old.items@.len() <= self.items@.len()
        &&& forall|j: int| 0 <= j < old.items@.len() ==> #[trigger] self.items@[j] == old.items@[j]
        &&& old.branches@.len() <= self.branches@.len()
        &&& forall|k: int| 0 <= k < old.branches@.len() ==> #[trigger] self.branches@[k] == old.branches@[k]
    }

    /// Growing keeps every sound list sound.
    proof fn lemma_grows(&self, old: &Self, l: List)
        requires
            self.grows(old),
            old.list_ok(l),
        ensures
            self.list_ok(l),
    {
        assert forall|k: int| l.start <= k < l.end implies #[trigger] branch_in(self.items@, self.branches@, k, l.bound@) by {
            assert(branch_in(old.items@, old.branches@, k, l.bound@));
            assert(self.branches@[k] == old.branches@[k]);
            assert forall|j: int|
                self.branches@[k].0 <= j < self.branches@[k].1 implies (#[trigger] self.items@[j]).spec_index()
                <= l.bound@ by {
                assert(old.items@[j].spec_index() <= l.bound@);
            }
        }
    }

    /// Growing the pool and the branches, with the slots as they were,
    /// keeps the bodies sound.
    proof fn lemma_grows_wf(&self, old: &Self)
        requires
            self.grows(old),
            old.wf(),
            self.plain@ == old.plain@,
            self.cond@ == old.cond@,
        ensures
            self.wf(),
    {
        assert forall|i: int| 0 <= i < self.plain@.len() implies #[trigger] self.slot_ok(
            self.plain@[i],
            i as nat,
        ) by {
            assert(old.slot_ok(old.plain@[i], i as nat));
            if self.plain@[i].start != u32::MAX {
                self.lemma_grows(old, self.plain@[i]);
            }
        }
        assert forall|i: int| 0 <= i < self.cond@.len() implies #[trigger] self.slot_ok(
            self.cond@[i],
            i as nat,
        ) by {
            assert(old.slot_ok(old.cond@[i], i as nat));
            if self.cond@[i].start != u32::MAX {
                self.lemma_grows(old, self.cond@[i]);
            }
        }
    }
}

// ---- The bodies' items (verus/theorems/DE1.md, the start bitmap) ----

/// The body of node `k` of `nodes`, as [`body_of`] reads it.
spec fn sbody(nodes: Seq<Node>, k: int) -> Option<Body> {
    match nodes[k].kind {
        NodeKind::Group(c)
        | NodeKind::Atomic(c)
        | NodeKind::Capture { child: c, .. }
        | NodeKind::ScanSubstring { child: c, .. }
        | NodeKind::ScriptRun { child: c, .. } => Some(Body::Plain(c)),
        NodeKind::Lookaround(l) => Some(Body::Plain(l.child)),
        NodeKind::Alternation(_) | NodeKind::Concat(_) => Some(Body::Plain(NodeId::spec_new(k as usize))),
        NodeKind::Conditional(_) => Some(Body::Cond(NodeId::spec_new(k as usize))),
        _ => None,
    }
}

/// The items of the branch node `id` is, as [`Bodies::push_items`] lists
/// them: a sequence's items' items in order, nothing for the empty
/// string, and the node itself for anything else.
spec fn flat(nodes: Seq<Node>, id: NodeId) -> Seq<NodeId>
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    if k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Concat(items) => flats(nodes, items@, k),
            NodeKind::Empty => Seq::empty(),
            _ => seq![id],
        }
    } else {
        seq![id]
    }
}

/// [`flat`] of each of `ids` below `k`, in order.
spec fn flats(nodes: Seq<Node>, ids: Seq<NodeId>, k: int) -> Seq<NodeId>
    decreases k, 0int, ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else if ids.last().spec_index() < k {
        flats(nodes, ids.drop_last(), k) + flat(nodes, ids.last())
    } else {
        flats(nodes, ids.drop_last(), k)
    }
}

/// What [`Bodies::push_items`]' stack has left to list, its top first.
spec fn fl_stack(nodes: Seq<Node>, st: Seq<NodeId>) -> Seq<NodeId>
    decreases st.len(),
{
    if st.len() == 0 {
        Seq::empty()
    } else {
        flat(nodes, st.last()) + fl_stack(nodes, st.drop_last())
    }
}

/// The branches of `Body::Plain(id)`, as [`Bodies::add_plain`] lists
/// them: an alternation's alternatives, or the one branch `id` is.
spec fn sbranches(nodes: Seq<Node>, id: NodeId) -> Seq<Seq<NodeId>> {
    let k = id.spec_index() as int;
    if k < nodes.len() && nodes[k].kind is Alternation {
        let alts = nodes[k].kind->Alternation_0@;
        Seq::new(alts.len(), |j: int| flat(nodes, alts[j]))
    } else {
        seq![flat(nodes, id)]
    }
}

/// [`flats`] of ids below `k` starts with the first one's.
proof fn lemma_flats_cons(nodes: Seq<Node>, ids: Seq<NodeId>, k: int)
    requires
        ids.len() > 0,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < k,
    ensures
        flats(nodes, ids, k) == flat(nodes, ids[0]) + flats(nodes, ids.subrange(1, ids.len() as int), k),
    decreases ids.len(),
{
    let t = ids.subrange(1, ids.len() as int);
    if ids.len() == 1 {
        assert(ids.drop_last() =~= Seq::<NodeId>::empty());
        assert(t =~= Seq::<NodeId>::empty());
        assert(ids.last() == ids[0]);
        assert(flats(nodes, ids, k) =~= flat(nodes, ids[0]));
        assert(flat(nodes, ids[0]) + flats(nodes, t, k) =~= flat(nodes, ids[0]));
    } else {
        let d = ids.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).spec_index() < k by {
            assert(d[j] == ids[j]);
        }
        lemma_flats_cons(nodes, d, k);
        assert(d.subrange(1, d.len() as int) =~= t.drop_last());
        assert(t.last() == ids.last());
        assert(d[0] == ids[0]);
        assert(ids.last() == ids[ids.len() - 1]);
        assert(ids.last().spec_index() < k);
        assert(flats(nodes, t, k) == flats(nodes, t.drop_last(), k) + flat(nodes, t.last()));
        assert(flats(nodes, ids, k) == flats(nodes, d, k) + flat(nodes, ids.last()));
        assert(flats(nodes, ids, k) =~= flat(nodes, ids[0]) + flats(nodes, t, k));
    }
}

/// Every item of [`flats`] is at or below one of `ids`, so below `k`,
/// and is in the arena no sequence and no empty node.
proof fn lemma_flats_items(nodes: Seq<Node>, ids: Seq<NodeId>, k: int)
    requires
        k <= nodes.len(),
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < k,
        forall|i: int| 0 <= i < nodes.len() ==> #[trigger] children_below(&nodes[i].kind, i),
    ensures
        forall|j: int| 0 <= j < flats(nodes, ids, k).len() ==> flat_item(nodes, #[trigger] flats(nodes, ids, k)[j], k),
    decreases k, 0int, ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).spec_index() < k by {
            assert(d[j] == ids[j]);
        }
        lemma_flats_items(nodes, d, k);
        assert(ids.last() == ids[ids.len() - 1]);
        lemma_flat_items(nodes, ids.last());
        let a = flats(nodes, d, k);
        let b = flat(nodes, ids.last());
        assert forall|j: int| 0 <= j < (a + b).len() implies flat_item(nodes, #[trigger] (a + b)[j], k) by {
            if j < a.len() {
                assert((a + b)[j] == a[j]);
            } else {
                assert((a + b)[j] == b[j - a.len()]);
            }
        }
    }
}

/// `x` is an item below `k` of a listed branch: in the arena, no sequence
/// and no empty node.
spec fn flat_item(nodes: Seq<Node>, x: NodeId, k: int) -> bool {
    &&& x.spec_index() < k
    &&& !(nodes[x.spec_index() as int].kind is Concat)
    &&& !(nodes[x.spec_index() as int].kind is Empty)
}

/// What [`Study::find_leaf`] gives a node outside UTF and UCP, as far as
/// the start bitmap's proof reads it: a literal is a character, caseless
/// as its options say, a caseless literal a caseless character, any other
/// one-character node no caseless set, and a node with children none.
spec fn leaf_ok(l: Option<Leaf<'_>>, node: Node) -> bool {
    &&& plain_leaf(&node.kind) ==> l is Some && !(l->0 is CaseSet)
    &&& (node.kind is Repeat || node.kind is Concat || node.kind is Alternation || node.kind is Group
        || node.kind is Capture || node.kind is Empty || node.kind is Assertion) ==> l is None
    &&& node.kind matches NodeKind::Literal(c) ==> l == Some(Leaf::Char { c, caseless: node.options.compile & CASELESS != 0 })
    &&& node.kind matches NodeKind::CaselessLiteral(cc) ==> l == Some(Leaf::Char { c: cc.c, caseless: true })
}

/// The classes of a pattern the direct emit takes: each of ASCII
/// characters ([`ascii_set`]), and every class shape recorded one of two
/// characters, a case pair's only on a class of that pair
/// (`cg_pcre2_syntax::subset`'s `shapes_ok`).
pub open spec fn cls_facts(ir: &Ir) -> bool {
    &&& cg_pcre2_syntax::subset::gshapes(ir.class_shapes@)
    &&& shapes_ok(ir.nodes@, ir.class_shapes@)
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> (#[trigger] ir.nodes@[k].kind matches NodeKind::Class(set) ==> ascii_set(&*set))
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> (#[trigger] ir.nodes@[k].kind matches NodeKind::Alternation(bs) ==> bs@.len() > 0)
}

/// What [`Study::find_leaf`] gives a class of [`cls_facts`] outside UTF
/// and UCP: the class, for a case pair its first character matched
/// caselessly, or for `[^c]` a negated character (`OP_NOT`), which alone
/// is `[^c]`'s ([`cg_pcre2_syntax::subset::ir_not`]).
spec fn cls_leaf(l: Option<Leaf<'_>>, node: Node) -> bool {
    &&& node.kind matches NodeKind::Class(set) ==> {
        ||| (l matches Some(Leaf::Char { c, caseless }) && caseless && c < 0x80 && set_chars(&*set) == pair_of(c))
        ||| (l matches Some(Leaf::Class(s, e)) && e is None && s.props@.len() == 0 && set_chars(s) == set_chars(&*set))
        ||| (l matches Some(Leaf::Class(s, e)) && e == Some(Esc::Type(CBIT_DIGIT)) && cg_pcre2_syntax::subset::ir_dig(&node))
        ||| (l matches Some(Leaf::NotChar) && cg_pcre2_syntax::subset::ir_not(&node))
    }
    &&& cg_pcre2_syntax::subset::ir_not(&node) ==> (l matches Some(Leaf::NotChar))
    &&& (node.kind is AnyChar || node.kind is AnyNotNewline) ==> l matches Some(Leaf::Dot { .. })
}

/// A one-character node of a pattern the direct emit takes: a literal,
/// caseless or not, a class, or `.` either way.
pub open spec fn plain_leaf(kind: &NodeKind) -> bool {
    ||| *kind is Literal
    ||| *kind is CaselessLiteral
    ||| *kind is Class
    ||| *kind is AnyChar
    ||| *kind is AnyNotNewline
}

/// Node `k` of `nodes` makes a group below it optional: a greedy `?` of
/// a `Group` or a `Capture`, upstream's OP_BRAZERO before the bracket.
pub open spec fn opt_node(nodes: Seq<Node>, k: int) -> bool {
    nodes[k].kind matches NodeKind::Repeat(r) && r.child.spec_index() < k && (nodes[r.child.spec_index() as int].kind is Group
        || nodes[r.child.spec_index() as int].kind is Capture) && r.min == 0 && r.max == Some(1u32) && r.greed == Greed::Greedy
}

/// Node `k` of `nodes` is one of a pattern the direct emit takes
/// (verus/theorems/DE1.md): a [`plain_leaf`], a repeat of one by `*`,
/// `+` or `?`, a greedy `?` of a group of either kind ([`opt_node`]), a
/// sequence of no sequence and no empty node, an alternation, a group,
/// capturing or not, the empty string, or `^` or `$` outside `MULTILINE`.
pub open spec fn plain_node(nodes: Seq<Node>, k: int) -> bool {
    match nodes[k].kind {
        NodeKind::Assertion(a) => a is Circ || a is Dollar,
        NodeKind::Repeat(r) => {
            &&& r.child.spec_index() < k
            &&& (opt_node(nodes, k) || {
                &&& plain_leaf(&nodes[r.child.spec_index() as int].kind)
                &&& r.min <= 1
                &&& (r.max is None || r.max == Some(1u32))
            })
        },
        NodeKind::Concat(items) => forall|j: int|
            0 <= j < items@.len() ==> {
                &&& !(nodes[(#[trigger] items@[j]).spec_index() as int].kind is Concat)
                &&& !(nodes[items@[j].spec_index() as int].kind is Empty)
            },
        NodeKind::Alternation(_) | NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Empty => true,
        kind => plain_leaf(&kind),
    }
}

/// The IR is one of a pattern the direct emit takes: every node a
/// [`plain_node`].
pub open spec fn plain_ir(ir: &Ir) -> bool {
    &&& ir.wf()
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] plain_node(ir.nodes@, k)
}

/// Every item of [`flat`] of node `id` in the arena is at or below it.
proof fn lemma_flat_items(nodes: Seq<Node>, id: NodeId)
    requires
        id.spec_index() < nodes.len(),
        forall|i: int| 0 <= i < nodes.len() ==> #[trigger] children_below(&nodes[i].kind, i),
    ensures
        forall|j: int| 0 <= j < flat(nodes, id).len() ==> flat_item(nodes, #[trigger] flat(nodes, id)[j], id.spec_index() as int + 1),
        nodes[id.spec_index() as int].kind is Concat ==> forall|j: int| 0 <= j < flat(nodes, id).len() ==> flat_item(
            nodes,
            #[trigger] flat(nodes, id)[j],
            id.spec_index() as int,
        ),
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    assert(children_below(&nodes[k].kind, k));
    match nodes[k].kind {
        NodeKind::Concat(items) => {
            assert(flat(nodes, id) == flats(nodes, items@, k));
            lemma_flats_items(nodes, items@, k);
        },
        NodeKind::Empty => {
            assert(flat(nodes, id) =~= Seq::<NodeId>::empty());
        },
        _ => {
            assert(flat(nodes, id) == seq![id]);
        },
    }
}

/// Every item of [`sbranches`] of node `x` is a listed item at or below
/// `x`, and below it for an alternation or a sequence.
proof fn lemma_sbranches_items(nodes: Seq<Node>, x: NodeId)
    requires
        x.spec_index() < nodes.len(),
        forall|i: int| 0 <= i < nodes.len() ==> #[trigger] children_below(&nodes[i].kind, i),
    ensures
        forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() ==> flat_item(
                nodes,
                #[trigger] sbranches(nodes, x)[i][j],
                x.spec_index() as int + 1,
            ),
        nodes[x.spec_index() as int].kind is Alternation || nodes[x.spec_index() as int].kind is Concat ==> forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() ==> flat_item(
                nodes,
                #[trigger] sbranches(nodes, x)[i][j],
                x.spec_index() as int,
            ),
{
    let k = x.spec_index() as int;
    assert(children_below(&nodes[k].kind, k));
    if nodes[k].kind is Alternation {
        let alts = nodes[k].kind->Alternation_0@;
        assert forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() implies flat_item(
            nodes,
            #[trigger] sbranches(nodes, x)[i][j],
            k,
        ) by {
            assert(sbranches(nodes, x)[i] == flat(nodes, alts[i]));
            assert(alts[i].spec_index() < k);
            lemma_flat_items(nodes, alts[i]);
            assert(flat_item(nodes, flat(nodes, alts[i])[j], alts[i].spec_index() as int + 1));
        }
    } else {
        assert(sbranches(nodes, x) == seq![flat(nodes, x)]);
        lemma_flat_items(nodes, x);
        assert forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() implies flat_item(
            nodes,
            #[trigger] sbranches(nodes, x)[i][j],
            k + 1,
        ) by {
            assert(sbranches(nodes, x)[i] == flat(nodes, x));
            assert(flat_item(nodes, flat(nodes, x)[j], k + 1));
        }
    }
}

/// The branches' items of the body of node `k`, a group of either kind,
/// an alternation or a sequence, are listed items below `k`.
proof fn lemma_body_items(nodes: Seq<Node>, k: int, x: NodeId)
    requires
        0 <= k < nodes.len(),
        k <= usize::MAX,
        sbody(nodes, k) == Some(Body::Plain(x)),
        nodes[k].kind is Group || nodes[k].kind is Capture || nodes[k].kind is Alternation || nodes[k].kind is Concat,
        forall|i: int| 0 <= i < nodes.len() ==> #[trigger] children_below(&nodes[i].kind, i),
    ensures
        x.spec_index() < nodes.len(),
        forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() ==> flat_item(
                nodes,
                #[trigger] sbranches(nodes, x)[i][j],
                k,
            ),
{
    assert(children_below(&nodes[k].kind, k));
    if nodes[k].kind is Alternation || nodes[k].kind is Concat {
        NodeId::lemma_index(x, k as usize);
        assert(x == NodeId::spec_new(k as usize));
        assert(x.spec_index() == k);
        lemma_sbranches_items(nodes, x);
    } else {
        assert(x.spec_index() < k);
        lemma_sbranches_items(nodes, x);
        assert forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() implies flat_item(
            nodes,
            #[trigger] sbranches(nodes, x)[i][j],
            k,
        ) by {
            assert(flat_item(nodes, sbranches(nodes, x)[i][j], x.spec_index() as int + 1));
        }
    }
}

/// The branch `items` starts with a literal, caseless or not, after an
/// anchor ([`anc_kind`]) or not.
spec fn lit_first(nodes: Seq<Node>, items: Seq<NodeId>) -> bool {
    ||| (items.len() > 0 && lit_kind(&nodes[items[0].spec_index() as int].kind))
    ||| (items.len() > 1 && anc_kind(&nodes[items[0].spec_index() as int].kind) && lit_kind(
        &nodes[items[1].spec_index() as int].kind,
    ))
}

/// The node is `^` or `$` outside `MULTILINE`.
pub open spec fn anc_kind(kind: &NodeKind) -> bool {
    *kind matches NodeKind::Assertion(a) && (a is Circ || a is Dollar)
}

/// The pattern's one branch starts with a literal ([`lit_first`]): the
/// study then has a first code unit, and no start bitmap.
spec fn lead_lit(ir: &Ir) -> bool {
    let bs = sbranches(ir.nodes@, ir.root);
    bs.len() == 1 && lit_first(ir.nodes@, bs[0])
}

/// The node is a literal, caseless or not.
pub open spec fn lit_kind(kind: &NodeKind) -> bool {
    *kind is Literal || *kind is CaselessLiteral
}

/// The pattern starts with a literal, caseless or not: its root is one,
/// or a sequence whose first item is one, or whose first item is an
/// anchor ([`anc_kind`]) and second one.
pub open spec fn root_lit(ir: &Ir) -> bool {
    let r = ir.root.spec_index() as int;
    ||| lit_kind(&ir.nodes@[r].kind)
    ||| (ir.nodes@[r].kind matches NodeKind::Concat(items) && items@.len() > 0 && lit_kind(
        &ir.nodes@[items@[0].spec_index() as int].kind,
    ))
    ||| (ir.nodes@[r].kind matches NodeKind::Concat(items) && items@.len() > 1 && anc_kind(
        &ir.nodes@[items@[0].spec_index() as int].kind,
    ) && lit_kind(&ir.nodes@[items@[1].spec_index() as int].kind))
}

/// The pattern starts with a literal ([`root_lit`]) outside UTF and UCP.
/// With the built-in tables the study makes no start bitmap for such a
/// pattern: its start bits are that one character, or it and its other
/// case (ASCII letters 0x20 apart, in different bytes of the bitmap),
/// which [`study_bitmap`] makes a first code unit, if `compile_regex()`
/// has not already. So a fast-tier compile with the built-in tables,
/// which keeps only the bitmap, skips the study for it (engine.rs;
/// verus/theorems/CT1.md item 6). The caller's tables can pair two
/// characters that [`Study::bitmap_pair`] keeps as a bitmap.
pub open spec fn lit_start(ir: &Ir) -> bool {
    &&& root_lit(ir)
    &&& lit_start_in(ir)
    &&& ir.options.compile & UTF == 0
    &&& ir.options.compile & UCP == 0
}

/// The nodes [`root_lit`] reads are in the arena.
pub open spec fn lit_start_in(ir: &Ir) -> bool {
    let r = ir.root.spec_index() as int;
    &&& r < ir.nodes@.len()
    &&& (ir.nodes@[r].kind matches NodeKind::Concat(items) ==> forall|j: int|
        0 <= j < items@.len() && j < 2 ==> (#[trigger] items@[j]).spec_index() < ir.nodes@.len())
}

/// Whether [`lit_start`] holds of `ir`.
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
pub fn lit_start_of(ir: &Ir) -> (r: bool)
    ensures
        r == lit_start(ir),
{
    if ir.options.compile & UTF != 0 || ir.options.compile & UCP != 0 {
        return false;
    }
    let root = match ir.get(ir.root) {
        Some(n) => n,
        None => return false,
    };
    let items = match &root.kind {
        NodeKind::Literal(_) | NodeKind::CaselessLiteral(_) => return true,
        NodeKind::Concat(items) => items,
        _ => return false,
    };
    if items.len() == 0 {
        return false;
    }
    let first = match ir.get(items[0]) {
        Some(n) => n,
        None => return false,
    };
    let second = if items.len() > 1 {
        match ir.get(items[1]) {
            Some(n) => Some(n),
            None => return false,
        }
    } else {
        None
    };
    match &first.kind {
        NodeKind::Literal(_) | NodeKind::CaselessLiteral(_) => return true,
        NodeKind::Assertion(Anchor::Circ) | NodeKind::Assertion(Anchor::Dollar { .. }) => {},
        _ => return false,
    }
    match second {
        Some(n) => matches!(&n.kind, NodeKind::Literal(_) | NodeKind::CaselessLiteral(_)),
        None => false,
    }
}

/// A [`plain_ir`] pattern that starts with a literal is [`lead_lit`].
proof fn lemma_lead_lit(ir: &Ir)
    requires
        plain_ir(ir),
        root_lit(ir),
    ensures
        lead_lit(ir),
{
    let nodes = ir.nodes@;
    let r = ir.root.spec_index() as int;
    assert(children_below(&nodes[r].kind, r));
    assert(sbranches(nodes, ir.root) == seq![flat(nodes, ir.root)]);
    if lit_kind(&nodes[r].kind) {
        assert(flat(nodes, ir.root) == seq![ir.root]);
    } else {
        let items = nodes[r].kind->Concat_0@;
        assert(flat(nodes, ir.root) == flats(nodes, items, r));
        lemma_flats_cons(nodes, items, r);
        assert(items[0].spec_index() < r);
        assert(!(nodes[items[0].spec_index() as int].kind is Concat));
        assert(flat(nodes, items[0]) == seq![items[0]]);
        assert(flat(nodes, ir.root)[0] == items[0]);
        if !lit_kind(&nodes[items[0].spec_index() as int].kind) {
            // An anchor, then a literal.
            let t = items.subrange(1, items.len() as int);
            lemma_flats_cons(nodes, t, r);
            assert(t[0] == items[1]);
            assert(items[1].spec_index() < r);
            assert(flat(nodes, items[1]) == seq![items[1]]);
            assert(flat(nodes, ir.root)[1] == items[1]);
        }
    }
}

// ---- The start bits' values (verus/theorems/DE1.md, item 13) ----

/// What `set_start_bits()` has found so far on a [`plain_ir`]: its
/// result, the characters its bits hold (all below 256) and its calls.
// Read only in specifications.
#[allow(dead_code)]
ghost struct Sb {
    rc: Ssb,
    bits: ISet<u32>,
    calls: u32,
}

/// `a + b`, as `u32::saturating_add`.
pub open spec fn sat(a: u32, b: u32) -> u32 {
    if a as int + b as int > u32::MAX as int {
        u32::MAX
    } else {
        (a + b) as u32
    }
}

/// `a.saturating_mul(b)`.
pub open spec fn msat(a: u32, b: u32) -> u32 {
    if a as int * b as int > u32::MAX as int {
        u32::MAX
    } else {
        (a * b) as u32
    }
}

/// The calls a bracket item makes past the first scan of its bracket
/// (`c` calls each): the brackets `wrap` around it, and past a
/// `Continue` (`cont`) its other `copies - 1` copies and its `opt` nested
/// OP_BRAZERO copies with the `opt - 1` OP_BRAs that nest them (#1976).
pub open spec fn group_extra(cont: bool, c: u32, copies: u32, opt: u32, wrap: u32) -> u32 {
    let more = if copies >= 1 {
        msat(c, (copies - 1) as u32)
    } else {
        0
    };
    let nested = if opt >= 1 {
        sat(msat(c, opt), (opt - 1) as u32)
    } else {
        0
    };
    sat(
        if cont {
            sat(more, nested)
        } else {
            0
        },
        wrap,
    )
}

/// A bracket repeated `min..=max` times (`min` at least 1), written
/// possessive or not: how many nested OP_BRAZERO copies follow its `min`
/// copies (a maximum above the minimum), and how many brackets wrap them:
/// a possessive repeat is wrapped in OP_ONCE when it has a maximum or
/// more than one copy (an unlimited one of one copy is OP_BRAPOS) (#1976).
fn rep_extra(min: u32, max: Option<u32>, possessive: bool) -> (r: (u32, u32))
    ensures
        max == Some(min) && !possessive ==> r == (0u32, 0u32),
{
    let opt: u32 = match max {
        Some(m) if m > min => m - min,
        _ => 0,
    };
    // (A `u32::from` of the test.)
    let wrap: u32 = if possessive && (min > 1 || max.is_some()) {
        1
    } else {
        0
    };
    (opt, wrap)
}

/// `a.saturating_add(b)`.
pub(crate) fn sat_add(a: u32, b: u32) -> (r: u32)
    ensures
        r == sat(a, b),
{
    if a > u32::MAX - b {
        u32::MAX
    } else {
        a + b
    }
}

/// A bitmap holds exactly the characters `s`.
pub open spec fn holds(m: [u8; 32], s: ISet<u32>) -> bool {
    forall|x: u32| #[trigger] bit_set(m, x) <==> s.contains(x)
}

/// What a body's branches start with: no bits, one call.
spec fn sb_init() -> Sb {
    Sb { rc: Ssb::Done, bits: ISet::empty(), calls: 1 }
}

/// The characters below 256 a one-character node of a [`plain_ir`] adds
/// to the start bits, with the default tables outside UTF and UCP: a
/// character's code unit and, matched caselessly, its flip; a class's
/// characters.
pub open spec fn leaf_set(n: Node) -> ISet<u32> {
    match n.kind {
        NodeKind::Literal(c) => ISet::new(
            |x: u32| x == c & 0xff || (n.options.compile & CASELESS != 0 && c < 256 && x == c_flip(c as int) as u32),
        ),
        NodeKind::CaselessLiteral(cc) => ISet::new(|x: u32| x == cc.c & 0xff || (cc.c < 256 && x == c_flip(cc.c as int) as u32)),
        NodeKind::Class(set) => ISet::new(|x: u32| x < 256 && set_chars(&*set).contains(x)),
        _ => ISet::empty(),
    }
}

/// A one-character node the start bits give up on: `.` either way, or
/// `[^c]` (`OP_NOT`).
pub open spec fn leaf_fail(n: Node) -> bool {
    n.kind is AnyChar || n.kind is AnyNotNewline || cg_pcre2_syntax::subset::ir_not(&n)
}

/// A bracket's bits `g` added to `o`: its bits and calls, then on past it
/// if it can match empty, stopping if not, giving up if it gave up
/// (`bits_group_step`, one copy).
spec fn sb_group(o: Sb, g: Sb) -> (Sb, Step) {
    (
        Sb { rc: o.rc, bits: o.bits.union(g.bits), calls: sat(o.calls, g.calls) },
        match g.rc {
            Ssb::Done => Step::Stop,
            Ssb::Continue => Step::Next,
            Ssb::Fail => Step::Fail,
        },
    )
}

/// `set_start_bits()` on item `id` of a [`plain_ir`], `o` found before
/// (`bits_item`): a character or class adds its characters and stops, or
/// with a zero minimum goes on; `.` gives up; a group adds its body's
/// bits ([`sb_group`]), and an optional one (OP_BRAZERO) then goes on
/// unless they gave up; `^` goes on and `$` gives up. `k` bounds the
/// bodies read: a group's child, or an alternation, below it.
spec fn sb_item(nodes: Seq<Node>, k: int, id: NodeId, o: Sb) -> (Sb, Step)
    decreases k, 0int, 0int,
{
    let i = id.spec_index() as int;
    if i >= nodes.len() {
        (o, Step::Fail)
    } else {
        match nodes[i].kind {
            NodeKind::Assertion(a) => if a is Circ {
                (o, Step::Next)
            } else {
                (o, Step::Fail)
            },
            NodeKind::Repeat(r) => {
                let t = r.child.spec_index() as int;
                if t < nodes.len() && (nodes[t].kind is Group || nodes[t].kind is Capture) {
                    let c = if nodes[t].kind is Group {
                        nodes[t].kind->Group_0
                    } else {
                        nodes[t].kind->Capture_child
                    };
                    if 0 <= c.spec_index() < k {
                        let g = sb_body(nodes, c);
                        (
                            Sb { rc: o.rc, bits: o.bits.union(g.bits), calls: sat(o.calls, g.calls) },
                            if g.rc == Ssb::Fail {
                                Step::Fail
                            } else {
                                Step::Next
                            },
                        )
                    } else {
                        (o, Step::Fail)
                    }
                } else if t >= nodes.len() || leaf_fail(nodes[t]) {
                    (o, Step::Fail)
                } else {
                    (
                        Sb { rc: o.rc, bits: o.bits.union(leaf_set(nodes[t])), calls: o.calls },
                        if r.min == 0 {
                            Step::Next
                        } else {
                            Step::Stop
                        },
                    )
                }
            },
            NodeKind::Group(c) => if 0 <= c.spec_index() < k {
                sb_group(o, sb_body(nodes, c))
            } else {
                (o, Step::Fail)
            },
            NodeKind::Capture { child: c, .. } => if 0 <= c.spec_index() < k {
                sb_group(o, sb_body(nodes, c))
            } else {
                (o, Step::Fail)
            },
            NodeKind::Alternation(_) => if i < k {
                sb_group(o, sb_body(nodes, id))
            } else {
                (o, Step::Fail)
            },
            kind => if leaf_fail(nodes[i]) {
                (o, Step::Fail)
            } else {
                (Sb { rc: o.rc, bits: o.bits.union(leaf_set(nodes[i])), calls: o.calls }, Step::Stop)
            },
        }
    }
}

/// A branch's `items` from `i` on, `o` found before (`bits_branches`'
/// inner loop): the bits, and whether the branch ended (0), stopped at a
/// mandatory item (1) or gave up (2).
spec fn sb_items(nodes: Seq<Node>, k: int, items: Seq<NodeId>, i: int, o: Sb) -> (Sb, u8)
    decreases k, 0int, items.len() - i,
{
    if i < 0 || i >= items.len() {
        (o, 0u8)
    } else {
        let (o2, s) = sb_item(nodes, k, items[i], o);
        match s {
            Step::Next => sb_items(nodes, k, items, i + 1, o2),
            Step::Stop => (o2, 1u8),
            _ => (o2, 2u8),
        }
    }
}

/// A body's branches `bs` from `bi` on, `o` found before
/// (`bits_branches`): a branch that ends makes the result `Continue`, one
/// that gives up makes it `Fail`.
spec fn sb_brs(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, bi: int, o: Sb) -> Sb
    decreases k, 1int, bs.len() - bi,
{
    if bi < 0 || bi >= bs.len() {
        o
    } else {
        let (o2, st) = sb_items(nodes, k, bs[bi], 0, o);
        if st == 2 {
            Sb { rc: Ssb::Fail, bits: o2.bits, calls: o2.calls }
        } else if st == 0 {
            sb_brs(nodes, k, bs, bi + 1, Sb { rc: Ssb::Continue, bits: o2.bits, calls: o2.calls })
        } else {
            sb_brs(nodes, k, bs, bi + 1, o2)
        }
    }
}

/// The start bits of `Body::Plain(x)` of a [`plain_ir`]
/// (`bits_branches` from [`sb_init`]).
spec fn sb_body(nodes: Seq<Node>, x: NodeId) -> Sb
    decreases x.spec_index(), 2int,
{
    sb_brs(nodes, x.spec_index() as int, sbranches(nodes, x), 0, sb_init())
}

/// `start_bits`' memo: each body node below `lim` holds its body's bits.
spec fn memo_ok(nodes: Seq<Node>, memo: Seq<Option<GroupBits>>, lim: int) -> bool {
    &&& memo.len() == nodes.len()
    &&& forall|j: int|
        0 <= j < lim && j < nodes.len() ==> (#[trigger] sbody(nodes, j) matches Some(Body::Plain(x)) ==> (memo[j] matches Some(
            g,
        ) && gb_is(g, sb_body(nodes, x))))
}

/// Item `id` of a [`plain_ir`] starts with `^` for the anchoring scans
/// (`is_anchored()`, `is_startline()`): it is `^`, or a group or an
/// alternation every branch of whose body does ([`ca_body`]). `k` bounds
/// the bodies read, as [`sb_item`]'s.
spec fn ca_item(nodes: Seq<Node>, k: int, id: NodeId) -> bool
    decreases k, 0int, 0int,
{
    let i = id.spec_index() as int;
    if i >= nodes.len() {
        false
    } else {
        match nodes[i].kind {
            NodeKind::Assertion(a) => a is Circ,
            NodeKind::Group(c) => 0 <= c.spec_index() < k && ca_body(nodes, c),
            NodeKind::Capture { child: c, .. } => 0 <= c.spec_index() < k && ca_body(nodes, c),
            NodeKind::Alternation(_) => i < k && ca_body(nodes, id),
            _ => false,
        }
    }
}

/// Every branch of `bs` from `bi` on starts with `^` ([`ca_item`]).
spec fn ca_brs(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, bi: int) -> bool
    decreases k, 1int, bs.len() - bi,
{
    if bi < 0 || bi >= bs.len() {
        true
    } else {
        bs[bi].len() > 0 && ca_item(nodes, k, bs[bi][0]) && ca_brs(nodes, k, bs, bi + 1)
    }
}

/// Every branch of `Body::Plain(x)` starts with `^` ([`ca_item`]).
/// Opaque: past the anchoring scans it is compared, not read.
#[verifier::opaque]
spec fn ca_body(nodes: Seq<Node>, x: NodeId) -> bool
    decreases x.spec_index(), 2int,
{
    ca_brs(nodes, x.spec_index() as int, sbranches(nodes, x), 0)
}

/// [`ca_brs`] branch by branch.
proof fn lemma_ca_brs(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, bi: int)
    requires
        0 <= bi,
    ensures
        ca_brs(nodes, k, bs, bi) <==> forall|i: int| bi <= i < bs.len() ==> (#[trigger] bs[i]).len() > 0 && ca_item(nodes, k, bs[i][0]),
    decreases bs.len() - bi,
{
    if bi < bs.len() {
        lemma_ca_brs(nodes, k, bs, bi + 1);
    }
}

/// Whether `set_start_bits()` stops, goes on or gives up at an item does
/// not depend on the bits found before it.
proof fn lemma_item_step(nodes: Seq<Node>, k: int, id: NodeId, o1: Sb, o2: Sb)
    ensures
        sb_item(nodes, k, id, o1).1 == sb_item(nodes, k, id, o2).1,
{
}

/// A body's start bits give up when one of its branches gives up at its
/// first item.
proof fn lemma_brs_fail(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, bi: int, o: Sb, i: int)
    requires
        0 <= bi <= i < bs.len(),
        bs[i].len() > 0,
        sb_item(nodes, k, bs[i][0], sb_init()).1 is Fail,
    ensures
        sb_brs(nodes, k, bs, bi, o).rc == Ssb::Fail,
    decreases i - bi,
{
    let (o2, st) = sb_items(nodes, k, bs[bi], 0, o);
    if bi == i {
        lemma_item_step(nodes, k, bs[i][0], o, sb_init());
        assert(st == 2);
    } else if st != 2 {
        if st == 0 {
            lemma_brs_fail(nodes, k, bs, bi + 1, Sb { rc: Ssb::Continue, bits: o2.bits, calls: o2.calls }, i);
        } else {
            lemma_brs_fail(nodes, k, bs, bi + 1, o2, i);
        }
    }
}

/// Node `j` has a body whose start bits give up or every branch of which
/// starts with `^` (`line_top`'s memo entry may be set).
spec fn line_led(nodes: Seq<Node>, j: int) -> bool {
    sbody(nodes, j) matches Some(Body::Plain(x)) && (sb_body(nodes, x).rc == Ssb::Fail || ca_body(nodes, x))
}

/// `line_top`'s memo: an entry set only for a body whose start bits give
/// up or every branch of which starts with `^` ([`line_led`]).
spec fn memo_line(nodes: Seq<Node>, memo: Seq<[bool; 2]>) -> bool {
    &&& memo.len() == nodes.len()
    &&& forall|j: int| 0 <= j < memo.len() ==> (#[trigger] memo[j][0] || memo[j][1]) ==> line_led(nodes, j)
}

/// `line_top`'s memo below `lim`: both entries set for a body every branch
/// of which starts with `^`.
spec fn memo_full(nodes: Seq<Node>, memo: Seq<[bool; 2]>, lim: int) -> bool {
    &&& memo.len() == nodes.len()
    &&& forall|j: int|
        0 <= j < lim && j < nodes.len() ==> (#[trigger] sbody(nodes, j) matches Some(Body::Plain(x)) && ca_body(nodes, x) ==> memo[j][0]
            && memo[j][1])
}

/// A [`memo_line`] entry set is a body of [`line_led`].
proof fn lemma_line_at(nodes: Seq<Node>, memo: Seq<[bool; 2]>, j: int)
    requires
        memo_line(nodes, memo),
        0 <= j < memo.len(),
    ensures
        (memo[j][0] || memo[j][1]) ==> line_led(nodes, j),
{
}

/// [`memo_line`] with node `index`'s entry `r`.
proof fn lemma_line_next(nodes: Seq<Node>, memo: Seq<[bool; 2]>, index: int, r: [bool; 2])
    requires
        memo_line(nodes, memo),
        0 <= index < memo.len(),
        (r[0] || r[1]) ==> line_led(nodes, index),
    ensures
        memo_line(nodes, memo.update(index, r)),
{
    let m = memo.update(index, r);
    assert forall|j: int| 0 <= j < m.len() implies (#[trigger] m[j][0] || m[j][1]) ==> line_led(nodes, j) by {
        if j != index {
            assert(m[j] == memo[j]);
        }
    }
}

/// [`memo_full`] one node further, node `index`'s entry `r`.
proof fn lemma_full_next(nodes: Seq<Node>, memo: Seq<[bool; 2]>, index: int, r: [bool; 2])
    requires
        memo_full(nodes, memo, index),
        0 <= index < memo.len(),
        (sbody(nodes, index) matches Some(Body::Plain(x)) && ca_body(nodes, x)) ==> r[0] && r[1],
    ensures
        memo_full(nodes, memo.update(index, r), index + 1),
{
    let m = memo.update(index, r);
    assert forall|j: int|
        0 <= j < index + 1 && j < nodes.len() implies (#[trigger] sbody(nodes, j) matches Some(Body::Plain(x)) && ca_body(nodes, x)
        ==> m[j][0] && m[j][1]) by {
        if j != index {
            assert(m[j] == memo[j]);
        }
    }
}

/// [`memo_ok`] one node further: node `index` given its entry `e`, its
/// body's bits if it has one.
proof fn lemma_memo_next(nodes: Seq<Node>, memo: Seq<Option<GroupBits>>, index: int, e: Option<GroupBits>)
    requires
        0 <= index < nodes.len(),
        memo_ok(nodes, memo, index),
        sbody(nodes, index) matches Some(Body::Plain(x)) ==> (e matches Some(g) && gb_is(g, sb_body(nodes, x))),
    ensures
        memo_ok(nodes, memo.update(index, e), index + 1),
{
    let m = memo.update(index, e);
    assert forall|j: int|
        0 <= j < index + 1 && j < nodes.len() implies (#[trigger] sbody(nodes, j) matches Some(Body::Plain(y)) ==> (m[j] matches Some(
        g,
    ) && gb_is(g, sb_body(nodes, y)))) by {
        if j < index {
            assert(m[j] == memo[j]);
        }
    }
}

/// The exec bits `g` are `s`.
spec fn gb_is(g: GroupBits, s: Sb) -> bool {
    &&& g.rc == s.rc
    &&& g.calls == s.calls
    &&& holds(g.bits, s.bits)
}

// ---- A first code unit leaves no start bitmap ----

/// The start bits a first code unit `f` allows: its unit, and matched
/// caselessly its flip.
spec fn cp(f: Cu) -> ISet<u32> {
    ISet::new(|x: u32| x == f.unit || (f.flags & REQ_CASELESS != 0 && f.unit < 256 && x == c_flip(f.unit as int) as u32))
}

/// Every character of `a` is in `b` or `c`.
spec fn sub(a: ISet<u32>, b: ISet<u32>, c: ISet<u32>) -> bool {
    forall|x: u32| #[trigger] a.contains(x) ==> b.contains(x) || c.contains(x)
}

/// What an item's compile facts, its first code unit going from `f0` to
/// `f1`, say of its start bits `r` from `o`: still unset, it adds nothing
/// and the scan goes on; newly set, the scan stops at bits it allows; or
/// the scan gives up. A first code unit set stays so, and none stays none.
spec fn item_rel(f0: Cu, f1: Cu, o: Sb, r: (Sb, Step)) -> bool {
    &&& f0.flags == REQ_UNSET ==> {
        &&& f1.flags == REQ_UNSET ==> r.1 is Fail || (r.1 is Next && r.0.bits == o.bits)
        &&& f1.is_set() ==> f1.unit < 256 && (r.1 is Fail || (r.1 is Stop && sub(r.0.bits, o.bits, cp(f1)) && r.0.bits.contains(
            f1.unit,
        )))
    }
    &&& f0.flags == REQ_NONE ==> f1.flags == REQ_NONE
    &&& f0.is_set() ==> f1 == f0
}

/// [`item_rel`] for every `o`.
spec fn item_all(nodes: Seq<Node>, k: int, id: NodeId, f0: Cu, f1: Cu) -> bool {
    forall|o: Sb| #[trigger] item_rel(f0, f1, o, sb_item(nodes, k, id, o))
}

/// A branch's start bits `r` from `o`, for its first code unit `f`: unset,
/// the branch ends having added nothing; set, it stops at bits `f`
/// allows; or it gives up.
spec fn br_rel(f: Cu, o: Sb, r: (Sb, u8)) -> bool {
    &&& f.flags == REQ_UNSET ==> r.1 == 2 || (r.1 == 0 && r.0.bits == o.bits)
    &&& f.is_set() ==> f.unit < 256 && (r.1 == 2 || (r.1 == 1 && sub(r.0.bits, o.bits, cp(f)) && r.0.bits.contains(f.unit)))
}

/// A body's start bits `g`, for its first code unit `f`: unset, none and
/// `Continue`; set, `Done` with bits `f` allows; or `Fail`.
spec fn gf_ok(f: Cu, g: Sb) -> bool {
    &&& f.flags == REQ_UNSET ==> g.rc == Ssb::Fail || (g.rc == Ssb::Continue && g.bits == ISet::<u32>::empty())
    &&& f.is_set() ==> f.unit < 256 && (g.rc == Ssb::Fail || (g.rc == Ssb::Done && sub(g.bits, ISet::empty(), cp(f))
        && g.bits.contains(f.unit)))
}

/// A character item's compile facts ([`Study::char_facts`]) and start
/// bits agree ([`item_rel`]).
proof fn lemma_char_rel(nodes: Seq<Node>, k: int, id: NodeId, l: Leaf<'_>, fcc: Seq<u8>, f0: Cu, f1: Cu)
    requires
        id.spec_index() < nodes.len(),
        plain_leaf(&nodes[id.spec_index() as int].kind),
        leaf_ok(Some(l), nodes[id.spec_index() as int]),
        cls_leaf(Some(l), nodes[id.spec_index() as int]),
        l is Char,
        fcc.len() == 256,
        forall|c: int| 0 <= c < 256 ==> #[trigger] fcc[c] == c_flip(c) as u8,
        f0.flags == REQ_UNSET ==> f1 == (Cu {
            unit: l->Char_c & 0xff,
            flags: if l->Char_caseless {
                REQ_CASELESS
            } else {
                0
            },
        }),
        f0.flags == REQ_NONE ==> f1.flags == REQ_NONE,
        f0.is_set() ==> f1 == f0,
    ensures
        item_all(nodes, k, id, f0, f1),
{
    broadcast use vstd::iset::lemma_iset_new;

    let n = nodes[id.spec_index() as int];
    lemma_char_leaf(n, l, fcc);
    let c = l->Char_c;
    assert(c & 0xff < 256) by (bit_vector);
    assert(c < 256 ==> c & 0xff == c) by (bit_vector);
    if c < 256 {
        assert(0 <= c_flip(c as int) < 256);
        assert(fcc[c as int] == c_flip(c as int) as u8);
    }
    cg_pcre2_syntax::subset::lemma_ir_not(&n);
    assert(!leaf_fail(n));
    assert forall|o: Sb| #[trigger] item_rel(f0, f1, o, sb_item(nodes, k, id, o)) by {
        if f0.flags == REQ_UNSET {
            let r = sb_item(nodes, k, id, o);
            assert(r.0.bits == o.bits.union(leaf_set(n)));
            assert(f1.flags & REQ_CASELESS != 0 <==> l->Char_caseless) by {
                assert(REQ_CASELESS & REQ_CASELESS != 0) by (bit_vector);
                assert(0u32 & REQ_CASELESS == 0) by (bit_vector);
            }
            assert forall|x: u32| #[trigger] r.0.bits.contains(x) implies o.bits.contains(x) || cp(f1).contains(x) by {
                if leaf_set(n).contains(x) && x != c & 0xff {
                    assert(x == fcc[c as int] as u32);
                }
            }
            assert(leaf_set(n).contains(c & 0xff));
        }
    }
}

/// A group item's compile facts ([`Study::group_item_facts`]) and start
/// bits ([`sb_group`] of its body's) agree ([`item_rel`]).
proof fn lemma_group_rel(st: &Study, k: int, id: NodeId, p: int, f0: Cu, f1: Cu)
    requires
        st.bits_plain(),
        st.facts_ok(p),
        st.facts_below(p),
        p <= st.ir.nodes@.len(),
        flat_item(st.ir.nodes@, id, p),
        id.spec_index() <= k,
        st.ir.nodes@[id.spec_index() as int].kind is Alternation ==> id.spec_index() < k,
        st.ir.nodes@[id.spec_index() as int].kind is Group || st.ir.nodes@[id.spec_index() as int].kind is Capture
            || st.ir.nodes@[id.spec_index() as int].kind is Alternation,
        ({
            let sub = st.facts@[id.spec_index() as int]->0.first;
            &&& f0.flags != REQ_UNSET ==> f1 == f0
            &&& f0.flags == REQ_UNSET ==> if sub.flags == REQ_UNSET {
                f1.flags == REQ_UNSET
            } else if sub.is_set() {
                f1 == sub
            } else {
                f1.flags == REQ_NONE
            }
        }),
    ensures
        item_all(st.ir.nodes@, k, id, f0, f1),
{
    let nodes = st.ir.nodes@;
    let i = id.spec_index() as int;
    assert(children_below(&nodes[i].kind, i));
    NodeId::lemma_index_max(id);
    NodeId::lemma_index(id, i as usize);
    let x = sbody(nodes, i)->0->Plain_0;
    assert(nodes[i].kind is Alternation ==> x == id);
    assert(st.facts@[i] is Some);
    let sub = st.facts@[i]->0.first;
    let g = sb_body(nodes, x);
    assert(gf_ok(sub, g));
    assert forall|o: Sb| #[trigger] item_rel(f0, f1, o, sb_item(nodes, k, id, o)) by {
        assert(sb_item(nodes, k, id, o) == sb_group(o, g));
        if f0.flags == REQ_UNSET && sub.flags == REQ_UNSET && g.rc != Ssb::Fail {
            assert(o.bits.union(g.bits) =~= o.bits);
        }
    }
}

/// An optional group's compile facts and start bits agree: its first code
/// unit `z` after the zero repeat's restore is the one before it, `f0`,
/// unless the group, taking it from `f0` to `f1`, gave one, which leaves
/// none; and its start bits are the group's, going on past it.
proof fn lemma_opt_rel(nodes: Seq<Node>, k: int, id: NodeId, f0: Cu, f1: Cu, z: Cu)
    requires
        0 <= id.spec_index() < nodes.len(),
        opt_node(nodes, id.spec_index() as int),
        item_all(nodes, k, nodes[id.spec_index() as int].kind->Repeat_0.child, f0, f1),
        f0.is_set() ==> z == f0,
        !f0.is_set() ==> z.flags == if f1.flags == REQ_UNSET {
            REQ_UNSET
        } else {
            REQ_NONE
        },
    ensures
        item_all(nodes, k, id, f0, z),
{
    let t = nodes[id.spec_index() as int].kind->Repeat_0.child;
    assert(item_rel(f0, f1, sb_init(), sb_item(nodes, k, t, sb_init())));
    assert forall|o: Sb| #[trigger] item_rel(f0, z, o, sb_item(nodes, k, id, o)) by {
        assert(item_rel(f0, f1, o, sb_item(nodes, k, t, o)));
    }
}

/// `branch_facts`' loop after `kk` items, its first code unit `f`: unset,
/// the branch's start bits so far added nothing (or gave up); set, they
/// stop at bits `f` allows (or give up).
spec fn br_inv(nodes: Seq<Node>, k: int, items: Seq<NodeId>, kk: int, f: Cu) -> bool {
    &&& f.flags == REQ_UNSET ==> forall|o: Sb|
        #![trigger sb_items(nodes, k, items, 0, o)]
        sb_items(nodes, k, items, 0, o).1 == 2 || agree(sb_items(nodes, k, items, 0, o), sb_items(nodes, k, items, kk, o))
    &&& f.is_set() ==> forall|o: Sb| #![trigger sb_items(nodes, k, items, 0, o)] br_rel(f, o, sb_items(nodes, k, items, 0, o))
}

/// [`br_inv`] past one more item.
proof fn lemma_br_step(nodes: Seq<Node>, k: int, items: Seq<NodeId>, kk: int, f0: Cu, f1: Cu)
    requires
        0 <= kk < items.len(),
        br_inv(nodes, k, items, kk, f0),
        item_all(nodes, k, items[kk], f0, f1),
    ensures
        br_inv(nodes, k, items, kk + 1, f1),
{
    let o0 = sb_init();
    assert(item_rel(f0, f1, o0, sb_item(nodes, k, items[kk], o0)));
    if f1.flags == REQ_UNSET {
        assert(f0.flags == REQ_UNSET);
        assert forall|o: Sb|
            #![trigger sb_items(nodes, k, items, 0, o)]
            sb_items(nodes, k, items, 0, o).1 == 2 || agree(sb_items(nodes, k, items, 0, o), sb_items(nodes, k, items, kk + 1, o)) by {
            assert(item_rel(f0, f1, o, sb_item(nodes, k, items[kk], o)));
            let r = sb_item(nodes, k, items[kk], o);
            let a = sb_items(nodes, k, items, 0, o);
            assert(a.1 == 2 || agree(a, sb_items(nodes, k, items, kk, o)));
            if r.1 is Next {
                assert(sb_items(nodes, k, items, kk, o) == sb_items(nodes, k, items, kk + 1, r.0));
                lemma_items_free(nodes, k, items, kk + 1, r.0, o);
            } else {
                assert(sb_items(nodes, k, items, kk, o).1 == 2);
            }
        }
    }
    if f1.is_set() && !f0.is_set() {
        assert(f0.flags == REQ_UNSET);
        assert forall|o: Sb| #![trigger sb_items(nodes, k, items, 0, o)] br_rel(f1, o, sb_items(nodes, k, items, 0, o)) by {
            assert(item_rel(f0, f1, o, sb_item(nodes, k, items[kk], o)));
            let r = sb_item(nodes, k, items[kk], o);
            let a = sb_items(nodes, k, items, 0, o);
            assert(a.1 == 2 || agree(a, sb_items(nodes, k, items, kk, o)));
            if r.1 is Stop {
                assert(sb_items(nodes, k, items, kk, o) == (r.0, 1u8));
            } else {
                assert(sb_items(nodes, k, items, kk, o).1 == 2);
            }
        }
    }
}

/// [`br_inv`] at the branch's end is [`br_rel`] for every `o`.
proof fn lemma_br_end(nodes: Seq<Node>, k: int, items: Seq<NodeId>, f: Cu)
    requires
        br_inv(nodes, k, items, items.len() as int, f),
    ensures
        forall|o: Sb| #![trigger sb_items(nodes, k, items, 0, o)] br_rel(f, o, sb_items(nodes, k, items, 0, o)),
{
    assert forall|o: Sb| #![trigger sb_items(nodes, k, items, 0, o)] br_rel(f, o, sb_items(nodes, k, items, 0, o)) by {
        assert(sb_items(nodes, k, items, items.len() as int, o) == (o, 0u8));
    }
}

/// [`Study::facts_ok`] of a facts table.
spec fn facts_okv(nodes: Seq<Node>, facts: Seq<Option<GroupFacts>>, p: int) -> bool {
    &&& facts.len() == nodes.len()
    &&& forall|j: int|
        0 <= j < p && j < nodes.len() ==> (#[trigger] sbody(nodes, j) matches Some(Body::Plain(x)) ==> (facts[j] matches Some(f)
            && gf_ok(f.first, sb_body(nodes, x))))
}

/// [`facts_okv`] one node further, node `index` given its facts `f`.
proof fn lemma_facts_next(nodes: Seq<Node>, facts: Seq<Option<GroupFacts>>, index: int, f: GroupFacts)
    requires
        0 <= index < nodes.len(),
        facts_okv(nodes, facts, index),
        sbody(nodes, index) matches Some(Body::Plain(x)) ==> gf_ok(f.first, sb_body(nodes, x)),
    ensures
        facts_okv(nodes, facts.update(index, Some(f)), index + 1),
{
    let m = facts.update(index, Some(f));
    assert forall|j: int|
        0 <= j < index + 1 && j < nodes.len() implies (#[trigger] sbody(nodes, j) matches Some(Body::Plain(y)) ==> (m[j] matches Some(
        g,
    ) && gf_ok(g.first, sb_body(nodes, y)))) by {
        if j < index {
            assert(m[j] == facts[j]);
        }
    }
}

/// Two scans agree but for their calls.
spec fn agree(a: (Sb, u8), b: (Sb, u8)) -> bool {
    a.1 == b.1 && a.0.bits == b.0.bits
}

/// An item's start bits keep the result so far, and depend on the calls
/// so far only for the calls.
proof fn lemma_item_free(nodes: Seq<Node>, k: int, id: NodeId, o1: Sb, o2: Sb)
    requires
        o1.bits == o2.bits,
    ensures
        sb_item(nodes, k, id, o1).0.rc == o1.rc,
        sb_item(nodes, k, id, o1).0.bits == sb_item(nodes, k, id, o2).0.bits,
        sb_item(nodes, k, id, o1).1 == sb_item(nodes, k, id, o2).1,
{
}

/// A branch's start bits from item `i` on keep the result so far, and
/// depend on the calls so far only for the calls.
proof fn lemma_items_free(nodes: Seq<Node>, k: int, items: Seq<NodeId>, i: int, o1: Sb, o2: Sb)
    requires
        o1.bits == o2.bits,
    ensures
        sb_items(nodes, k, items, i, o1).0.rc == o1.rc,
        agree(sb_items(nodes, k, items, i, o1), sb_items(nodes, k, items, i, o2)),
    decreases items.len() - i,
{
    if 0 <= i < items.len() {
        lemma_item_free(nodes, k, items[i], o1, o2);
        lemma_item_free(nodes, k, items[i], o2, o1);
        let a = sb_item(nodes, k, items[i], o1).0;
        let b = sb_item(nodes, k, items[i], o2).0;
        if sb_item(nodes, k, items[i], o1).1 is Next {
            lemma_items_free(nodes, k, items, i + 1, a, b);
        }
    }
}

/// `sb_brs` over branches whose first code units are all unset, from a
/// result so far of `Done` or `Continue`: none added and `Continue`, or
/// `Fail`.
proof fn lemma_brs_unset(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, fs: Seq<Cu>, bi: int, o: Sb)
    requires
        0 <= bi < bs.len(),
        fs.len() == bs.len(),
        o.rc == Ssb::Done || o.rc == Ssb::Continue,
        forall|j: int| 0 <= j < bs.len() ==> (#[trigger] fs[j]).flags == REQ_UNSET,
        forall|j: int, p: Sb| 0 <= j < bs.len() ==> #[trigger] br_rel(fs[j], p, sb_items(nodes, k, bs[j], 0, p)),
    ensures
        sb_brs(nodes, k, bs, bi, o).rc == Ssb::Fail || (sb_brs(nodes, k, bs, bi, o).rc == Ssb::Continue && sb_brs(
            nodes,
            k,
            bs,
            bi,
            o,
        ).bits == o.bits),
    decreases bs.len() - bi,
{
    assert(br_rel(fs[bi], o, sb_items(nodes, k, bs[bi], 0, o)));
    let o2 = sb_items(nodes, k, bs[bi], 0, o).0;
    let st = sb_items(nodes, k, bs[bi], 0, o).1;
    if st == 0 {
        let o3 = Sb { rc: Ssb::Continue, bits: o2.bits, calls: o2.calls };
        assert(sb_brs(nodes, k, bs, bi, o) == sb_brs(nodes, k, bs, bi + 1, o3));
        if bi + 1 < bs.len() {
            lemma_brs_unset(nodes, k, bs, fs, bi + 1, o3);
        } else {
            assert(sb_brs(nodes, k, bs, bi + 1, o3) == o3);
        }
    } else {
        assert(st == 2);
    }
}

/// `sb_brs` over branches whose first code units are all `f`, set, from
/// a result so far of `Done` or `Continue`: bits `f` allows added, the
/// result kept, or `Fail`.
proof fn lemma_brs_set(nodes: Seq<Node>, k: int, bs: Seq<Seq<NodeId>>, f: Cu, bi: int, o: Sb)
    requires
        0 <= bi <= bs.len(),
        f.is_set(),
        o.rc == Ssb::Done || o.rc == Ssb::Continue,
        forall|j: int, p: Sb| 0 <= j < bs.len() ==> #[trigger] br_rel(f, p, sb_items(nodes, k, bs[j], 0, p)),
    ensures
        sb_brs(nodes, k, bs, bi, o).rc == Ssb::Fail || ({
            &&& sb_brs(nodes, k, bs, bi, o).rc == o.rc
            &&& sub(sb_brs(nodes, k, bs, bi, o).bits, o.bits, cp(f))
            &&& (bi < bs.len() || o.bits.contains(f.unit)) ==> sb_brs(nodes, k, bs, bi, o).bits.contains(f.unit)
        }),
    decreases bs.len() - bi,
{
    if bi < bs.len() {
        assert(br_rel(f, o, sb_items(nodes, k, bs[bi], 0, o)));
        let o2 = sb_items(nodes, k, bs[bi], 0, o).0;
        let st = sb_items(nodes, k, bs[bi], 0, o).1;
        if st == 1 {
            lemma_items_free(nodes, k, bs[bi], 0, o, o);
            assert(sb_brs(nodes, k, bs, bi, o) == sb_brs(nodes, k, bs, bi + 1, o2));
            lemma_brs_set(nodes, k, bs, f, bi + 1, o2);
            let r = sb_brs(nodes, k, bs, bi + 1, o2);
            if r.rc != Ssb::Fail {
                assert forall|x: u32| #[trigger] r.bits.contains(x) implies o.bits.contains(x) || cp(f).contains(x) by {
                    if r.bits.contains(x) && !cp(f).contains(x) {
                        assert(o2.bits.contains(x));
                    }
                }
            }
        }
    }
}

/// A first code unit set means a start bitmap of it alone or of it and
/// its flip, which [`sp_pair`] makes a first code unit: so no start
/// bitmap.
proof fn lemma_cp_pair(f: Cu, s: ISet<u32>, fcc: Seq<u8>)
    requires
        f.is_set(),
        f.unit < 256,
        sub(s, ISet::empty(), cp(f)),
        s.contains(f.unit),
        fcc.len() == 256,
        forall|c: int| 0 <= c < 256 ==> #[trigger] fcc[c] == c_flip(c) as u8,
    ensures
        sp_pair(s, fcc, 0, None, None) is Some,
{
    broadcast use vstd::iset::lemma_iset_new;

    let u = f.unit;
    let v = if f.flags & REQ_CASELESS != 0 { c_flip(u as int) as u32 } else { u };
    assert(0 <= c_flip(u as int) < 256);
    assert forall|x: u32| #[trigger] s.contains(x) implies x == u || x == v by {
        assert(cp(f).contains(x));
    }
    if v == u || !s.contains(v) {
        lemma_pair_gap(s, fcc, 0, u as int, None, None);
        lemma_pair_gap(s, fcc, u as int + 1, 256, Some(u), None);
    } else {
        // `u` is a letter, `v` its other case, four bytes away.
        let lo = if u < v { u } else { v };
        let hi = if u < v { v } else { u };
        assert(c_flip(hi as int) == lo as int);
        assert(lo / 8 != hi / 8);
        lemma_pair_gap(s, fcc, 0, lo as int, None, None);
        lemma_pair_gap(s, fcc, lo as int + 1, hi as int, Some(lo), None);
        lemma_pair_gap(s, fcc, hi as int + 1, 256, Some(lo), Some(hi));
    }
}

/// [`sp_pair`] passes characters `s` lacks.
proof fn lemma_pair_gap(s: ISet<u32>, fcc: Seq<u8>, c: int, d: int, a: Option<u32>, b: Option<u32>)
    requires
        0 <= c <= d <= 256,
        forall|x: u32| c <= x < d ==> !#[trigger] s.contains(x),
    ensures
        sp_pair(s, fcc, c, a, b) == sp_pair(s, fcc, d, a, b),
    decreases d - c,
{
    if c < d {
        assert(!s.contains(c as u32));
        lemma_pair_gap(s, fcc, c + 1, d, a, b);
    }
}

/// `asserted_top`'s memo entry for `id`, in an assertion or not
/// (`asserted_item`'s `at` closure); none past the memo.
fn memo_cu(memo: &[[Cu; 2]], id: NodeId, inassert: bool) -> (r: Cu)
    ensures
        id.spec_index() < memo@.len() && !inassert ==> r == memo@[id.spec_index() as int][0],
        id.spec_index() >= memo@.len() ==> !r.is_set(),
{
    // (A `map_or`.)
    match memo.get(id.index()) {
        Some(m) => if inassert {
            m[1]
        } else {
            m[0]
        },
        None => Cu { unit: 0, flags: REQ_NONE },
    }
}

/// No entry of `asserted_top`'s memo outside an assertion has a code unit.
spec fn memo_none(memo: Seq<[Cu; 2]>) -> bool {
    forall|j: int| 0 <= j < memo.len() ==> !(#[trigger] memo[j])[0].is_set()
}

/// The items of `Body::Plain(x)` are listed items below `lim`, at or
/// below `x`, an alternation below it: what [`sb_item`]'s bound `x` needs.
spec fn items_ok(nodes: Seq<Node>, x: NodeId, lim: int) -> bool {
    forall|i: int, j: int|
        0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() ==> {
            &&& flat_item(nodes, #[trigger] sbranches(nodes, x)[i][j], lim)
            &&& sbranches(nodes, x)[i][j].spec_index() <= x.spec_index()
            &&& (nodes[sbranches(nodes, x)[i][j].spec_index() as int].kind is Alternation ==> sbranches(nodes, x)[i][j].spec_index()
                < x.spec_index())
        }
}

/// The items of a body are [`items_ok`] for a bound above them all.
proof fn lemma_items_ok(nodes: Seq<Node>, x: NodeId, lim: int)
    requires
        x.spec_index() < nodes.len(),
        lim <= nodes.len(),
        forall|i: int| 0 <= i < nodes.len() ==> #[trigger] children_below(&nodes[i].kind, i),
        x.spec_index() < lim || forall|i: int, j: int|
            0 <= i < sbranches(nodes, x).len() && 0 <= j < sbranches(nodes, x)[i].len() ==> flat_item(
                nodes,
                #[trigger] sbranches(nodes, x)[i][j],
                lim,
            ),
    ensures
        items_ok(nodes, x, lim),
{
    lemma_sbranches_items(nodes, x);
    let k = x.spec_index() as int;
    if !(nodes[k].kind is Alternation) && !(nodes[k].kind is Concat) {
        assert(sbranches(nodes, x) == seq![flat(nodes, x)]);
        if !(nodes[k].kind is Empty) {
            assert(flat(nodes, x) == seq![x]);
        }
    }
}

/// A bitmap of zero bytes holds nothing.
proof fn lemma_zero_bits(m: [u8; 32])
    requires
        forall|i: int| 0 <= i < 32 ==> #[trigger] m[i] == 0,
    ensures
        holds(m, ISet::empty()),
{
    assert forall|x: u32| !#[trigger] bit_set(m, x) by {
        if x < 256 {
            assert(x >> 3 < 32 && x & 7 < 8) by (bit_vector)
                requires
                    x < 256,
            ;
            assert(m[(x >> 3) as int] == 0);
            assert(0u8 & (1u8 << (x & 7)) == 0) by (bit_vector);
        }
    }
}

/// A character leaf's start bits ([`Study::set_table_bit`] outside UTF
/// and UCP, the default flips) are its node's [`leaf_set`].
proof fn lemma_char_leaf(n: Node, l: Leaf<'_>, fcc: Seq<u8>)
    requires
        plain_leaf(&n.kind),
        leaf_ok(Some(l), n),
        cls_leaf(Some(l), n),
        l is Char,
        fcc.len() == 256,
        forall|c: int| 0 <= c < 256 ==> #[trigger] fcc[c] == c_flip(c) as u8,
    ensures
        forall|x: u32|
            #![trigger leaf_set(n).contains(x)]
            (x == l->Char_c & 0xff || (l->Char_caseless && l->Char_c < 256 && x == fcc[l->Char_c as int] as u32)) <==> leaf_set(
                n,
            ).contains(x),
{
    broadcast use vstd::iset::lemma_iset_new;

    let c = l->Char_c;
    if c < 256 {
        assert(fcc[c as int] == c_flip(c as int) as u8);
        assert(0 <= c_flip(c as int) < 256);
    }
    if let NodeKind::Class(set) = n.kind {
        assert(c < 0x80);
        assert(c & 0xff == c) by (bit_vector)
            requires
                c < 0x80,
        ;
        assert forall|x: u32| #[trigger] leaf_set(n).contains(x) <==> (x == c || x == cg_pcre2_syntax::subset::ascii_flip(c)) by {
            assert(set_chars(&*set).contains(x) == pair_of(c).contains(x));
        }
    }
}

/// A class leaf's start bits ([`Study::class_bits`] outside UTF in the
/// 8-bit library) are its node's [`leaf_set`].
/// `\d`'s node adds the digits to the start bits.
proof fn lemma_dig_leaf(n: Node)
    requires
        cg_pcre2_syntax::subset::ir_dig(&n),
    ensures
        forall|x: u32| #[trigger] leaf_set(n).contains(x) <==> 0x30 <= x <= 0x39,
{
    broadcast use vstd::iset::lemma_iset_new;

    cg_pcre2_syntax::subset::lemma_ir_dig(&n);
    let set = n.kind->Class_0;
    cg_pcre2_syntax::subset::lemma_dig_ranges(&*set);
    assert forall|x: u32| #[trigger] leaf_set(n).contains(x) <==> 0x30 <= x <= 0x39 by {
        assert(set_chars(&*set).contains(x) == cg_pcre2_syntax::subset::dig_chars().contains(x));
    }
}

proof fn lemma_class_leaf(n: Node, l: Leaf<'_>)
    requires
        cls_leaf(Some(l), n),
        n.kind is Class,
        l is Class,
        l->Class_1 is None,
    ensures
        forall|x: u32|
            #![trigger leaf_set(n).contains(x)]
            (x < 256 && covers(l->Class_0.ranges@, x as int) != l->Class_0.negated) <==> leaf_set(n).contains(x),
{
    broadcast use vstd::iset::lemma_iset_new;

    let s = l->Class_0;
    let set = n.kind->Class_0;
    assert forall|x: u32| #[trigger] leaf_set(n).contains(x) <==> (x < 256 && set_chars(s).contains(x)) by {
        assert(set_chars(s).contains(x) == set_chars(&*set).contains(x));
    }
}

impl Bodies {
    /// Every built list of a plain body holds that body's branches
    /// ([`sbranches`]).
    spec fn vals(&self, nodes: Seq<Node>) -> bool {
        forall|i: int|
            0 <= i < self.plain@.len() && self.plain@[i].start != u32::MAX ==> #[trigger] bview_of(*self, self.plain@[i])
                == sbranches(nodes, NodeId::spec_new(i as usize))
    }

    /// Every plain body of `ir`'s nodes is built, and the pattern's.
    spec fn listed(&self, ir: &Ir) -> bool {
        &&& self.plain@.len() == ir.nodes@.len()
        &&& forall|k: int|
            0 <= k < ir.nodes@.len() ==> (#[trigger] sbody(ir.nodes@, k) matches Some(Body::Plain(c)) ==> {
                &&& c.spec_index() < ir.nodes@.len()
                &&& self.plain@[c.spec_index() as int].start != u32::MAX
            })
        &&& self.plain@[ir.root.spec_index() as int].start != u32::MAX
    }

    /// Growing keeps a sound list's branches.
    proof fn lemma_bview_grows(&self, old: &Self, l: List)
        requires
            self.grows(old),
            old.list_ok(l),
        ensures
            bview_of(*self, l) == bview_of(*old, l),
    {
        assert forall|k: int| 0 <= k < l.spec_len() implies #[trigger] bview_of(*self, l)[k] == bview_of(*old, l)[k] by {
            assert(branch_in(old.items@, old.branches@, l.start + k, l.bound@));
            assert(self.branches@[l.start + k] == old.branches@[l.start + k]);
            let (a, z) = old.branches@[l.start + k];
            assert(self.items@.subrange(a as int, z as int) =~= old.items@.subrange(a as int, z as int));
        }
        assert(bview_of(*self, l) =~= bview_of(*old, l));
    }

    /// Growing, with the slots as they were, keeps every built list's
    /// branches.
    proof fn lemma_vals_grows(&self, old: &Self, nodes: Seq<Node>)
        requires
            self.grows(old),
            old.wf(),
            old.vals(nodes),
            self.plain@ == old.plain@,
        ensures
            self.vals(nodes),
    {
        assert forall|i: int|
            0 <= i < self.plain@.len() && self.plain@[i].start != u32::MAX implies #[trigger] bview_of(*self, self.plain@[i])
            == sbranches(nodes, NodeId::spec_new(i as usize)) by {
            assert(old.slot_ok(old.plain@[i], i as nat));
            self.lemma_bview_grows(old, self.plain@[i]);
        }
    }
}

/// An unbuilt body's list.
fn unset_list() -> (r: List)
    ensures
        r.start == u32::MAX,
{
    List { start: u32::MAX, end: u32::MAX, bound: Ghost(0) }
}

/// `n` as a `u32`, or `PCRE2_ERROR_HEAPFAILED` (the pool never holds more
/// items than an IR has nodes).
fn index32(n: usize) -> (r: Result<u32, CompileError>)
    ensures
        r matches Ok(i) ==> i == n,
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
{
    match u32::try_from(n) {
        Ok(i) => Ok(i),
        Err(_) => Err(heap_failed()),
    }
}

/// [`Bodies::push_items`]'s step for the `Concat` node `cur`, popped off
/// `stack`: its items pushed, last first (a `stack.extend(items.iter().rev())`),
/// so that they flatten to `cur`'s items and weigh less than `cur` did. A
/// function of its own so that its proof runs apart from the walk's.
#[verifier::spinoff_prover]
// `ir` and `cur` are read only by the proof.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn push_concat(ir: &Ir, cur: NodeId, items: &Vec<NodeId>, stack: &mut Vec<NodeId>, Ghost(id): Ghost<NodeId>) -> (r: Result<
    (),
    CompileError,
>)
    requires
        ir.wf(),
        cur.spec_index() < ir.nodes@.len(),
        ir.nodes@[cur.spec_index() as int].kind == NodeKind::Concat(*items),
        cur.spec_index() <= id.spec_index(),
        forall|m: int| 0 <= m < old(stack)@.len() ==> (#[trigger] old(stack)@[m]).spec_index() <= id.spec_index(),
    ensures
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
        r is Ok ==> forall|m: int| 0 <= m < final(stack)@.len() ==> (#[trigger] final(stack)@[m]).spec_index() <= id.spec_index(),
        r is Ok ==> fl_stack(ir.nodes@, final(stack)@) == flat(ir.nodes@, cur) + fl_stack(ir.nodes@, old(stack)@),
        r is Ok ==> weights(ir, final(stack)@) < weights(ir, old(stack)@.push(cur)),
        // PW11: the walk left is `cur`'s, less its own round.
        r is Ok ==> wk_stack(ir.nodes@, final(stack)@) + 1 == walk(ir.nodes@, cur) + wk_stack(ir.nodes@, old(stack)@),
{
    let ghost rest = stack@;
    if crate::budget::try_reserve(stack, items.len()).is_err() {
        return Err(heap_failed());
    }
    let ghost k = cur.spec_index() as int;
    let ghost p = pw(base(ir), (k - 1) as nat);
    proof {
        lemma_pw_mono(base(ir), 0, cur.spec_index());
        assert(rest.push(cur).drop_last() =~= rest);
        assert(weights(ir, rest.push(cur)) == weights(ir, rest) + weight(ir, cur));
    }
    let ids: &[NodeId] = items.as_slice();
    let mut j = ids.len();
    proof {
        assert(items@.subrange(j as int, items@.len() as int) =~= Seq::<NodeId>::empty());
        assert(flats(ir.nodes@, Seq::<NodeId>::empty(), k) =~= Seq::<NodeId>::empty());
        assert(fl_stack(ir.nodes@, stack@) =~= flats(ir.nodes@, items@.subrange(j as int, items@.len() as int), k) + fl_stack(ir.nodes@, rest));
        assert(walks(ir.nodes@, Seq::<NodeId>::empty(), k) == 0);
    }
    while j > 0
        invariant
            ids@ == items@,
            ir.wf(),
            0 <= k < ir.nodes@.len(),
            ir.nodes@[k].kind == NodeKind::Concat(*items),
            j <= items@.len(),
            k <= id.spec_index(),
            forall|m: int| 0 <= m < stack@.len() ==> (#[trigger] stack@[m]).spec_index() <= id.spec_index(),
            weights(ir, stack@) <= weights(ir, rest) + (items@.len() - j) * p,
            fl_stack(ir.nodes@, stack@) == flats(ir.nodes@, items@.subrange(j as int, items@.len() as int), k)
                + fl_stack(ir.nodes@, rest),
            wk_stack(ir.nodes@, stack@) == walks(ir.nodes@, items@.subrange(j as int, items@.len() as int), k)
                + wk_stack(ir.nodes@, rest),
            k == cur.spec_index(),
            stack@.len() + j == rest.len() + items@.len(),
            crate::budget::spec_capacity(stack) >= rest.len() + items@.len(),
        decreases j,
    {
        j -= 1;
        let child = ids[j];
        let ghost before = stack@;
        proof {
            assert(children_below(&ir.nodes@[k].kind, k));
            if let NodeKind::Concat(v) = ir.nodes@[k].kind {
                assert(v@ == items@);
                assert(v@[j as int].spec_index() < k);
            }
            assert(items@[j as int] == child);
            assert(items@[j as int].spec_index() < k);
            lemma_weight_below(ir, child, k);
        }
        crate::budget::push_within(stack, child);
        proof {
            assert(stack@.drop_last() =~= before);
            assert((items@.len() - j) * p == (items@.len() - (j + 1)) * p + p) by (nonlinear_arith);
            let s = items@.subrange(j as int, items@.len() as int);
            assert forall|m: int| 0 <= m < s.len() implies (#[trigger] s[m]).spec_index() < k by {
                assert(s[m] == items@[j + m]);
            }
            lemma_flats_cons(ir.nodes@, s, k);
            lemma_walks_cons(ir.nodes@, s, k);
            assert(s.subrange(1, s.len() as int) =~= items@.subrange(j + 1, items@.len() as int));
            assert(s[0] == child);
            assert(fl_stack(ir.nodes@, stack@) == flat(ir.nodes@, child) + fl_stack(ir.nodes@, before));
            assert(fl_stack(ir.nodes@, stack@) =~= flats(ir.nodes@, s, k) + fl_stack(ir.nodes@, rest));
            assert(wk_stack(ir.nodes@, stack@) == walk(ir.nodes@, child) + wk_stack(ir.nodes@, before));
        }
    }
    proof {
        assert(items@.subrange(0, items@.len() as int) =~= items@);
        assert(flat(ir.nodes@, cur) == flats(ir.nodes@, items@, k));
        assert(walk(ir.nodes@, cur) == 1 + walks(ir.nodes@, items@, k));
    }
    proof {
        assert(items_of(&ir.nodes@[k].kind) == items@.len());
        if items@.len() > 0 {
            assert(children_below(&ir.nodes@[k].kind, k));
            assert(items@[0].spec_index() < k);
            assert((items@.len() - j) * p <= items@.len() * p) by (nonlinear_arith)
                requires
                    0 <= j <= items@.len(),
                    p >= 0,
            ;
            lemma_children_lighter(ir, k, (items@.len() * p) as nat);
        }
        assert(weights(ir, stack@) < weights(ir, rest.push(cur)));
    }
    Ok(())
}

impl Bodies {
    /// The branches of every body of `ir` (every group-like node's, and the
    /// whole pattern's).
    fn build(ir: &Ir, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<Bodies, CompileError>)
        requires
            ir.wf(),
        ensures
            // PW11: in an arena in which no node has two parents, within
            // `build_work`, failed or not.
            old(m).n <= final(m).n,
            tree(ir.nodes@) ==> final(m).n <= old(m).n + build_work(ir.nodes@.len() as int),
            r matches Ok(b) ==> b.wf(),
            plain_ir(ir) ==> (r matches Ok(b) ==> b.vals(ir.nodes@) && b.listed(ir)),
            plain_ir(ir) ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            // PW5 in the arena's length (#1168).
            tree(ir.nodes@) ==> (r matches Ok(b) ==> pool_in(b, ir.nodes@.len() as int)),
    {
        let n = ir.nodes.len();
        // Each body's items and branches at most (PW5, #1168).
        let ghost ai: int = 2 * n + 2;
        let ghost ab: int = n + 2;
        let ghost m0 = m.n;
        proof {
            // The two tables' entries, before they are reserved.
            m.n = m.n + 2 * n as nat;
            lemma_build_step(n as int, 0);
        }
        let mut b = Bodies {
            items: Vec::new(),
            branches: Vec::new(),
            plain: try_filled(n, unset_list())?,
            cond: try_filled(n, unset_list())?,
        };
        proof {
            assert forall|i: int| 0 <= i < b.plain@.len() implies #[trigger] b.slot_ok(
                b.plain@[i],
                i as nat,
            ) by {}
            assert forall|i: int| 0 <= i < b.cond@.len() implies #[trigger] b.slot_ok(
                b.cond@[i],
                i as nat,
            ) by {}
            assert(b.vals(ir.nodes@));
        }
        // Every node is an item of at most one branch of its parent's body,
        // and of a few more where bodies nest without a group.
        if b.items.try_reserve(n).is_err() {
            return Err(heap_failed());
        }
        if b.branches.try_reserve(n).is_err() {
            return Err(heap_failed());
        }
        let mut stack = Vec::new();
        // A capacity hint: the walk holds about one entry per node.
        let _ = stack.try_reserve(n);
        let ghost plain = plain_ir(ir);
        // (A `for index in 0..n` loop.)
        let mut index: usize = 0;
        while index < n
            invariant
                ir.wf(),
                n == ir.nodes@.len(),
                b.wf(),
                b.plain@.len() == n,
                b.cond@.len() == n,
                index <= n,
                plain == plain_ir(ir),
                plain ==> b.vals(ir.nodes@),
                plain ==> forall|k: int|
                    0 <= k < index ==> (#[trigger] sbody(ir.nodes@, k) matches Some(Body::Plain(c)) ==> {
                        &&& c.spec_index() < n
                        &&& b.plain@[c.spec_index() as int].start != u32::MAX
                    }),
                ai == 2 * n + 2,
                ab == n + 2,
                tree(ir.nodes@) ==> b.items@.len() <= index * ai && b.branches@.len() <= index * ab,
                m0 == old(m).n,
                m0 + 2 * n <= m.n,
                tree(ir.nodes@) ==> m.n <= m0 + 2 * n + per(index as int, body_work(n as int) + 1),
            decreases n - index,
        {
            let ghost b0 = b;
            proof {
                assert((index + 1) * ai == index * ai + ai) by (nonlinear_arith);
                assert((index + 1) * ab == index * ab + ab) by (nonlinear_arith);
            }
            let id = NodeId::new(index);
            proof {
                assert(plain ==> plain_node(ir.nodes@, index as int));
                assert(children_below(&ir.nodes@[index as int].kind, index as int));
                // One per node, and at most one body.
                m.n = m.n + 1;
                lemma_build_step(n as int, index as int);
                lemma_build_step(n as int, index + 1);
            }
            let bd = body_of(ir, id);
            proof {
                // A body's node is at or below this one.
                if let Ok(Some(Body::Plain(c))) = bd {
                    if tree(ir.nodes@) {
                        assert(below_all(ir.nodes@));
                        lemma_dsz_tree(ir.nodes@, c.spec_index() as int);
                    }
                }
            }
            match bd? {
                Some(Body::Plain(c)) => b.add_plain(ir, c, &mut stack, Tracked(m))?,
                Some(Body::Cond(id)) => b.add_cond(ir, id, &mut stack, Tracked(m))?,
                None => {},
            }
            proof {
                if plain {
                    assert forall|k: int|
                        0 <= k < index + 1 implies (#[trigger] sbody(ir.nodes@, k) matches Some(Body::Plain(c)) ==> {
                        &&& c.spec_index() < n
                        &&& b.plain@[c.spec_index() as int].start != u32::MAX
                    }) by {
                        if k < index {
                            if let Some(Body::Plain(c)) = sbody(ir.nodes@, k) {
                                assert(b0.plain@[c.spec_index() as int].start != u32::MAX);
                            }
                        }
                    }
                }
            }
            index += 1;
        }
        let ghost b1 = b;
        proof {
            // The whole pattern's body.
            lemma_build_step(n as int, n as int);
            if tree(ir.nodes@) {
                assert(below_all(ir.nodes@));
                lemma_dsz_tree(ir.nodes@, ir.root.spec_index() as int);
            }
        }
        b.add_plain(ir, ir.root, &mut stack, Tracked(m))?;
        proof {
            assert((n + 1) * ai == n * ai + ai) by (nonlinear_arith);
            assert((n + 1) * ab == n * ab + ab) by (nonlinear_arith);
        }
        proof {
            if plain {
                assert forall|k: int|
                    0 <= k < n implies (#[trigger] sbody(ir.nodes@, k) matches Some(Body::Plain(c)) ==> {
                    &&& c.spec_index() < n
                    &&& b.plain@[c.spec_index() as int].start != u32::MAX
                }) by {
                    if let Some(Body::Plain(c)) = sbody(ir.nodes@, k) {
                        assert(b1.plain@[c.spec_index() as int].start != u32::MAX);
                    }
                }
            }
        }
        Ok(b)
    }

    /// The branches of `body`, if built.
    fn list(&self, body: Body) -> (r: Option<List>)
        requires
            self.wf(),
        ensures
            r matches Some(l) ==> self.list_ok(l) && l.bound@ == body_bound(body),
            body matches Body::Plain(x) ==> (x.spec_index() < self.plain@.len() ==> {
                &&& (r is Some <==> self.plain@[x.spec_index() as int].start != u32::MAX)
                &&& (r matches Some(l) ==> l == self.plain@[x.spec_index() as int])
            }),
    {
        let (map, id) = match body {
            Body::Plain(id) => (&self.plain, id),
            Body::Cond(id) => (&self.cond, id),
        };
        proof {
            let i = id.spec_index() as int;
            match body {
                Body::Plain(_) => if i < self.plain@.len() {
                    assert(self.slot_ok(self.plain@[i], i as nat));
                },
                Body::Cond(_) => if i < self.cond@.len() {
                    assert(self.slot_ok(self.cond@[i], i as nat));
                },
            }
        }
        map.get(id.index()).copied().filter(
            |l: &List| -> (keep: bool)
                ensures
                    keep == (l.start != u32::MAX),
                { l.start != u32::MAX },
        )
    }

    /// Branch `i` of `list`.
    fn branch(&self, list: List, i: usize) -> (r: Option<&[NodeId]>)
        requires
            self.list_ok(list),
        ensures
            r matches Some(s) ==> {
                &&& i < bview_of(*self, list).len()
                &&& s@ == bview_of(*self, list)[i as int]
                &&& forall|j: int| 0 <= j < s@.len() ==> (#[trigger] s@[j]).spec_index() <= list.bound@
                // PW11: a branch is a range of the pool.
                &&& s@.len() <= self.items@.len()
            },
            i < list.spec_len() ==> r is Some,
    {
        if i >= list.len() {
            return None;
        }
        let k = (list.start as usize).checked_add(i)?;
        let (a, z) = match self.branches.get(k) {
            Some(&r) => r,
            None => return None,
        };
        proof {
            assert(branch_in(self.items@, self.branches@, k as int, list.bound@));
        }
        let r = self.items.get(a as usize..z as usize);
        proof {
            if let Some(s) = r {
                assert(s@ == self.items@.subrange(a as int, z as int));
                assert forall|j: int| 0 <= j < s@.len() implies (#[trigger] s@[j]).spec_index()
                    <= list.bound@ by {
                    assert(s@[j] == self.items@[a + j]);
                }
            }
        }
        r
    }

    /// Appends the items of the branch `id` to the pool: nested sequences
    /// flattened, empty nodes dropped.
    #[verifier::spinoff_prover]
    fn push_items(
        &mut self,
        ir: &Ir,
        id: NodeId,
        stack: &mut Vec<NodeId>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<(), CompileError>)
        requires
            ir.wf(),
        ensures
            // PW11: one per node the walk pops, failed or not.
            old(m).n <= final(m).n <= old(m).n + walk(ir.nodes@, id),
            final(self).grows(old(self)),
            final(self).branches@ == old(self).branches@,
            final(self).plain@ == old(self).plain@,
            final(self).cond@ == old(self).cond@,
            // Every item added is at or below `id`.
            forall|j: int|
                old(self).items@.len() <= j < final(self).items@.len() ==> (#[trigger] final(self).items@[j]).spec_index()
                    <= id.spec_index(),
            r is Ok ==> final(self).items@ == old(self).items@ + flat(ir.nodes@, id),
            id.spec_index() < ir.nodes@.len() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
    {
        let ghost b0 = *self;
        let ghost m0 = m.n;
        proof {
            lemma_walk_ge(ir.nodes@, id);
        }
        stack.clear();
        try_push(stack, id)?;
        proof {
            assert(stack@ =~= seq![id]);
            assert(stack@.drop_last() =~= Seq::<NodeId>::empty());
            assert(stack@.last() == id);
            assert(wk_stack(ir.nodes@, stack@) == walk(ir.nodes@, id) + wk_stack(ir.nodes@, Seq::<NodeId>::empty()));
            assert(fl_stack(ir.nodes@, Seq::<NodeId>::empty()) =~= Seq::<NodeId>::empty());
            assert(fl_stack(ir.nodes@, stack@) == flat(ir.nodes@, id) + fl_stack(ir.nodes@, Seq::<NodeId>::empty()));
            assert(fl_stack(ir.nodes@, stack@) =~= flat(ir.nodes@, id));
        }
        while let Some(cur) = stack.pop()
            invariant
                ir.wf(),
                self.grows(&b0),
                self.branches@ == b0.branches@,
                self.plain@ == b0.plain@,
                self.cond@ == b0.cond@,
                forall|j: int| 0 <= j < stack@.len() ==> (#[trigger] stack@[j]).spec_index() <= id.spec_index(),
                forall|j: int|
                    b0.items@.len() <= j < self.items@.len() ==> (#[trigger] self.items@[j]).spec_index()
                        <= id.spec_index(),
                self.items@ + fl_stack(ir.nodes@, stack@) == b0.items@ + flat(ir.nodes@, id),
                m0 == old(m).n,
                m0 <= m.n,
                m.n + wk_stack(ir.nodes@, stack@) == m0 + walk(ir.nodes@, id),
            decreases weights(ir, stack@),
        {
            let ghost rest = stack@;
            proof {
                assert(rest.push(cur).drop_last() =~= rest);
                assert(fl_stack(ir.nodes@, rest.push(cur)) == flat(ir.nodes@, cur) + fl_stack(ir.nodes@, rest));
                assert(wk_stack(ir.nodes@, rest.push(cur)) == walk(ir.nodes@, cur) + wk_stack(ir.nodes@, rest));
                // One per node popped.
                lemma_walk_ge(ir.nodes@, cur);
                lemma_wk_stack_ge(ir.nodes@, rest);
                m.n = m.n + 1;
            }
            proof {
                lemma_pw_mono(
                    base(ir),
                    0,
                    if cur.spec_index() < ir.nodes@.len() {
                        cur.spec_index()
                    } else {
                        ir.nodes@.len()
                    },
                );
                // The pop took `cur`'s weight off the stack's.
                assert(rest.push(cur).drop_last() =~= rest);
                assert(weights(ir, rest.push(cur)) == weights(ir, rest) + weight(ir, cur));
            }
            match &ir.get(cur).ok_or_else(internal)?.kind {
                NodeKind::Concat(items) => {
                    push_concat(ir, cur, items, stack, Ghost(id))?;
                    proof {
                        assert(self.items@ + fl_stack(ir.nodes@, stack@) =~= b0.items@ + flat(ir.nodes@, id));
                    }
                },
                NodeKind::Empty => {
                    proof {
                        assert(flat(ir.nodes@, cur) =~= Seq::<NodeId>::empty());
                        assert(self.items@ + fl_stack(ir.nodes@, stack@) =~= self.items@ + (flat(ir.nodes@, cur)
                            + fl_stack(ir.nodes@, rest)));
                        assert(walk(ir.nodes@, cur) == 1);
                    }
                },
                _ => {
                    proof {
                        assert(walk(ir.nodes@, cur) == 1);
                    }
                    let ghost i0 = self.items@;
                    try_push(&mut self.items, cur)?;
                    proof {
                        assert forall|j: int| 0 <= j < b0.items@.len() implies #[trigger] self.items@[j]
                            == b0.items@[j] by {
                            assert(self.items@[j] == i0[j]);
                        }
                        assert(flat(ir.nodes@, cur) == seq![cur]);
                        assert(self.items@ + fl_stack(ir.nodes@, stack@) =~= i0 + (flat(ir.nodes@, cur)
                            + fl_stack(ir.nodes@, rest)));
                    }
                },
            }
        }
        proof {
            assert(self.items@ + fl_stack(ir.nodes@, stack@) =~= self.items@);
        }
        Ok(())
    }

    /// Ends a branch that started at item `from`.
    fn end_branch(&mut self, from: usize) -> (r: Result<(), CompileError>)
        ensures
            final(self).items@ == old(self).items@,
            final(self).plain@ == old(self).plain@,
            final(self).cond@ == old(self).cond@,
            final(self).grows(old(self)),
            r is Ok ==> final(self).branches@ == old(self).branches@.push(
                (from as u32, old(self).items@.len() as u32),
            ) && from as u32 == from && old(self).items@.len() as u32 == old(self).items@.len(),
            r is Err ==> final(self).branches@ == old(self).branches@,
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
    {
        let range = (index32(from)?, index32(self.items.len())?);
        try_push(&mut self.branches, range)
    }

    /// Builds the branches of `Body::Plain(id)` unless they are built.
    fn add_plain(
        &mut self,
        ir: &Ir,
        id: NodeId,
        stack: &mut Vec<NodeId>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<(), CompileError>)
        requires
            ir.wf(),
            old(self).wf(),
        ensures
            // PW11: one, and the walks of its branches, failed or not.
            old(m).n <= final(m).n <= old(m).n + 2 * dsz(ir.nodes@, id.spec_index() as int) + 2,
            r is Ok ==> final(self).wf(),
            final(self).plain@.len() == old(self).plain@.len(),
            final(self).cond@.len() == old(self).cond@.len(),
            r is Ok && id.spec_index() < old(self).plain@.len() ==> final(self).plain@[id.spec_index() as int].start != u32::MAX,
            r is Ok ==> forall|i: int|
                0 <= i < old(self).plain@.len() && old(self).plain@[i].start != u32::MAX ==> #[trigger] final(self).plain@[i].start
                    != u32::MAX,
            r is Ok && old(self).vals(ir.nodes@) ==> final(self).vals(ir.nodes@),
            id.spec_index() < ir.nodes@.len() && old(self).plain@.len() == ir.nodes@.len() ==> (r matches Err(e) ==> e.code
                == codes::ERROR_HEAP_FAILED),
            // PW5 in the arena's length (#1168).
            tree(ir.nodes@) && r is Ok ==> final(self).items@.len() <= old(self).items@.len() + ir.nodes@.len()
                && final(self).branches@.len() <= old(self).branches@.len() + ir.nodes@.len(),
    {
        let ghost m0 = m.n;
        let ghost dx = dsz(ir.nodes@, id.spec_index() as int);
        proof {
            // One per call.
            m.n = m.n + 1;
            lemma_dsz_ge(ir.nodes@, id.spec_index() as int);
        }
        if self.list(Body::Plain(id)).is_some() {
            return Ok(());
        }
        let ghost b0 = *self;
        let start = index32(self.branches.len())?;
        // An unbuilt list starts at `u32::MAX`: a pool of that many
        // branches cannot grow.
        if start == u32::MAX {
            return Err(heap_failed());
        }
        match &ir.get(id).ok_or_else(internal)?.kind {
            NodeKind::Alternation(alts) => {
                proof {
                    let x = id.spec_index() as int;
                    assert(children_below(&ir.nodes@[x].kind, x));
                    // PW11: the alternatives' walks are within the nodes
                    // below `id`, and so are the alternatives.
                    assert(kids(&ir.nodes@[x].kind) == alts@);
                    assert(dx == dlist(ir.nodes@, x, alts@, alts@.len() as int));
                    lemma_dlist_ge(ir.nodes@, x, alts@, alts@.len() as int);
                    assert(below_all(ir.nodes@));
                }
                // (A `for &alt in alts` loop.)
                let mut k: usize = 0;
                while k < alts.len()
                    invariant
                        m0 == old(m).n,
                        dx == dsz(ir.nodes@, id.spec_index() as int),
                        1 + alts@.len() + dlist(ir.nodes@, id.spec_index() as int, alts@, alts@.len() as int) <= 2 * dx + 2,
                        m0 + 1 <= m.n <= m0 + 1 + k + dlist(ir.nodes@, id.spec_index() as int, alts@, k as int),
                        id.spec_index() < ir.nodes@.len(),
                        below_all(ir.nodes@),
                        ir.wf(),
                        self.grows(&b0),
                        self.plain@ == b0.plain@,
                        self.cond@ == b0.cond@,
                        start == b0.branches@.len(),
                        forall|m: int| 0 <= m < alts@.len() ==> (#[trigger] alts@[m]).spec_index() < id.spec_index(),
                        forall|q: int| start <= q < self.branches@.len() ==> #[trigger] branch_in(self.items@, self.branches@, q, id.spec_index()),
                        k <= alts@.len(),
                        self.branches@.len() == start + k,
                        forall|q: int|
                            start <= q < self.branches@.len() ==> #[trigger] self.items@.subrange(
                                self.branches@[q].0 as int,
                                self.branches@[q].1 as int,
                            ) == flat(ir.nodes@, alts@[q - start]),
                        self.items@.len() <= b0.items@.len() + dlist(ir.nodes@, id.spec_index() as int, alts@, k as int),
                    decreases alts@.len() - k,
                {
                    let alt = alts[k];
                    proof {
                        // One per alternative, and its walk.
                        m.n = m.n + 1;
                        assert(alts@[k as int].spec_index() < id.spec_index());
                        lemma_walk_len(ir.nodes@, alt);
                        lemma_dlist_mono(ir.nodes@, id.spec_index() as int, alts@, k + 1, alts@.len() as int);
                        assert(dlist(ir.nodes@, id.spec_index() as int, alts@, k + 1) == dlist(
                            ir.nodes@,
                            id.spec_index() as int,
                            alts@,
                            k as int,
                        ) + dsz(ir.nodes@, alt.spec_index() as int) + 1);
                    }
                    let ghost b1 = *self;
                    let from = self.items.len();
                    self.push_items(ir, alt, stack, Tracked(m))?;
                    let ghost b2 = *self;
                    self.end_branch(from)?;
                    proof {
                        assert(below_all(ir.nodes@));
                        assert(alts@[k as int].spec_index() < id.spec_index());
                        lemma_flat_len(ir.nodes@, alt);
                    }
                    proof {
                        self.lemma_end_branch(&b1, &b2, start as int, from as int, id.spec_index());
                        assert forall|q: int|
                            start <= q < self.branches@.len() implies #[trigger] self.items@.subrange(
                            self.branches@[q].0 as int,
                            self.branches@[q].1 as int,
                        ) == flat(ir.nodes@, alts@[q - start]) by {
                            if q < b1.branches@.len() {
                                assert(branch_in(b1.items@, b1.branches@, q, id.spec_index()));
                                assert(self.branches@[q] == b1.branches@[q]);
                                assert(self.items@.subrange(self.branches@[q].0 as int, self.branches@[q].1 as int)
                                    =~= b1.items@.subrange(b1.branches@[q].0 as int, b1.branches@[q].1 as int));
                            } else {
                                assert(self.branches@[q] == (from as u32, b2.items@.len() as u32));
                                assert(self.items@.subrange(from as int, b2.items@.len() as int) =~= flat(ir.nodes@, alt));
                            }
                        }
                    }
                    k += 1;
                }
                proof {
                    let x = id.spec_index() as int;
                    assert(ir.nodes@[x].kind == NodeKind::Alternation(*alts));
                    if tree(ir.nodes@) {
                        assert(below_all(ir.nodes@));
                        assert(kids(&ir.nodes@[x].kind) == alts@);
                        lemma_dsz_tree(ir.nodes@, x);
                        lemma_dlist_ge(ir.nodes@, x, alts@, alts@.len() as int);
                    }
                }
            },
            _ => {
                proof {
                    // The one branch's walk.
                    assert(below_all(ir.nodes@));
                    lemma_walk_len(ir.nodes@, id);
                }
                let ghost b1 = *self;
                let from = self.items.len();
                self.push_items(ir, id, stack, Tracked(m))?;
                let ghost b2 = *self;
                self.end_branch(from)?;
                proof {
                    if tree(ir.nodes@) {
                        assert(below_all(ir.nodes@));
                        lemma_flat_arena(ir.nodes@, id);
                    }
                }
                proof {
                    self.lemma_end_branch(&b1, &b2, start as int, from as int, id.spec_index());
                    assert(self.branches@[start as int] == (from as u32, b2.items@.len() as u32));
                    assert(self.items@.subrange(from as int, b2.items@.len() as int) =~= flat(ir.nodes@, id));
                }
            },
        }
        let list = List { start, end: index32(self.branches.len())?, bound: Ghost(id.spec_index()) };
        let i = id.index();
        if i >= self.plain.len() {
            return Err(internal());
        }
        proof {
            assert(self.list_ok(list));
            self.lemma_grows_wf(&b0);
            NodeId::lemma_index(id, i);
            assert(bview_of(*self, list) =~= sbranches(ir.nodes@, id));
            if b0.vals(ir.nodes@) {
                self.lemma_vals_grows(&b0, ir.nodes@);
            }
        }
        let ghost pre = *self;
        self.plain[i] = list;
        proof {
            assert(self.items@ == pre.items@ && self.branches@ == pre.branches@);
            if b0.vals(ir.nodes@) {
                assert forall|m: int|
                    0 <= m < self.plain@.len() && self.plain@[m].start != u32::MAX implies #[trigger] bview_of(
                    *self,
                    self.plain@[m],
                ) == sbranches(ir.nodes@, NodeId::spec_new(m as usize)) by {
                    if m != i {
                        assert(self.plain@[m] == pre.plain@[m]);
                        assert(bview_of(*self, pre.plain@[m]) == bview_of(pre, pre.plain@[m]));
                    }
                }
            }
            assert forall|m: int| 0 <= m < self.plain@.len() implies #[trigger] self.slot_ok(
                self.plain@[m],
                m as nat,
            ) by {
                if m != i {
                    assert(pre.slot_ok(pre.plain@[m], m as nat));
                }
            }
            assert forall|m: int| 0 <= m < self.cond@.len() implies #[trigger] self.slot_ok(
                self.cond@[m],
                m as nat,
            ) by {
                assert(pre.slot_ok(pre.cond@[m], m as nat));
            }
        }
        Ok(())
    }

    /// Builds the branches of `Body::Cond(id)`: the condition's callout
    /// and assertion, then the "yes" items; then the "no" items.
    fn add_cond(
        &mut self,
        ir: &Ir,
        id: NodeId,
        stack: &mut Vec<NodeId>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<(), CompileError>)
        requires
            ir.wf(),
            old(self).wf(),
        ensures
            // PW11: one, and the walks of its two branches, failed or not;
            // in a forest within `body_work`.
            old(m).n <= final(m).n,
            tree(ir.nodes@) ==> final(m).n <= old(m).n + body_work(ir.nodes@.len() as int),
            r is Ok ==> final(self).wf(),
            final(self).plain@.len() == old(self).plain@.len(),
            final(self).cond@.len() == old(self).cond@.len(),
            // PW5 in the arena's length (#1168).
            tree(ir.nodes@) && r is Ok ==> final(self).items@.len() <= old(self).items@.len() + 2 * ir.nodes@.len() + 2
                && final(self).branches@.len() <= old(self).branches@.len() + 2,
    {
        let ghost m0 = m.n;
        proof {
            // One per call.
            m.n = m.n + 1;
        }
        let NodeKind::Conditional(c) = &ir.get(id).ok_or_else(internal)?.kind else {
            return Err(internal());
        };
        proof {
            let x = id.spec_index() as int;
            assert(children_below(&ir.nodes@[x].kind, x));
            if tree(ir.nodes@) {
                assert(below_all(ir.nodes@));
                lemma_flat_arena(ir.nodes@, c.yes);
                if let Some(no) = c.no {
                    lemma_flat_arena(ir.nodes@, no);
                }
                // PW11: each branch's walk is within the arena's nodes.
                lemma_walk_len(ir.nodes@, c.yes);
                lemma_dsz_tree(ir.nodes@, c.yes.spec_index() as int);
                if let Some(no) = c.no {
                    lemma_walk_len(ir.nodes@, no);
                    lemma_dsz_tree(ir.nodes@, no.spec_index() as int);
                }
            }
        }
        let ghost b0 = *self;
        let start = index32(self.branches.len())?;
        let from = self.items.len();
        if let Condition::Assertion { callout, assertion } = &c.cond {
            if let Some(co) = callout {
                try_push(&mut self.items, *co)?;
            }
            try_push(&mut self.items, *assertion)?;
        }
        proof {
            assert(self.grows(&b0));
            assert forall|j: int| from <= j < self.items@.len() implies (#[trigger] self.items@[j]).spec_index()
                <= id.spec_index() by {}
        }
        self.push_items(ir, c.yes, stack, Tracked(m))?;
        let ghost b2 = *self;
        self.end_branch(from)?;
        proof {
            self.lemma_end_branch_from(&b0, &b2, start as int, from as int, id.spec_index());
        }
        if let Some(no) = c.no {
            let ghost b3 = *self;
            let from = self.items.len();
            self.push_items(ir, no, stack, Tracked(m))?;
            let ghost b4 = *self;
            self.end_branch(from)?;
            proof {
                self.lemma_end_branch(&b3, &b4, start as int, from as int, id.spec_index());
                assert(self.grows(&b0));
            }
        }
        let list = List { start, end: index32(self.branches.len())?, bound: Ghost(id.spec_index()) };
        let i = id.index();
        if i >= self.cond.len() {
            return Err(internal());
        }
        proof {
            assert(self.list_ok(list));
            self.lemma_grows_wf(&b0);
        }
        let ghost pre = *self;
        self.cond[i] = list;
        proof {
            assert(self.items@ == pre.items@ && self.branches@ == pre.branches@);
            assert forall|m: int| 0 <= m < self.cond@.len() implies #[trigger] self.slot_ok(
                self.cond@[m],
                m as nat,
            ) by {
                if m != i {
                    assert(pre.slot_ok(pre.cond@[m], m as nat));
                }
            }
            assert forall|m: int| 0 <= m < self.plain@.len() implies #[trigger] self.slot_ok(
                self.plain@[m],
                m as nat,
            ) by {
                assert(pre.slot_ok(pre.plain@[m], m as nat));
            }
        }
        Ok(())
    }

    /// A branch ended after `push_items` from `b1` (to `b2`), with every
    /// item from `from` at or below `bound`: the branches from `start` stay
    /// at or below `bound`, and the bodies only grew.
    proof fn lemma_end_branch(&self, b1: &Self, b2: &Self, start: int, from: int, bound: nat)
        requires
            from == b1.items@.len(),
            b2.grows(b1),
            b2.branches@ == b1.branches@,
            forall|j: int|
                b1.items@.len() <= j < b2.items@.len() ==> (#[trigger] b2.items@[j]).spec_index() <= bound,
            self.items@ == b2.items@,
            self.branches@ == b2.branches@.push((from as u32, b2.items@.len() as u32)),
            from as u32 == from,
            b2.items@.len() as u32 == b2.items@.len(),
            forall|q: int| start <= q < b1.branches@.len() ==> #[trigger] branch_in(b1.items@, b1.branches@, q, bound),
        ensures
            self.grows(b1),
            forall|q: int| start <= q < self.branches@.len() ==> #[trigger] branch_in(self.items@, self.branches@, q, bound),
    {
        assert forall|q: int| start <= q < self.branches@.len() implies #[trigger] branch_in(self.items@, self.branches@, q, bound) by {
            if q < b1.branches@.len() {
                assert(branch_in(b1.items@, b1.branches@, q, bound));
                assert(self.branches@[q] == b1.branches@[q]);
                assert forall|j: int|
                    self.branches@[q].0 <= j < self.branches@[q].1 implies (#[trigger] self.items@[j]).spec_index()
                    <= bound by {
                    assert(self.items@[j] == b1.items@[j]);
                }
            } else {
                assert(self.branches@[q] == (from as u32, b2.items@.len() as u32));
            }
        }
    }

    /// As [`lemma_end_branch`](Self::lemma_end_branch), for a branch whose
    /// first items were pushed before `b1` (from `b0`).
    proof fn lemma_end_branch_from(&self, b0: &Self, b2: &Self, start: int, from: int, bound: nat)
        requires
            from == b0.items@.len(),
            start == b0.branches@.len(),
            b2.grows(b0),
            b2.branches@ == b0.branches@,
            forall|j: int|
                b0.items@.len() <= j < b2.items@.len() ==> (#[trigger] b2.items@[j]).spec_index() <= bound,
            self.items@ == b2.items@,
            self.branches@ == b2.branches@.push((from as u32, b2.items@.len() as u32)),
            from as u32 == from,
            b2.items@.len() as u32 == b2.items@.len(),
        ensures
            self.grows(b0),
            forall|q: int| start <= q < self.branches@.len() ==> #[trigger] branch_in(self.items@, self.branches@, q, bound),
    {
        assert forall|q: int| start <= q < self.branches@.len() implies #[trigger] branch_in(self.items@, self.branches@, q, bound) by {
            assert(self.branches@[q] == (from as u32, b2.items@.len() as u32));
        }
    }

}

/// Shared state for the passes.
struct Study<'a> {
    ir: &'a Ir,
    /// The library: code units, and the start bitmap's meaning, depend on
    /// it (design 4.9).
    width: Width,
    utf: bool,
    ucp: bool,
    fcc: &'a [u8],
    /// The tables' `cbits` (the `\d`, `\s`, `\w` and POSIX class maps).
    cbits: &'a [u8],
    /// Upstream's `backref_map`: bit `n` for a backreference to group
    /// `n < 32`, bit 0 for any higher one.
    backref_map: u32,
    /// `(*PRUNE)` or `(*SKIP)` somewhere (`had_pruneorskip`).
    prune_or_skip: bool,
    /// The end of the first repeat whose minimum and maximum differ: from
    /// there on, upstream's `req_varyopt` is `REQ_VARY`.
    vary_from: usize,
    /// Per node: its compile facts, for group-like nodes.
    facts: Vec<Option<GroupFacts>>,
    /// Every body's branches.
    bodies: Bodies,
    /// Per node: what it compiles to if it is a one-character item.
    leaves: Vec<Option<Leaf<'a>>>,
    /// A first-significant-item scan landed in a `{0}` group's second
    /// branch ([`Info::skip_zero_branch`]).
    landed: Cell<bool>,
    /// The repeats written possessive.
    written: &'a WrittenPossessive,
}


/// Fills the study facts of `info` for `ir`: the anchoring bit of
/// `all_options`, `match_empty`, `jchanged`, and (unless start-of-match
/// optimization is off) the first and last code units, the start bitmap
/// and the minimum length.
pub fn run(ir: &Ir, options: &CompileOptions, info: &mut Info) -> Result<(), CompileError>
    requires
        ir.wf(),
{
    run_with(ir, options, info, &WrittenPossessive::of(ir)?)
}

/// [`run`] on an IR that auto-possessification has rewritten: `written`
/// holds the repeats that were possessive before it.
pub fn run_with(
    ir: &Ir,
    options: &CompileOptions,
    info: &mut Info,
    written: &WrittenPossessive,
) -> Result<(), CompileError>
    requires
        ir.wf(),
{
    run_width(ir, options, info, written, Width::W8)
}

/// [`run_with`] for the library of `width` (design 4.9): the first and
/// last code units are in its code units (in UTF-16, the high surrogate of
/// a character above 0xffff), and in the 16- and 32-bit libraries the
/// start bitmap's bit 0xff stands for 0xff and every code unit above it,
/// as upstream's.
pub fn run_width(
    ir: &Ir,
    options: &CompileOptions,
    info: &mut Info,
    written: &WrittenPossessive,
    width: Width,
) -> Result<(), CompileError>
    requires
        ir.wf(),
    ensures
        old(info).all_options & crate::options::ANCHORED != 0 ==> final(info).all_options & crate::options::ANCHORED != 0,
{
    // The study's steps (PW11, #1168), counted here only.
    let tracked mut m = crate::compile::work::Meter { n: 0 };
    run_parts(ir, options, info, written, width, true, Tracked(&mut m))
}

/// The start bitmap [`run_width`] finds for `ir` (`PCRE2_INFO_FIRSTBITMAP`),
/// without the minimum length: what a fast-tier compile's code block
/// carries (engine.rs). `info` holds the basics the pipeline fills from
/// the IR; the facts the study writes into it are left there.
pub fn start_bitmap(
    ir: &Ir,
    options: &CompileOptions,
    info: &mut Info,
    written: &WrittenPossessive,
    width: Width,
) -> (r: Result<Option<[u8; 32]>, CompileError>)
    requires
        ir.wf(),
    ensures
        plain_study(ir, options, width) && root_lit(ir) ==> crate::compile::subset::heap_err(r),
        plain_study(ir, options, width) && root_lit(ir) ==> (r matches Ok(b) ==> b == old(info).first_bitmap),
        bits_study(ir, options, width) ==> crate::compile::subset::heap_err(r),
        bits_study(ir, options, width) ==> (r matches Ok(b) ==> bitmap_is(b, old(info).first_bitmap, start_map(ir, options))),
{
    proof {
        if plain_study(ir, options, width) && root_lit(ir) {
            lemma_lead_lit(ir);
        }
    }
    // The study's steps (PW11, #1168), counted here only.
    let tracked mut m = crate::compile::work::Meter { n: 0 };
    run_parts(ir, options, info, written, width, false, Tracked(&mut m))?;
    Ok(info.first_bitmap)
}

/// The study of a pattern the direct emit takes (verus/theorems/DE1.md):
/// a [`plain_ir`] in the 8-bit library, outside UTF and UCP, with the
/// default tables.
pub open spec fn plain_study(ir: &Ir, options: &CompileOptions, width: Width) -> bool {
    &&& plain_ir(ir)
    &&& options.tables is None
    &&& width == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& ir.options.compile & UCP == 0
}

/// The study of `ir` up to its compile facts: the tables' maps, the
/// bodies, the leaves, the pattern-wide facts and each body's compile
/// facts.
fn study_of<'a>(
    ir: &'a Ir,
    options: &'a CompileOptions,
    written: &'a WrittenPossessive,
    width: Width,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: Result<Study<'a>, CompileError>)
    requires
        ir.wf(),
    ensures
        // PW11: for an arena in which no node has two parents, within
        // `of_len_work`, failed or not.
        tree(ir.nodes@) ==> final(m).n <= old(m).n + of_len_work(
            ir.nodes@.len() as int,
            srefs(ir.nodes@, ir.nodes@.len() as int) as int,
        ),
        r matches Ok(st) ==> st.wf() && st.ir == ir && st.width == width,
        // PW11: the leaves' class sizes are within the IR's.
        r matches Ok(st) ==> st.cls() <= cls_size(ir.nodes@, ir.nodes@.len() as int),
        // PW5 in the arena's length (#1168).
        tree(ir.nodes@) ==> (r matches Ok(st) ==> pool_in(st.bodies, ir.nodes@.len() as int)),
        r matches Ok(st) ==> st.utf == (ir.options.compile & UTF != 0) && st.ucp == (ir.options.compile & UCP != 0),
        plain_study(ir, options, width) ==> crate::compile::subset::heap_err(r),
        plain_study(ir, options, width) ==> (r matches Ok(st) ==> st.plain() && st.facts_below(ir.nodes@.len() as int)),
        bits_study(ir, options, width) ==> (r matches Ok(st) ==> st.bits_plain() && st.facts_ok(ir.nodes@.len() as int)),
{
    let ghost m0 = m.n;
    let ghost n = ir.nodes@.len() as int;
    let ghost g = srefs(ir.nodes@, n) as int;
    proof {
        lemma_len_ge(n);
    }
    let compile_options = ir.options.compile;
    // (An `as_deref().map_or(..)`.)
    let tables: &[u8] = match &options.tables {
        Some(t) => &t[..],
        None => &crate::tables::default_tables()[..],
    };
    // (Two `get`s of the ranges.)
    if tables.len() < FCC_OFFSET + 256 || tables.len() < CBITS_OFFSET + CBITS_LENGTH {
        return Err(internal());
    }
    let fcc = vstd::slice::slice_subrange(tables, FCC_OFFSET, FCC_OFFSET + 256);
    let cbits = vstd::slice::slice_subrange(tables, CBITS_OFFSET, CBITS_OFFSET + CBITS_LENGTH);
    let mut st = Study {
        ir,
        width,
        utf: compile_options & UTF != 0,
        ucp: compile_options & UCP != 0,
        fcc,
        cbits,
        backref_map: 0,
        prune_or_skip: false,
        vary_from: usize::MAX,
        facts: Vec::new(),
        bodies: Bodies::build(ir, Tracked(m))?,
        leaves: Vec::new(),
        landed: new_flag(),
        written,
    };
    proof {
        // The default tables' `fcc` is C's case flip.
        if options.tables is None {
            assert(tables@ == crate::tables::default_block());
            assert forall|c: int| 0 <= c < 256 implies #[trigger] st.fcc@[c] == c_flip(c) as u8 by {
                assert(st.fcc@[c] == tables@[FCC_OFFSET + c]);
                assert(crate::tables::default_block()[FCC_OFFSET + c] == c_flip(c) as u8);
            }
            assert forall|j: int| 0 <= j < CBITS_LENGTH implies #[trigger] st.cbits@[j] == crate::tables::default_block()[CBITS_OFFSET
                + j] by {
                assert(st.cbits@[j] == tables@[CBITS_OFFSET + j]);
            }
        }
    }
    st.leaves = st.all_leaves(Tracked(m))?;
    st.scan(Tracked(m));
    // The compile facts' steps (PW11, #1168).
    let ghost mf = m.n;
    let done = st.compile_facts(Tracked(m));
    proof {
        // Failed or not: within `facts_work`, and for an arena in which no
        // node has two parents, within `facts_len_work`.
        assert(m.n <= mf + facts_work(st.bodies, n));
        if tree(ir.nodes@) {
            lemma_facts_len(st.bodies, n);
            assert(m.n <= mf + facts_len_work(n));
            // The study up to here: the bodies, the leaves, the scan and
            // the compile facts.
            assert(m.n <= m0 + of_len_work(n, g));
        }
    }
    done?;
    Ok(st)
}

/// [`plain_study`] for the start bits: the classes of [`cls_facts`].
pub open spec fn bits_study(ir: &Ir, options: &CompileOptions, width: Width) -> bool {
    &&& plain_study(ir, options, width)
    &&& cls_facts(ir)
}

/// Start-of-match optimization is on (`PCRE2_NO_START_OPTIMIZE` off).
pub open spec fn start_opt(ir: &Ir, options: &CompileOptions) -> bool {
    options.optimization_flags & OPTIM_START_OPTIMIZE != 0 && ir.options.compile & NO_START_OPTIMIZE == 0
}

/// The default tables' case flips.
pub open spec fn default_fcc() -> Seq<u8> {
    Seq::new(256, |c: int| c_flip(c) as u8)
}

/// The start bitmap [`start_bitmap`] finds for a pattern of
/// [`bits_study`] (verus/theorems/DE1.md, item 13): with start-of-match
/// optimization on, the start bits of the pattern's body if they are found
/// (`Done`, within [`CALL_LIMIT`] calls) and are not one character, or a
/// case pair, which the study makes a first code unit instead ([`sp_pair`]).
pub closed spec fn start_map(ir: &Ir, options: &CompileOptions) -> Option<ISet<u32>> {
    let g = sb_body(ir.nodes@, ir.root);
    if start_opt(ir, options) && g.rc == Ssb::Done && g.calls <= CALL_LIMIT && sp_pair(g.bits, default_fcc(), 0, None, None) is None {
        Some(g.bits)
    } else {
        None
    }
}

/// What [`start_map`] is, for [`bits`].
proof fn lemma_start_map(ir: &Ir, options: &CompileOptions)
    ensures
        start_map(ir, options) == ({
            let g = sb_body(ir.nodes@, ir.root);
            if start_opt(ir, options) && g.rc == Ssb::Done && g.calls <= CALL_LIMIT && sp_pair(g.bits, default_fcc(), 0, None, None) is None {
                Some(g.bits)
            } else {
                None
            }
        }),
{
}

/// `b` is the start bitmap `m` says, `old` when there is none.
pub open spec fn bitmap_is(b: Option<[u8; 32]>, old: Option<[u8; 32]>, m: Option<ISet<u32>>) -> bool {
    match m {
        Some(s) => b matches Some(a) && holds(a, s),
        None => b == old,
    }
}

/// The start bitmap of a pattern whose first item is a class, outside UTF
/// and UCP in the 8-bit library, with the built-in tables and start-of-match
/// optimization on: the class's characters, as `bits_item` finds them for
/// its leaf (`find_leaf`'s `Leaf::Class`). `None` where that does not
/// apply, for the study to decide: a class with property items, every
/// character or none, `[^c]`, a shape other than two characters that are
/// not a case pair, or one or two characters the study makes a first code
/// unit ([`sp_pair`]). A fast-tier compile, which keeps only the bitmap,
/// takes it instead of the study (engine.rs, verus/theorems/DE1.md item 13).
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
pub fn class_start_of(ir: &Ir, options: &CompileOptions, width: Width) -> (r: Option<[u8; 32]>)
    requires
        ir.wf(),
    ensures
        r matches Some(b) ==> (bits_study(ir, options, width) ==> (start_map(ir, options) matches Some(s) && holds(b, s))),
{
    match width {
        Width::W8 => {},
        _ => return None,
    }
    if ir.options.compile & (UTF | UCP) != 0 || options.tables.is_some() || options.options & MATCH_INVALID_UTF != 0 {
        return None;
    }
    if options.optimization_flags & OPTIM_START_OPTIMIZE == 0 || ir.options.compile & NO_START_OPTIMIZE != 0 {
        return None;
    }
    let root = ir.get(ir.root)?;
    let first = match &root.kind {
        NodeKind::Class(_) => ir.root,
        NodeKind::Concat(items) => {
            if items.len() == 0 {
                return None;
            }
            items[0]
        },
        _ => return None,
    };
    let node = ir.get(first)?;
    let set = match &node.kind {
        NodeKind::Class(set) => set,
        _ => return None,
    };
    let n = set.ranges.len();
    // Property items, a set of every character or none (`full_or_empty`),
    // or `[^c]` (`OP_NOT`).
    if !set.props.is_empty() || n == 0 || (n == 1 && set.ranges[0].0 == 0 && set.ranges[0].1 >= 0xff) || (set.negated
        && n == 1 && set.ranges[0].0 == set.ranges[0].1) {
        return None;
    }
    let tables: &[u8] = &crate::tables::default_tables()[..];
    if tables.len() < FCC_OFFSET + 256 {
        return None;
    }
    let fcc = vstd::slice::slice_subrange(tables, FCC_OFFSET, FCC_OFFSET + 256);
    match ir.class_shape(first) {
        None => {},
        Some(ClassShape::Literals { first: a, second: Some(b) }) => {
            if case_pair_in(fcc, a, b, node.options.extra, false, false).is_some() {
                return None;
            }
        },
        _ => return None,
    }
    let words = set.bitmap_below_256();
    let mut bits: Bitmap = [0u8; 32];
    proof {
        broadcast use vstd::array::group_array_axioms;

        assert forall|i: int| 0 <= i < 32 implies #[trigger] bits[i] == 0 by {}
        lemma_zero_bits(bits);
    }
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            set.props@.len() == 0,
            forall|x: u32| #[trigger] bit_set(bits, x) <==> (x < c && bit(words, x as int)),
        decreases 256 - c,
    {
        if member_below_256(&words, c) {
            set_bit(&mut bits, c);
        }
        c += 1;
    }
    // (`bitmap_pair_in`'s steps are counted by the study only.)
    let tracked mut mp = crate::compile::work::Meter { n: 0 };
    if bitmap_pair_in(&bits, fcc, false, false, Width::W8, Tracked(&mut mp)).is_some() {
        return None;
    }
    proof {
        if bits_study(ir, options, width) {
            let nd = ir.nodes@[first.spec_index() as int];
            assert(nd == *node);
            assert(nd.kind is Class);
            reveal(cg_pcre2_syntax::subset::ir_not_rest);
            assert(!cg_pcre2_syntax::subset::not_ranges(&*set));
            assert(!leaf_fail(nd));
            lemma_class_first(ir, first);
            let ls = leaf_set(nd);
            assert forall|x: u32| #[trigger] bit_set(bits, x) <==> ls.contains(x) by {
                broadcast use vstd::iset::lemma_iset_new;

                if x < 256 {
                    assert(bit(words, x as int) == (covers(set.ranges@, x as int) != set.negated));
                    assert(set_chars(&*set).contains(x) == (covers(set.ranges@, x as int) != set.negated));
                }
            }
            assert(holds(bits, ls));
            let g = sb_body(ir.nodes@, ir.root);
            assert(ISet::empty().union(ls) =~= ls);
            assert(g.bits == ls);
            assert(g.rc == Ssb::Done && g.calls <= CALL_LIMIT);
            assert(tables@ == crate::tables::default_block());
            assert forall|i: int| 0 <= i < 256 implies #[trigger] fcc@[i] == default_fcc()[i] by {
                assert(fcc@[i] == tables@[FCC_OFFSET + i]);
                assert(crate::tables::default_block()[FCC_OFFSET + i] == c_flip(i) as u8);
            }
            assert(fcc@ =~= default_fcc());
            assert(ISet::new(|x: u32| bit_set(bits, x)) =~= ls);
            assert(sp_pair(g.bits, default_fcc(), 0, None, None) is None);
            assert(start_opt(ir, options));
            lemma_start_map(ir, options);
            assert(start_map(ir, options) == Some(ls));
        }
    }
    Some(bits)
}

/// The start bits of a pattern whose first item `first` is a class: that
/// class's, found in one call.
proof fn lemma_class_first(ir: &Ir, first: NodeId)
    requires
        ir.wf(),
        first.spec_index() < ir.nodes@.len(),
        ir.nodes@[first.spec_index() as int].kind is Class,
        !leaf_fail(ir.nodes@[first.spec_index() as int]),
        first == ir.root || (ir.nodes@[ir.root.spec_index() as int].kind matches NodeKind::Concat(items) && items@.len() > 0
            && items@[0] == first),
    ensures
        sb_body(ir.nodes@, ir.root) == (Sb {
            rc: Ssb::Done,
            bits: ISet::empty().union(leaf_set(ir.nodes@[first.spec_index() as int])),
            calls: 1,
        }),
{
    let nodes = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let f = first.spec_index() as int;
    assert(children_below(&nodes[r].kind, r));
    assert(!(nodes[r].kind is Alternation));
    let br = flat(nodes, ir.root);
    assert(sbranches(nodes, ir.root) == seq![br]);
    if first == ir.root {
        assert(br == seq![ir.root]);
    } else {
        let items = nodes[r].kind->Concat_0@;
        assert(br == flats(nodes, items, r));
        lemma_flats_cons(nodes, items, r);
        assert(f < r);
        assert(flat(nodes, first) == seq![first]);
        assert(br[0] == first);
    }
    assert(br[0] == first);
    let o2 = Sb { rc: Ssb::Done, bits: sb_init().bits.union(leaf_set(nodes[f])), calls: 1 };
    assert(sb_item(nodes, r, first, sb_init()) == (o2, Step::Stop));
    assert(sb_items(nodes, r, br, 0, sb_init()) == (o2, 1u8));
    assert(sb_brs(nodes, r, seq![br], 1, o2) == o2);
    assert(sb_brs(nodes, r, seq![br], 0, sb_init()) == o2);
}

/// [`run_width`], with the minimum length only when `min_length`.
#[verifier::spinoff_prover]
fn run_parts(
    ir: &Ir,
    options: &CompileOptions,
    info: &mut Info,
    written: &WrittenPossessive,
    width: Width,
    min_length: bool,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        ir.wf(),
    ensures
        // PW11: for an arena in which no node has two parents, the whole
        // study, the minimum length (PW5's counts) included, is within
        // `run_len_work`, failed or not, its classes' sizes `cls_size`
        // included.
        tree(ir.nodes@) ==> final(m).n <= old(m).n + run_len_work(
            ir.nodes@.len() as int,
            srefs(ir.nodes@, ir.nodes@.len() as int) as int,
            cls_size(ir.nodes@, ir.nodes@.len() as int) as int,
            ir.captures as int,
        ),
        old(info).all_options & crate::options::ANCHORED != 0 ==> final(info).all_options & crate::options::ANCHORED != 0,
        plain_study(ir, options, width) && lead_lit(ir) && !min_length ==> crate::compile::subset::heap_err(r),
        plain_study(ir, options, width) && lead_lit(ir) && !min_length ==> (r is Ok ==> final(info).first_bitmap
            == old(info).first_bitmap),
        bits_study(ir, options, width) && !min_length ==> crate::compile::subset::heap_err(r),
        bits_study(ir, options, width) && !min_length ==> (r is Ok ==> bitmap_is(
            final(info).first_bitmap,
            old(info).first_bitmap,
            start_map(ir, options),
        )),
{
    // The pieces' contracts say all this reads of these.
    hide(lead_lit);
    hide(plain_ir);
    hide(sb_body);
    hide(sb_item);
    hide(opt_node);
    let ghost plain = plain_study(ir, options, width);
    let ghost lit = plain && lead_lit(ir) && !min_length;
    let ghost bits = bits_study(ir, options, width) && !min_length;
    let ghost g = sb_body(ir.nodes@, ir.root);
    let ghost map = start_map(ir, options);
    let compile_options = ir.options.compile;
    let mut optim = options.optimization_flags;
    if compile_options & NO_AUTO_POSSESS != 0 {
        let ghost x = optim;
        optim &= !OPTIM_AUTO_POSSESS;
        proof {
            assert((x & !1u32) & 4 == x & 4) by (bit_vector);
        }
    }
    if compile_options & NO_DOTSTAR_ANCHOR != 0 {
        let ghost x = optim;
        optim &= !OPTIM_DOTSTAR_ANCHOR;
        proof {
            assert((x & !2u32) & 4 == x & 4) by (bit_vector);
        }
    }
    if compile_options & NO_START_OPTIMIZE != 0 {
        let ghost x = optim;
        optim &= !OPTIM_START_OPTIMIZE;
        proof {
            assert((x & !4u32) & 4 == 0) by (bit_vector);
        }
    }
    proof {
        assert(optim & OPTIM_START_OPTIMIZE != 0 <==> start_opt(ir, options));
    }
    let dotstar = optim & OPTIM_DOTSTAR_ANCHOR != 0;

    // The study's steps (PW11, #1168): from `m0`, each part within its
    // bound, which the parts after it add to.
    let ghost m0 = m.n;
    let ghost n = ir.nodes@.len() as int;
    let ghost ng = srefs(ir.nodes@, n) as int;
    proof {
        lemma_len_ge(n);
        lemma_mlen_ge(n, ng, ir.captures as int);
    }
    let st = study_of(ir, options, written, width, Tracked(m))?;
    // The whole pattern's compile facts' steps.
    let ghost mt = m.n;
    let top = st.top_facts(Tracked(m));
    proof {
        assert(m.n <= mt + regex_work(st.bodies));
        if tree(ir.nodes@) {
            lemma_facts_len(st.bodies, n);
            assert(m.n <= mt + regex_len_work(n));
            assert(m.n <= m0 + of_len_work(n, ng) + regex_len_work(n));
        }
    }
    let top = top?;
    proof {
        if lit {
            assert(top.first.is_set());
        }
        if bits {
            assert(gf_ok(top.first, g));
            assert(st.fcc@ =~= default_fcc());
        }
    }

    info.jchanged = ir.facts.jchanged;
    info.match_empty = top.ret < 0;
    let mut req = top.req;
    if ir.facts.has_accept {
        req = Cu {
            unit: 0,
            flags: REQ_NONE,
        };
    }

    let mut anchored = info.all_options & ANCHORED != 0;
    // The anchoring scans' memo, shared by both.
    let mut line_memo = Vec::new();
    let ghost ma0 = m.n;
    if !anchored {
        // The anchoring scan's steps.
        let a = st.line_top(Line::Anchored, dotstar, &mut line_memo, Tracked(m));
        proof {
            // Failed or not: within `line_work`, and for an arena in which
            // no node has two parents, within `line_len_work`.
            assert(m.n <= ma0 + line_work(st.bodies, n));
            if tree(ir.nodes@) {
                lemma_scan_len(st.bodies, n);
                assert(m.n <= ma0 + line_len_work(n));
            }
        }
        if a? {
            info.all_options |= ANCHORED;
            anchored = true;
        }
    }
    proof {
        if tree(ir.nodes@) {
            assert(m.n <= m0 + of_len_work(n, ng) + regex_len_work(n) + line_len_work(n));
        }
    }
    if optim & OPTIM_START_OPTIMIZE == 0 {
        info.skip_zero_branch = flag_get(&st.landed);
        return Ok(());
    }

    let ghost mu = m.n;
    let units = code_units(&st, info, top.first, req, anchored, dotstar, &mut line_memo, Tracked(m));
    proof {
        if tree(ir.nodes@) {
            assert(m.n <= mu + units_len_work(n));
        }
    }
    let (minmin, first_set, startline) = units?;
    proof {
        if bits && (first_set || startline) {
            assert(map is None);
        }
    }
    let ghost mb = m.n;
    let r = bitmap_and_length(&st, info, minmin, first_set || startline, min_length, Tracked(m));
    proof {
        if tree(ir.nodes@) {
            // The start bitmap and the minimum length.
            assert(m.n <= mb + sbitmap_len_work(n, st.cls()) + mlen_len_work(n, ng, ir.captures as int));
            // The leaves' class sizes are within the IR's.
            lemma_bits_len_cls(n, st.cls(), cls_size(ir.nodes@, n) as int);
            assert(m.n <= m0 + run_len_work(n, ng, cls_size(ir.nodes@, n) as int, ir.captures as int));
        }
    }
    r
}

/// study()'s start bitmap, when there is no first code unit and no
/// start-of-line rule (`units`), then the minimum length, the larger of
/// it and `minmin`, and the skipped zero branch, for [`run_parts`]. Split
/// out of [`run_parts`] for its rlimit share.
#[verifier::spinoff_prover]
fn bitmap_and_length(
    st: &Study,
    info: &mut Info,
    minmin: i32,
    units: bool,
    min_length: bool,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        st.wf(),
        0 <= minmin <= 2,
        tree(st.ir.nodes@) ==> pool_in(st.bodies, st.ir.nodes@.len() as int),
    ensures
        // PW11: for an arena in which no node has two parents, at most one
        // `study_bitmap` and one minimum length, failed or not.
        tree(st.ir.nodes@) ==> final(m).n <= old(m).n + sbitmap_len_work(st.ir.nodes@.len() as int, st.cls())
            + mlen_len_work(
            st.ir.nodes@.len() as int,
            srefs(st.ir.nodes@, st.ir.nodes@.len() as int) as int,
            st.ir.captures as int,
        ),
        final(info).all_options == old(info).all_options,
        units ==> final(info).first_bitmap == old(info).first_bitmap,
        st.plain() && units && !min_length ==> crate::compile::subset::heap_err(r),
        st.bits_plain() && !min_length ==> crate::compile::subset::heap_err(r),
        st.bits_plain() && st.fcc@ == default_fcc() && !min_length ==> (r is Ok ==> ({
            let g = sb_body(st.ir.nodes@, st.ir.root);
            if !units && g.rc == Ssb::Done && g.calls <= CALL_LIMIT && sp_pair(g.bits, default_fcc(), 0, None, None) is None {
                bitmap_is(final(info).first_bitmap, old(info).first_bitmap, Some(g.bits))
            } else {
                final(info).first_bitmap == old(info).first_bitmap
            }
        })),
{
    hide(sb_body);
    let ir = st.ir;
    let mut minmin = minmin;
    let mut map_set = false;
    let ghost n = ir.nodes@.len() as int;
    proof {
        lemma_len_ge(n);
        if tree(ir.nodes@) {
            // The minimum length in the arena's length (PW11), so its
            // bound is not negative when it does not run.
            lemma_mlen_len(st, n, srefs(ir.nodes@, n) as int);
        }
    }
    if !units {
        map_set = study_bitmap(st, info, Tracked(m))?;
    }
    let mut minlength = 0;
    let ghost mm = m.n;
    // (A let chain.)
    if min_length && !info.match_empty && !ir.facts.has_accept && ir.facts.max_backref <= MAX_CACHE_BACKREF {
        proof {
            // PW5 in the arena's length (#1168): `run`'s rounds and steps,
            // for an arena in which no node has two parents.
            if tree(ir.nodes@) {
                lemma_minlength_len(st, n);
                assert(minlength_rounds(st) <= minlength_len_rounds(n));
            }
        }
        // `new`'s steps (PW5) on the study's meter.
        let mut ml = MinLength::new(st, Tracked(m))?;
        // `new`'s passes are on the study's meter.
        assert(m.n >= mm + 5 * n);
        let ghost mr = m.n;
        let found = ml.run();
        proof {
            // `run`'s rounds and their own loops, PW5's counts, are the
            // study's steps too (PW11).
            m.n = m.n + (ml.work@ + ml.steps@) as nat;
        }
        assert(m.n == mr + ml.work@ + ml.steps@);
        assert(m.n <= mm + minlength_new_work(ir) + minlength_bound(st));
        if let Some(min) = found? {
            minlength = min.min(MAX_MINLENGTH);
        }
    }
    if map_set && minmin == 0 {
        minmin = 1;
    }
    // (A `u32::try_from` of the larger.)
    let least = if minlength > minmin {
        minlength
    } else {
        minmin
    };
    if least < 0 {
        return Err(internal());
    }
    // `least` is not negative here.
    #[allow(clippy::cast_sign_loss)]
    let least = least as u32;
    info.min_length = least;
    info.skip_zero_branch = flag_get(&st.landed);
    Ok(())
}

/// pcre2_compile()'s first code unit (the body's `first`, else an asserted
/// one), or else its start-of-line rule, and its last code unit `req`: the
/// characters they add to the minimum length, whether the first code unit
/// is set and whether the start-of-line rule is. Split out of
/// [`run_parts`] for its rlimit share.
#[verifier::spinoff_prover]
// The meter (PW11) is the eighth, a ghost one.
#[allow(clippy::too_many_arguments)]
fn code_units(
    st: &Study,
    info: &mut Info,
    first: Cu,
    req: Cu,
    anchored: bool,
    dotstar: bool,
    line_memo: &mut Vec<[bool; 2]>,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: Result<(i32, bool, bool), CompileError>)
    requires
        st.wf(),
        tree(st.ir.nodes@) ==> pool_in(st.bodies, st.ir.nodes@.len() as int),
    ensures
        // PW11: for an arena in which no node has two parents, within
        // `units_len_work`, failed or not.
        tree(st.ir.nodes@) ==> final(m).n <= old(m).n + units_len_work(st.ir.nodes@.len() as int),
        final(info).all_options == old(info).all_options,
        final(info).first_bitmap == old(info).first_bitmap,
        r matches Ok(t) ==> 0 <= t.0 <= 2,
        st.plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
        st.plain() && first.is_set() ==> (r matches Ok(t) ==> t.1),
        st.bits_plain() && st.fcc@ == default_fcc() && gf_ok(first, sb_body(st.ir.nodes@, st.ir.root)) && (ca_body(
            st.ir.nodes@,
            st.ir.root,
        ) ==> anchored) ==> (r matches Ok(t) ==> (t.1 || t.2 ==> sb_body(st.ir.nodes@, st.ir.root).rc != Ssb::Done || sp_pair(
            sb_body(st.ir.nodes@, st.ir.root).bits,
            default_fcc(),
            0,
            None,
            None,
        ) is Some)),
{
    hide(plain_ir);
    hide(sb_body);
    let ghost g = sb_body(st.ir.nodes@, st.ir.root);
    let ghost first0 = first;
    let mut first = first;
    let mut minmin: i32 = 0;
    // The scans' steps (PW11, #1168): from `m0`, at most one of each.
    let ghost m0 = m.n;
    let ghost n = st.ir.nodes@.len() as int;
    proof {
        lemma_len_ge(n);
    }
    if first.flags >= REQ_NONE {
        // The asserted code unit scan's steps.
        let asserted = st.asserted_top(Tracked(m));
        proof {
            assert(m.n <= m0 + asserted_work(st.bodies, n));
            if tree(st.ir.nodes@) {
                lemma_scan_len(st.bodies, n);
                assert(m.n <= m0 + asserted_len_work(n));
            }
        }
        let asserted = asserted?;
        if asserted.is_set() && asserted.unit != req.unit {
            first = asserted;
        }
    }
    proof {
        if st.plain() {
            assert(first == first0);
        }
    }
    let mut first_set = false;
    let mut startline = false;
    if first.is_set() {
        proof {
            // A first code unit leaves start bits of it alone or with its
            // flip, which make no bitmap.
            if st.bits_plain() && st.fcc@ == default_fcc() && gf_ok(first, g) && g.rc == Ssb::Done {
                lemma_cp_pair(first, g.bits, default_fcc());
            }
        }
        info.first_code_type = CodeUnitKind::Fixed;
        info.first_code_unit = first.unit;
        info.first_code_caseless = first.flags & REQ_CASELESS != 0 && st.has_other_case(first.unit);
        first_set = true;
        minmin += 1;
    } else if !anchored {
        // The start-of-line scan's steps.
        let ghost ms = m.n;
        let s = st.line_top(Line::Start, dotstar, line_memo, Tracked(m));
        proof {
            assert(m.n <= ms + line_work(st.bodies, n));
            if tree(st.ir.nodes@) {
                lemma_scan_len(st.bodies, n);
                assert(m.n <= ms + line_len_work(n));
                assert(m.n <= m0 + units_len_work(n));
            }
        }
        if s? {
            // A pattern at a line start that is not anchored has a branch
            // that begins with `.*`, which gives up the start bits.
            info.first_code_type = CodeUnitKind::StartOfLine;
            startline = true;
        }
    }
    if req.is_set() {
        // The minimum length is in characters: a required code unit that
        // may continue the first character does not count.
        let other_char = match st.width {
            Width::W8 => {
                !st.utf || !first.is_set() || first.unit & 0x80 == 0 || req.unit & 0x80 == 0
            }
            Width::W16 => {
                !st.utf
                    || !first.is_set()
                    || first.unit & 0xf800 != 0xd800
                    || req.unit & 0xfc00 != 0xdc00
            }
            Width::W32 => true,
        };
        if other_char {
            minmin += 1;
        }
        if !anchored || req.flags & REQ_VARY != 0 {
            info.last_code_type = CodeUnitKind::Fixed;
            info.last_code_unit = req.unit;
            info.last_code_caseless = req.flags & REQ_CASELESS != 0 && st.has_other_case(req.unit);
        }
    }
    Ok((minmin, first_set, startline))
}

/// study(): the start bitmap of a pattern with no first code unit and no
/// start-of-line rule, or its one character or case pair as a first code
/// unit; whether the bitmap is set. Split out of [`run_parts`] for its
/// rlimit share.
fn study_bitmap(st: &Study, info: &mut Info, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<
    bool,
    CompileError,
>)
    requires
        st.wf(),
        tree(st.ir.nodes@) ==> pool_in(st.bodies, st.ir.nodes@.len() as int),
    ensures
        // PW11: for an arena in which no node has two parents, the start
        // bitmap and `bitmap_pair`, failed or not.
        tree(st.ir.nodes@) ==> final(m).n <= old(m).n + sbitmap_len_work(st.ir.nodes@.len() as int, st.cls()),
        final(info).all_options == old(info).all_options,
        st.bits_plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
        st.bits_plain() && st.fcc@ == default_fcc() ==> (r matches Ok(set) ==> ({
            let g = sb_body(st.ir.nodes@, st.ir.root);
            if g.rc == Ssb::Done && g.calls <= CALL_LIMIT && sp_pair(g.bits, default_fcc(), 0, None, None) is None {
                set && bitmap_is(final(info).first_bitmap, old(info).first_bitmap, Some(g.bits))
            } else {
                !set && final(info).first_bitmap == old(info).first_bitmap
            }
        })),
{
    let ghost g = sb_body(st.ir.nodes@, st.ir.root);
    // The start bitmap's steps (PW11, #1168).
    let ghost m0 = m.n;
    let top_bits = st.start_bits(Tracked(m));
    proof {
        // Failed or not: within `bits_work`, and for an arena in which no
        // node has two parents, within `bits_len_work`.
        let n = st.ir.nodes@.len() as int;
        assert(m.n <= m0 + bits_work(st.bodies, n, st.cls()));
        if tree(st.ir.nodes@) {
            lemma_bits_len(st.bodies, n, st.cls(), st.cls());
            assert(m.n <= m0 + bits_len_work(n, st.cls()));
        }
    }
    let top_bits = top_bits?;
    proof {
        if st.bits_plain() {
            assert(ISet::new(|x: u32| bit_set(top_bits.bits, x)) =~= g.bits);
        }
    }
    if matches!(top_bits.rc, Ssb::Done) && top_bits.calls <= CALL_LIMIT {
        match st.bitmap_pair(&top_bits.bits, Tracked(m)) {
            Some((a, b)) => {
                if info.last_code_type == CodeUnitKind::Fixed
                    && (info.last_code_unit == a || b == Some(info.last_code_unit))
                {
                    info.last_code_type = CodeUnitKind::None;
                    info.last_code_unit = 0;
                    info.last_code_caseless = false;
                }
                info.first_code_type = CodeUnitKind::Fixed;
                info.first_code_unit = a;
                info.first_code_caseless = b.is_some();
            }
            None => {
                info.first_bitmap = Some(top_bits.bits);
                return Ok(true);
            }
        }
    }
    Ok(false)
}

impl<'a> Study<'a> {
    /// The arena and the bodies are well formed.
    spec fn wf(&self) -> bool {
        &&& self.ir.wf()
        &&& self.bodies.wf()
    }

    fn kind(&self, id: NodeId) -> (r: Result<&'a NodeKind, CompileError>)
        requires
            self.wf(),
        ensures
            r matches Ok(k) ==> 0 <= id.spec_index() < self.ir.nodes@.len() && *k == self.ir.nodes@[id.spec_index() as int].kind,
            id.spec_index() < self.ir.nodes@.len() ==> r is Ok,
    {
        self.ir.get(id).map(|n: &'a Node| -> (k: &'a NodeKind) ensures *k == n.kind { &n.kind }).ok_or_else(internal)
    }

    /// One pass over the arena for the pattern-wide facts.
    fn scan(&mut self, Tracked(m): Tracked<&mut crate::compile::work::Meter>)
        requires
            self.wf(),
        ensures
            // PW11: one per node, and one per group a node names.
            old(m).n <= final(m).n <= old(m).n + old(self).ir.nodes@.len() + srefs(
                old(self).ir.nodes@,
                old(self).ir.nodes@.len() as int,
            ),
            final(self).ir == old(self).ir,
            final(self).bodies == old(self).bodies,
            final(self).same_kept(*old(self)),
    {
        let ir = self.ir;
        self.backref_map = ir.facts.scan_name_map;
        let ghost m0 = m.n;
        // (A `for node in &ir.nodes` loop.)
        let mut index = 0;
        while index < ir.nodes.len()
            invariant
                self.ir == old(self).ir,
                self.bodies == old(self).bodies,
                self.same_kept(*old(self)),
                ir == old(self).ir,
                index <= ir.nodes@.len(),
                m0 == old(m).n,
                m0 <= m.n <= m0 + index + srefs(ir.nodes@, index as int),
            decreases ir.nodes@.len() - index,
        {
            let node = &ir.nodes[index];
            proof {
                // One per node; the node's groups follow.
                m.n = m.n + 1;
                assert(srefs(ir.nodes@, index + 1) == srefs(ir.nodes@, index as int) + sref(ir.nodes@, index as int));
            }
            index += 1;
            match &node.kind {
                // A backreference records its group, and one to a
                // duplicated name every group of the name; so does a
                // condition on a duplicated name (upstream's
                // compile_find_dupname_details(), #355). A condition on one
                // group records none.
                NodeKind::Backref(groups) => self.note_backrefs(groups, Tracked(m)),
                NodeKind::Conditional(c) => {
                    // (A let chain over an or-pattern.)
                    let dup = match &c.cond {
                        Condition::Group(groups) | Condition::Recursion(groups) => {
                            if groups.len() > 1 {
                                Some(groups)
                            } else {
                                None
                            }
                        },
                        _ => None,
                    };
                    if let Some(groups) = dup {
                        self.note_backrefs(groups, Tracked(m));
                    }
                }
                NodeKind::Verb(v) if matches!(v.kind, VerbKind::Prune | VerbKind::Skip) => {
                    self.prune_or_skip = true;
                }
                NodeKind::Repeat(r) if r.max != Some(r.min) => {
                    self.vary_from = self.vary_from.min(node.span.end);
                }
                _ => {}
            }
        }
    }
}


impl<'a> Study<'a> {
    /// Puts `groups` in the backreference map.
    fn note_backrefs(&mut self, groups: &[u32], Tracked(m): Tracked<&mut crate::compile::work::Meter>)
        ensures
            // PW11: one per group.
            final(m).n == old(m).n + groups@.len(),
            final(self).ir == old(self).ir,
            final(self).bodies == old(self).bodies,
            final(self).same_kept(*old(self)),
    {
        let ghost m0 = m.n;
        // (A `for &g in groups` loop.)
        let mut i = 0;
        while i < groups.len()
            invariant
                self.ir == old(self).ir,
                self.bodies == old(self).bodies,
                self.same_kept(*old(self)),
                i <= groups@.len(),
                m0 == old(m).n,
                m.n == m0 + i,
            decreases groups@.len() - i,
        {
            proof {
                // One per group.
                m.n = m.n + 1;
            }
            let g = groups[i];
            self.backref_map |= if g < 32 { 1 << g } else { 1 };
            i += 1;
        }
    }

    /// Upstream's `req_varyopt` for an item starting at `start`.
    fn vary(&self, start: usize) -> u32
        requires
            self.wf(),
    {
        if start >= self.vary_from { REQ_VARY } else { 0 }
    }

    /// The FIRSTCASELESS/LASTCASELESS test of `pcre2_compile()` for a
    /// caseless code unit. In UTF-8 a unit from 128 is part of a longer
    /// character; in the wide libraries it is a character in UTF or UCP
    /// mode. Outside UTF and UCP every unit below 256 is looked up in the
    /// tables, `0xff` included: upstream's `< 255` drops a locale's other
    /// case of `0xff` (ABI-039).
    fn has_other_case(&self, unit: u32) -> bool
        requires
            self.wf(),
    {
        if unit < 128 || (!self.utf && !self.ucp && unit < 256) {
            self.fcc
                .get(unit as usize)
                .is_some_and(|&f| u32::from(f) != unit)
        } else if self.width == Width::W8 {
            self.ucp && !self.utf && other_case(unit).is_some_and(|o| o != unit)
        } else {
            (self.utf || self.ucp)
                && unit <= 0x10_ffff
                && other_case(unit).is_some_and(|o| o != unit)
        }
    }

    /// UTF-8: the 8-bit library in UTF mode, where a character above 127
    /// is several code units and the start bitmap holds lead bytes.
    fn utf8(&self) -> (r: bool)
        ensures
            r == (self.utf && self.width == Width::W8),
    {
        self.utf && self.width == Width::W8
    }

    /// The 16- or 32-bit library.
    fn wide(&self) -> (r: bool)
        ensures
            r == (self.width != Width::W8),
    {
        self.width != Width::W8
    }

    /// Character `c` as upstream's `mcbuffer`: its first and last code
    /// units and how many there are, as `PRIV(ord2utf)` encodes it in UTF
    /// mode. Outside UTF mode a character is one unit (the 8-bit library's
    /// characters are below 256).
    fn units(&self, c: u32) -> (r: (u32, u32, usize))
        ensures
            !self.utf ==> r.2 == 1,
            !self.utf && self.width == Width::W8 ==> r.0 == c & 0xff,
    {
        if !self.utf {
            let u = if self.wide() { c } else { c & 0xff };
            return (u, u, 1);
        }
        match self.width {
            Width::W8 => {
                let (b, len) = ord2utf(c);
                let last = b.get(len.saturating_sub(1)).copied().unwrap_or(0);
                (u32::from(b[0]), u32::from(last), len)
            }
            Width::W16 if c > 0xffff => {
                let v = c.wrapping_sub(0x1_0000);
                (0xd800 | (v >> 10), 0xdc00 | (v & 0x3ff), 2)
            }
            Width::W16 | Width::W32 => (c, c, 1),
        }
    }

    /// The start bitmap bit for code unit `u`: in the wide libraries 0xff
    /// stands for every unit from 0xff (`set_table_bit()`).
    fn unit_bit(&self, u: u32) -> (r: u32)
        ensures
            self.width == Width::W8 ==> r == u,
    {
        if self.wide() { u.min(0xff) } else { u }
    }

    /// `fcc[c]` for `c < 256`, else `c`.
    fn flip(&self, c: u32) -> (r: u32)
        requires
            self.wf(),
        ensures
            c < self.fcc@.len() ==> r == self.fcc@[c as int] as u32,
    {
        flip_in(self.fcc, c)
    }
}


impl<'a> Study<'a> {
    // ---- Items ----

    /// What a one-character item compiles to, or `None` for anything else.
    fn leaf(&self, id: NodeId) -> (r: Result<Option<Leaf<'a>>, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.leaves@.len() ==> r == Ok::<Option<Leaf<'a>>, CompileError>(self.leaves@[id.spec_index() as int]),
            r matches Ok(Some(l)) ==> id.spec_index() < self.leaves@.len() && self.leaves@[id.spec_index() as int] == Some(l),
    {
        match self.leaves.get(id.index()) {
            Some(l) => Ok(*l),
            None => Err(internal()),
        }
    }

    /// Every node's [`Leaf`], for [`Study::leaves`].
    fn all_leaves(&self, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<
        Vec<Option<Leaf<'a>>>,
        CompileError,
    >)
        requires
            self.wf(),
        ensures
            // PW11: one per node, failed or not.
            old(m).n <= final(m).n <= old(m).n + self.ir.nodes@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r matches Ok(v) ==> v@.len() == self.ir.nodes@.len(),
            // PW11: the leaves' class sizes are within the IR's.
            r matches Ok(v) ==> leaves_cost(v@) <= cls_size(self.ir.nodes@, self.ir.nodes@.len() as int),
            r matches Ok(v) ==> (!self.utf && !self.ucp ==> forall|k: int|
                0 <= k < v@.len() ==> #[trigger] leaf_ok(v@[k], self.ir.nodes@[k])),
            r matches Ok(v) ==> (!self.utf && !self.ucp && cls_facts(self.ir) && self.fcc_ok() ==> forall|k: int|
                0 <= k < v@.len() ==> #[trigger] cls_leaf(v@[k], self.ir.nodes@[k])),
    {
        let n = self.ir.nodes.len();
        let mut leaves: Vec<Option<Leaf<'a>>> = Vec::new();
        if crate::vm::verify::vec_try_reserve_exact(&mut leaves, n).is_err() {
            return Err(heap_failed());
        }
        let ghost m0 = m.n;
        // (A `for index in 0..n` loop.)
        let mut index = 0;
        while index < n
            invariant
                self.wf(),
                n == self.ir.nodes@.len(),
                index <= n,
                leaves@.len() == index,
                m0 == old(m).n,
                m.n == m0 + index,
                leaves_cost(leaves@) <= cls_size(self.ir.nodes@, index as int),
                !self.utf && !self.ucp ==> forall|k: int| 0 <= k < index ==> #[trigger] leaf_ok(leaves@[k], self.ir.nodes@[k]),
                !self.utf && !self.ucp && cls_facts(self.ir) && self.fcc_ok() ==> forall|k: int|
                    0 <= k < index ==> #[trigger] cls_leaf(leaves@[k], self.ir.nodes@[k]),
                crate::budget::spec_capacity(&leaves) >= n,
            decreases n - index,
        {
            proof {
                // One per node.
                m.n = m.n + 1;
            }
            let leaf = self.find_leaf(NodeId::new(index))?;
            let ghost pre = leaves@;
            crate::budget::push_within(&mut leaves, leaf);
            proof {
                // One more leaf, within its node's class size.
                assert(leaves@.drop_last() =~= pre);
                assert(leaves_cost(leaves@) == leaves_cost(pre) + leaf_cost(leaf));
                assert(cls_size(self.ir.nodes@, index + 1) == cls_size(self.ir.nodes@, index as int) + node_cls(
                    self.ir.nodes@[index as int],
                ));
            }
            index += 1;
        }
        Ok(leaves)
    }

    /// What a one-character item compiles to, or `None` for anything else.
    fn find_leaf(&self, id: NodeId) -> (r: Result<Option<Leaf<'a>>, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.ir.nodes@.len() ==> r is Ok,
            // PW11: within the node's class size.
            id.spec_index() < self.ir.nodes@.len() ==> (r matches Ok(l) ==> leaf_cost(l) <= node_cls(
                self.ir.nodes@[id.spec_index() as int],
            )),
            r matches Ok(l) ==> (!self.utf && !self.ucp ==> leaf_ok(l, self.ir.nodes@[id.spec_index() as int])),
            r matches Ok(l) ==> (!self.utf && !self.ucp && cls_facts(self.ir) && self.fcc_ok() ==> cls_leaf(
                l,
                self.ir.nodes@[id.spec_index() as int],
            )),
    {
        let node = self.ir.get(id).ok_or_else(internal)?;
        Ok(Some(match &node.kind {
            NodeKind::Literal(c) => {
                let caseless = node.options.compile & CASELESS != 0;
                // Without UTF, lowering drops the other cases above 255,
                // but upstream still sees the character's caseless set.
                let set = if caseless {
                    self.case_set(*c, node.options.extra)
                } else {
                    None
                };
                match set {
                    Some(members) => Leaf::CaseSet(members),
                    None => Leaf::Char { c: *c, caseless },
                }
            }
            NodeKind::CaselessLiteral(cc) => match self.case_set(cc.c, node.options.extra) {
                Some(members) => Leaf::CaseSet(members),
                None => Leaf::Char {
                    c: cc.c,
                    caseless: true,
                },
            },
            NodeKind::Class(set) => {
                let shape = self.ir.class_shape(id);
                let ghost good = !self.utf && !self.ucp && cls_facts(self.ir) && self.fcc_ok();
                proof {
                    // A class of a pattern the direct emit takes is one of
                    // ASCII characters, its shape, if any, two characters.
                    if good {
                        assert(self.ir.nodes@[id.spec_index() as int].kind == node.kind);
                        assert(ascii_set(&**set));
                        let x = id.spec_index() as int;
                        let sh = self.ir.class_shapes@;
                        assert(self.ir.shapes_sorted());
                        cg_pcre2_syntax::subset::lemma_ir_not(&self.ir.nodes@[x]);
                        let mut k: int = -1;
                        if shape is Some {
                            k = choose|k: int| 0 <= k < sh.len() && #[trigger] sh[k].1 == shape->0 && sh[k].0.spec_index() == x;
                            assert(cg_pcre2_syntax::subset::gshape(sh[k].1));
                            // `\d`'s shape is only on `\d`'s node, `[^c]`'s
                            // only on `[^c]`'s.
                            assert(cg_pcre2_syntax::subset::shape_node(self.ir.nodes@, sh[k]));
                        }
                        // `[^c]`'s node has its shape, and no other.
                        if cg_pcre2_syntax::subset::ir_not(&self.ir.nodes@[x]) {
                            let i = choose|i: int| 0 <= i < sh.len() && (#[trigger] sh[i]).0.spec_index() == x
                                && cg_pcre2_syntax::subset::not_shape(sh[i].1);
                            assert(shape is Some);
                            if k != i {
                                if k < i {
                                    assert(sh[k].0.spec_index() < sh[i].0.spec_index());
                                } else {
                                    assert(sh[i].0.spec_index() < sh[k].0.spec_index());
                                }
                            }
                            assert(shape matches Some(ClassShape::Literals { second: None, .. }));
                        }
                        if shape matches Some(ClassShape::Literals { second: None, .. }) {
                            assert(cg_pcre2_syntax::subset::not_shape(sh[k].1));
                            assert(cg_pcre2_syntax::subset::ir_not(&self.ir.nodes@[x]));
                        }
                    }
                }
                // An extended class that upstream keeps as OP_ECLASS has no
                // start bits, even when its set is empty or full (#286), nor
                // has an OP_XCLASS with property tests whose set lost them
                // (#378).
                if matches!(shape, Some(ClassShape::Eclass)) {
                    Leaf::Eclass
                } else if matches!(shape, Some(ClassShape::Folded)) && self.folded_full(set) {
                    // A plain class reduced from one with property tests
                    // that matches every character is OP_ALLANY (#357).
                    Leaf::Dot { all: true }
                } else if let Some(all) = self.full_or_empty(set) {
                    if all {
                        Leaf::Dot { all: true }
                    } else {
                        Leaf::Empty
                    }
                } else {
                    match shape {
                        Some(ClassShape::Literals { second: None, .. }) => Leaf::NotChar,
                        Some(ClassShape::Literals {
                            first,
                            second: Some(second),
                        }) => match self.case_pair(first, second, node.options.extra) {
                            Some(c) => {
                                proof {
                                    if good {
                                        let k = choose|k: int| 0 <= k < self.ir.class_shapes@.len() && #[trigger] self.ir.class_shapes@[k].1
                                            == shape->0 && self.ir.class_shapes@[k].0.spec_index() == id.spec_index();
                                        let e = self.ir.class_shapes@[k];
                                        assert(cg_pcre2_syntax::subset::pair_shape(e.1));
                                        assert(cg_pcre2_syntax::subset::cls_char(first));
                                        assert(c < 0x80);
                                        assert(self.fcc@[c as int] == c_flip(c as int) as u8);
                                        assert(cg_pcre2_syntax::subset::case_partners(first, second));
                                        assert(cg_pcre2_syntax::subset::partner_shape(e.1));
                                        assert(cg_pcre2_syntax::subset::shape_node(self.ir.nodes@, e));
                                    }
                                }
                                Leaf::Char { c, caseless: true }
                            },
                            None => Leaf::Class(set, None),
                        },
                        Some(ClassShape::Type(t)) if set.props.is_empty() => {
                            Leaf::Class(set, escape(t))
                        }
                        _ => Leaf::Class(set, None),
                    }
                }
            }
            NodeKind::Property(p) => match p.prop {
                cg_pcre2_unicode::Property::Any if p.negated => Leaf::Empty,
                cg_pcre2_unicode::Property::Any => Leaf::Dot { all: true },
                _ => Leaf::Prop,
            },
            NodeKind::AnyChar => Leaf::Dot { all: true },
            NodeKind::AnyNotNewline => Leaf::Dot { all: false },
            // The 32-bit library compiles `\C` to OP_ALLANY even in UTF mode.
            NodeKind::AnyCodeUnit if self.utf && self.width != Width::W32 => Leaf::AnyByte,
            NodeKind::AnyCodeUnit => Leaf::Dot { all: true },
            NodeKind::AnyNewline => Leaf::AnyNl,
            NodeKind::ExtendedGrapheme => Leaf::Extuni,
            _ => return Ok(None),
        }))
    }
}


/// compile_branch(): a positive class of exactly two characters, `c`
/// then `d2` as written, that are case partners is `c` matched
/// caselessly (`OP_CHARI`). `extra` is the extra options where the class
/// is written, as `(?r)` changes `CASELESS_RESTRICT` (#285); `flip_c` is
/// the tables' other case of `c` (`c` itself above 255). The study and the
/// compiler (`InPlace`, #430) share it.
pub(crate) fn case_pair(c: u32, d2: u32, extra: u32, utf: bool, ucp: bool, flip_c: u32) -> (r: Option<u32>)
    ensures
        c <= 127 && (d2 != flip_c || c == flip_c) ==> r is None,
        // An ASCII pair with no caseless set and no Turkish `I`: the first
        // character, matched caselessly.
        c <= 127 && cg_pcre2_unicode::case::spec_caseless_set(c) is None && c != 0x69 && c != 0x49 && d2 == flip_c && c
            != flip_c ==> r == Some(c),
        r matches Some(x) ==> x == c,
        r is Some && !utf && !ucp ==> d2 == flip_c && c != flip_c,
{
    let restrict = extra & EXTRA_CASELESS_RESTRICT != 0;
    let turkish = extra & (EXTRA_TURKISH_CASING | EXTRA_CASELESS_RESTRICT) == EXTRA_TURKISH_CASING;
    if !(caseless_set(c).is_none() || (restrict && c < 128 && d2 < 128))
        || (turkish && is_turkish_i(c))
    {
        return None;
    }
    let d = if (utf || ucp) && c > 127 {
        other_case(c).unwrap_or(c)
    } else {
        flip_c
    };
    (c != d && d2 == d).then_some(c)
}

/// compile_branch(): in UTF or UCP mode, a caseless character with
/// more than one other case (or a Turkish I) is a `PT_CLIST` property
/// test of its caseless set. `CASELESS_RESTRICT` ignores a set with an
/// ASCII member. `extra` is the extra options where `c` is written
/// (`(?r)` changes `CASELESS_RESTRICT`). The study and the compiler
/// (`InPlace` and repeated caseless characters, #430) share it.
pub(crate) fn case_set(c: u32, extra: u32, utf: bool, ucp: bool) -> (r: Option<&'static [u32]>)
    ensures
        !(utf || ucp) ==> r is None,
        // PW11: a caseless set has at most four members.
        r matches Some(s) ==> s@.len() <= 4,
{
    if !(utf || ucp) {
        return None;
    }
    let restrict = extra & EXTRA_CASELESS_RESTRICT != 0;
    if !restrict && extra & EXTRA_TURKISH_CASING != 0 && is_turkish_i(c) {
        let s: &'static [u32] = if c == 0x69 || c == 0x130 {
            &[0x69, 0x130]
        } else {
            &[0x49, 0x131]
        };
        assert(s@.len() == 2);
        return Some(s);
    }
    // (A `filter` of the set: none with an ASCII first member under
    // CASELESS_RESTRICT.)
    match caseless_set(c) {
        Some(set) => if restrict && !set.is_empty() && set[0] < 128 {
            None
        } else {
            Some(set)
        },
        None => None,
    }
}

impl<'a> Study<'a> {
    /// [`case_pair`] with this pattern's modes and tables.
    fn case_pair(&self, c: u32, d2: u32, extra: u32) -> (r: Option<u32>)
        requires
            self.wf(),
        ensures
            r matches Some(x) ==> x == c,
            r is Some && !self.utf && !self.ucp && c < 256 && c < self.fcc@.len() ==> d2 == self.fcc@[c as int] as u32
                && c != self.fcc@[c as int] as u32,
    {
        case_pair_in(self.fcc, c, d2, extra, self.utf, self.ucp)
    }

    /// [`case_set`] with this pattern's modes.
    fn case_set(&self, c: u32, extra: u32) -> (r: Option<&'static [u32]>)
        requires
            self.wf(),
        ensures
            !(self.utf || self.ucp) ==> r is None,
            r matches Some(s) ==> s@.len() <= 4,
    {
        case_set(c, extra, self.utf, self.ucp)
    }

    /// compile_class_not_nested(): a class without property tests that
    /// matches every character is `OP_ALLANY` (`Some(true)`), and one that
    /// matches none is an empty bitmap (`Some(false)`).
    fn full_or_empty(&self, set: &ClassSet) -> (r: Option<bool>)
        requires
            self.wf(),
        ensures
            ascii_set(set) ==> r is None,
    {
        if !set.props.is_empty() {
            return None;
        }
        let max = max_char_for(self.utf, self.width);
        // No range, or one from 0 to the top (a slice-pattern match).
        let ranges = set.ranges.as_slice();
        let all = match (ranges.len(), ranges.first()) {
            (0, _) => false,
            (1, Some(&(0, hi))) if hi >= max => true,
            _ => return None,
        };
        Some(all != set.negated)
    }

    /// compile_class_not_nested(): a [`ClassShape::Folded`] class with
    /// property tests is a plain bitmap class, which is `OP_ALLANY` when
    /// its bitmap is full and it matches every character above 255 (the
    /// ranges hold all of them and the set is not negated).
    fn folded_full(&self, set: &ClassSet) -> bool {
        if set.props.is_empty() {
            return false;
        }
        if self.utf || self.wide() {
            let max = max_char_for(self.utf, self.width);
            let covered = covers_from_256(&set.ranges, max);
            if !covered || set.negated {
                return false;
            }
        }
        // (An `iter().all(..)` over the four words.)
        let words = set.bitmap_below_256();
        let mut k: usize = 0;
        while k < 4
            decreases 4 - k,
        {
            if words[k] != u64::MAX {
                return false;
            }
            k += 1;
        }
        true
    }

    /// Whether a class without property tests matches some character
    /// above 255 (in the wide libraries an `OP_NCLASS` or `OP_XCLASS`).
    fn matches_above_255(&self, set: &ClassSet, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: bool)
        ensures
            // PW11: one round per range at most.
            old(m).n <= final(m).n <= old(m).n + set.ranges@.len(),
    {
        if set.negated {
            let max = max_char_for(self.utf, self.width);
            max > 0xff && !covers_from_256_counted(&set.ranges, max, Tracked(m))
        } else {
            // (An `iter().any(..)`.)
            let mut k: usize = 0;
            while k < set.ranges.len()
                invariant
                    k <= set.ranges@.len(),
                    m.n == old(m).n + k,
                decreases set.ranges@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                if set.ranges[k].1 > 0xff {
                    return true;
                }
                k += 1;
            }
            false
        }
    }
}

/// Every range of `ranges` starts above 255 (an
/// `iter().all(|r| r.0 > 0xff)`).
fn all_above_255(ranges: &[(u32, u32)], Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: bool)
    ensures
        // PW11: one round per range at most.
        old(m).n <= final(m).n <= old(m).n + ranges@.len(),
{
    let mut k: usize = 0;
    while k < ranges.len()
        invariant
            k <= ranges@.len(),
            m.n == old(m).n + k,
        decreases ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if ranges[k].0 <= 0xff {
            return false;
        }
        k += 1;
    }
    true
}

/// Some range of `ranges` holds every character from 256 to `max` (an
/// `iter().any(|&(lo, hi)| lo <= 0x100 && hi >= max)`).
pub(crate) fn covers_from_256(ranges: &[(u32, u32)], max: u32) -> (r: bool)
    ensures
        r ==> exists|k: int| 0 <= k < ranges@.len() && ranges@[k].0 <= 0x100 && ranges@[k].1 >= max,
{
    let tracked mut m = crate::compile::work::Meter { n: 0 };
    covers_from_256_counted(ranges, max, Tracked(&mut m))
}

/// [`covers_from_256`], its rounds counted (PW7, #1168): one per range.
pub(crate) fn covers_from_256_counted(
    ranges: &[(u32, u32)],
    max: u32,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: bool)
    ensures
        r ==> exists|k: int| 0 <= k < ranges@.len() && ranges@[k].0 <= 0x100 && ranges@[k].1 >= max,
        old(m).n <= final(m).n <= old(m).n + ranges@.len(),
{
    let mut k: usize = 0;
    while k < ranges.len()
        invariant
            k <= ranges@.len(),
            m.n == old(m).n + k,
        decreases ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let (lo, hi) = ranges[k];
        if lo <= 0x100 && hi >= max {
            return true;
        }
        k += 1;
    }
    false
}

impl<'a> Study<'a> {
    /// `[]` or `[^]` as written (upstream's `META_CLASS_EMPTY` and
    /// `META_CLASS_EMPTY_NOT`), which, unlike other classes, leave the
    /// required code unit to restore after a zero repeat alone. A class
    /// whose items match nothing, such as `[\P{Any}]` without UTF, does
    /// not (#329).
    fn is_empty_literal_class(&self, id: NodeId) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.ir.nodes@.len() ==> r is Ok,
    {
        Ok(match self.kind(id)? {
            NodeKind::Class(_) => self.ir.class_shape(id) == Some(ClassShape::Empty),
            _ => false,
        })
    }

    /// A single-character item or backreference repeated `{0}`, which
    /// upstream leaves out of the compiled code (a group gets
    /// `OP_SKIPZERO` instead).
    fn is_omitted(&self, id: NodeId) -> Result<bool, CompileError>
        requires
            self.wf(),
    {
        Ok(match self.kind(id)? {
            NodeKind::Repeat(r) if r.max == Some(0) => {
                self.leaf(r.child)?.is_some() || matches!(self.kind(r.child)?, NodeKind::Backref(_))
            }
            _ => false,
        })
    }

    /// Whether `id` is a `(?!)` that upstream compiles to `OP_FAIL`: a
    /// negative lookahead whose body is empty in upstream's parsed pattern
    /// (`Lookaround::empty_body`). A body of only option settings that
    /// change an option, `(?!(?i))`, lowers to `Empty` here too, but
    /// upstream compiles it as a real OP_ASSERT_NOT group, which the study
    /// skips (#2487).
    fn is_fail_assert(&self, id: NodeId) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.ir.nodes@.len() && !(self.ir.nodes@[id.spec_index() as int].kind is Lookaround) ==> r
                == Ok::<bool, CompileError>(false),
    {
        // (A let chain.)
        if let NodeKind::Lookaround(l) = self.kind(id)? {
            if l.direction == LookDirection::Ahead && l.negated && l.empty_body {
                return Ok(matches!(self.kind(l.child)?, NodeKind::Empty));
            }
        }
        Ok(false)
    }

    /// Whether repeat `r` is, in upstream's bytecode, only copies of a
    /// lookbehind or a negative lookahead, which first_significant_code()
    /// skips: a minimum of at least one equal to the maximum, not
    /// possessive. compile_branch() ignores `{1}` and copies the assertion
    /// `n` times for `{n}`, with no OP_BRAZERO; a possessive repeat is
    /// wrapped in OP_ONCE. A quantified `(?!)` is a real OP_ASSERT_NOT
    /// there, not OP_FAIL (#2486).
    fn assert_copies(&self, r: &Repeat) -> (o: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            r.child.spec_index() < self.ir.nodes@.len() && !(self.ir.nodes@[r.child.spec_index() as int].kind is Lookaround)
                ==> o == Ok::<bool, CompileError>(false),
    {
        let exact = match r.max {
            Some(m) => m == r.min,
            None => false,
        };
        if r.min == 0 || !exact || r.greed == Greed::Possessive {
            return Ok(false);
        }
        Ok(match self.kind(r.child)? {
            NodeKind::Lookaround(l) => l.direction == LookDirection::Behind || l.negated,
            _ => false,
        })
    }

    /// The body of a group-like node, or `None`.
    fn body(&self, id: NodeId) -> (r: Result<Option<Body>, CompileError>)
        requires
            self.wf(),
        ensures
            r matches Ok(Some(b)) ==> body_bound(b) <= id.spec_index(),
            id.spec_index() < self.ir.nodes@.len() ==> r == Ok::<Option<Body>, CompileError>(sbody(self.ir.nodes@, id.spec_index() as int)),
    {
        body_of(self.ir, id)
    }

    /// The study of a pattern the direct emit takes (verus/theorems/DE1.md,
    /// the start bitmap): a [`plain_ir`] outside UTF and UCP in the 8-bit
    /// library, every node's leaf read ([`leaf_ok`]) and every body listed
    /// ([`Bodies::vals`], [`Bodies::listed`]).
    spec fn plain(&self) -> bool {
        &&& self.wf()
        &&& plain_ir(self.ir)
        &&& !self.utf && !self.ucp && self.width == Width::W8
        &&& self.leaves@.len() == self.ir.nodes@.len()
        &&& forall|k: int| 0 <= k < self.ir.nodes@.len() ==> #[trigger] leaf_ok(self.leaves@[k], self.ir.nodes@[k])
        &&& self.bodies.vals(self.ir.nodes@)
        &&& self.bodies.listed(self.ir)
    }

    /// The default tables' case flips (C locale).
    spec fn fcc_ok(&self) -> bool {
        &&& self.fcc@.len() == 256
        &&& forall|c: int| 0 <= c < 256 ==> #[trigger] self.fcc@[c] == c_flip(c) as u8
    }

    /// The default tables' class bitmaps (C locale).
    spec fn cbits_ok(&self) -> bool {
        &&& self.cbits@.len() == CBITS_LENGTH
        &&& forall|j: int| 0 <= j < CBITS_LENGTH ==> #[trigger] self.cbits@[j] == crate::tables::default_block()[CBITS_OFFSET + j]
    }

    /// [`Study::plain`] for the start bits: the default tables, and the
    /// classes and their leaves of [`cls_facts`].
    spec fn bits_plain(&self) -> bool {
        &&& self.plain()
        &&& self.fcc_ok()
        &&& self.cbits_ok()
        &&& cls_facts(self.ir)
        &&& forall|k: int| 0 <= k < self.ir.nodes@.len() ==> #[trigger] cls_leaf(self.leaves@[k], self.ir.nodes@[k])
    }

    /// PW11: the leaves' class sizes ([`leaves_cost`]), the start bitmap's
    /// class-size term.
    spec fn cls(&self) -> int {
        leaves_cost(self.leaves@) as int
    }

    /// The fields [`Study::plain`] reads are `o`'s.
    spec fn same_kept(&self, o: Self) -> bool {
        &&& self.ir == o.ir
        &&& self.bodies == o.bodies
        &&& self.utf == o.utf
        &&& self.ucp == o.ucp
        &&& self.width == o.width
        &&& self.leaves == o.leaves
        &&& self.fcc == o.fcc
        &&& self.cbits == o.cbits
    }

    /// `body` is a built plain body whose branches' items are listed
    /// items below `p`, every body node below `p` having its facts.
    spec fn body_ok(&self, body: Body, p: int) -> bool {
        &&& self.plain()
        &&& self.facts_below(p)
        &&& p <= self.ir.nodes@.len()
        &&& body is Plain
        &&& body->Plain_0.spec_index() < self.ir.nodes@.len()
        &&& self.bodies.plain@[body->Plain_0.spec_index() as int].start != u32::MAX
        &&& forall|i: int, j: int|
            0 <= i < sbranches(self.ir.nodes@, body->Plain_0).len() && 0 <= j < sbranches(self.ir.nodes@, body->Plain_0)[i].len()
                ==> flat_item(self.ir.nodes@, #[trigger] sbranches(self.ir.nodes@, body->Plain_0)[i][j], p)
    }

    /// Every body node below `p` has its compile facts.
    spec fn facts_below(&self, p: int) -> bool {
        &&& self.facts@.len() == self.ir.nodes@.len()
        &&& forall|k: int|
            0 <= k < p && k < self.ir.nodes@.len() && (#[trigger] sbody(self.ir.nodes@, k)) is Some ==> self.facts@[k] is Some
    }

    /// Every body node below `p` has compile facts that agree with its
    /// body's start bits ([`gf_ok`]).
    spec fn facts_ok(&self, p: int) -> bool {
        facts_okv(self.ir.nodes@, self.facts@, p)
    }

    /// A find_minlength() frame reads its branches from this study.
    spec fn view_ok(&self, f: Frame) -> bool {
        &&& self.bodies.list_ok(f.branches)
        &&& f.bview@ == bview_of(self.bodies, f.branches)
        &&& f.branches.spec_len() == f.bview@.len()
    }

    /// For node `index` whose body is `body`: the earlier node whose own
    /// body is the same, a sequence or alternation inside a group. A pass
    /// that depends only on the body copies that node's answer.
    fn shared(&self, index: usize, body: Body) -> (r: Result<Option<usize>, CompileError>)
        requires
            self.wf(),
        ensures
            r matches Ok(Some(c)) ==> c < index,
            r matches Ok(Some(c)) ==> c < self.ir.nodes@.len() && (self.ir.nodes@[c as int].kind is Alternation
                || self.ir.nodes@[c as int].kind is Concat),
            r matches Ok(Some(c)) ==> body matches Body::Plain(x) && x.spec_index() == c,
            index <= self.ir.nodes@.len() ==> r is Ok,
    {
        let c = match body {
            Body::Plain(c) => c.index(),
            Body::Cond(_) => return Ok(None),
        };
        if c >= index {
            return Ok(None);
        }
        Ok(match self.kind(NodeId::new(c))? {
            NodeKind::Alternation(_) | NodeKind::Concat(_) => Some(c),
            _ => None,
        })
    }

    /// The branches of a body, as item lists ([`Bodies`]). For a
    /// conditional group, the condition's callout and assertion lead the
    /// first branch.
    fn branches(&self, body: Body) -> (r: Result<List, CompileError>)
        requires
            self.wf(),
        ensures
            r matches Ok(l) ==> self.bodies.list_ok(l),
            r matches Ok(l) ==> l.bound@ == body_bound(body),
            r matches Ok(l) ==> l.spec_len() == bview_of(self.bodies, l).len(),
            self.plain() && body is Plain && body->Plain_0.spec_index() < self.ir.nodes@.len()
                && self.bodies.plain@[body->Plain_0.spec_index() as int].start != u32::MAX ==> (r matches Ok(l)
                && bview_of(self.bodies, l) == sbranches(self.ir.nodes@, body->Plain_0)),
    {
        proof {
            if let Body::Plain(x) = body {
                NodeId::lemma_index_max(x);
                NodeId::lemma_index(x, x.spec_index() as usize);
            }
        }
        self.bodies.list(body).ok_or_else(internal)
    }

    /// Branch `i` of `list`.
    fn branch(&self, list: List, i: usize) -> (r: Result<&[NodeId], CompileError>)
        requires
            self.bodies.list_ok(list),
        ensures
            r matches Ok(s) ==> forall|j: int| 0 <= j < s@.len() ==> (#[trigger] s@[j]).spec_index() <= list.bound@,
            r matches Ok(s) ==> i < bview_of(self.bodies, list).len() && s@ == bview_of(self.bodies, list)[i as int],
            r matches Ok(s) ==> s@.len() <= self.bodies.items@.len(),
            i < list.spec_len() ==> r is Ok,
    {
        self.bodies.branch(list, i).ok_or_else(internal)
    }

    /// The recursion `(?R)` or `(?n)` that non-capturing group node `id`
    /// holds and nothing else, or `None`: upstream's `OP_BRA` whose only
    /// item is an `OP_RECURSE`, which find_minlength() (pcre2_study.c,
    /// its `once_fudge`) measures at the level of the branch around the
    /// group (#2434). A `{1}` that is not possessive compiles to nothing.
    fn lone_recurse(&self, id: NodeId) -> (r: Result<Option<NodeId>, CompileError>)
        requires
            self.wf(),
    {
        if !matches!(self.kind(id)?, NodeKind::Group(_)) {
            return Ok(None);
        }
        let body = match self.body(id)? {
            Some(b) => b,
            None => return Ok(None),
        };
        let list = self.branches(body)?;
        if list.len() != 1 {
            return Ok(None);
        }
        let items = self.branch(list, 0)?;
        if items.len() != 1 {
            return Ok(None);
        }
        let item = items[0];
        let inner = match self.kind(item)? {
            NodeKind::Repeat(r) if r.min == 1 && r.max == Some(1) && r.greed != Greed::Possessive => r.child,
            _ => item,
        };
        Ok(
            match self.kind(inner)? {
                NodeKind::Recurse(_) => Some(inner),
                _ => None,
            },
        )
    }

    /// A conditional group that is never obeyed inline: `(?(DEFINE)` or a
    /// false version test, with one branch (upstream's `OP_FALSE` with no
    /// alternative).
    fn is_false_cond(&self, id: NodeId) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.ir.nodes@.len() && !(self.ir.nodes@[id.spec_index() as int].kind is Conditional) ==> r
                == Ok::<bool, CompileError>(false),
    {
        Ok(match self.kind(id)? {
            NodeKind::Conditional(c) => {
                c.no.is_none() && matches!(c.cond, Condition::Define | Condition::Version(false))
            }
            _ => false,
        })
    }

    fn group_facts(&self, id: NodeId) -> (r: Result<GroupFacts, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.facts@.len() && self.facts@[id.spec_index() as int] is Some ==> r == Ok::<
                GroupFacts,
                CompileError,
            >(self.facts@[id.spec_index() as int]->0),
    {
        // (A `.copied().flatten().ok_or_else(..)`.)
        match self.facts.get(id.index()) {
            Some(Some(f)) => Ok(*f),
            _ => Err(internal()),
        }
    }

    // ---- Compile facts (compile_branch, compile_regex) ----

    /// The compile facts of node `i`, whose body is `body`: an earlier
    /// node's with the same body, or its own.
    fn facts_entry(&self, i: usize, body: Body, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<
        GroupFacts,
        CompileError,
    >)
        requires
            self.wf(),
        ensures
            // PW11: one `regex_facts` at most.
            final(m).n <= old(m).n + regex_work(self.bodies),
            final(m).n >= old(m).n,
            self.plain() && self.facts_below(i as int) && i < self.ir.nodes@.len() && sbody(self.ir.nodes@, i as int) == Some(body)
                ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            self.bits_plain() && self.facts_below(i as int) && self.facts_ok(i as int) && i < self.ir.nodes@.len() && sbody(
                self.ir.nodes@,
                i as int,
            ) == Some(body) ==> (r matches Ok(f) ==> gf_ok(f.first, sb_body(self.ir.nodes@, body->Plain_0))),
    {
        let ghost good = self.plain() && self.facts_below(i as int) && i < self.ir.nodes@.len() && sbody(self.ir.nodes@, i as int)
            == Some(body);
        proof {
            if good {
                assert(plain_node(self.ir.nodes@, i as int));
            }
            lemma_regex_step(self.bodies, 0);
        }
        match self.shared(i, body)? {
            Some(c) => {
                proof {
                    if good {
                        assert(sbody(self.ir.nodes@, c as int) is Some);
                        assert(self.facts@[c as int] is Some);
                        assert(sbody(self.ir.nodes@, c as int) == Some(Body::Plain(NodeId::spec_new(c))));
                        NodeId::lemma_index(body->Plain_0, c);
                    }
                }
                match self.facts.get(c) {
                    Some(Some(f)) => Ok(*f),
                    _ => Err(internal()),
                }
            },
            None => {
                proof {
                    if good {
                        if let Body::Plain(x) = body {
                            lemma_body_items(self.ir.nodes@, i as int, x);
                            assert(self.bodies.listed(self.ir));
                            assert(self.bodies.plain@[x.spec_index() as int].start != u32::MAX);
                        }
                    }
                }
                self.regex_facts(body, Ghost(i as int), Tracked(m))
            },
        }
    }

    #[verifier::spinoff_prover]
    fn compile_facts(&mut self, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<(), CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: within `facts_work`, failed or not, and at least the
            // table and one per node when it succeeds.
            final(m).n <= old(m).n + facts_work(old(self).bodies, old(self).ir.nodes@.len() as int),
            r is Ok ==> final(m).n >= old(m).n + 2 * old(self).ir.nodes@.len(),
            final(self).ir == old(self).ir,
            final(self).bodies == old(self).bodies,
            old(self).plain() ==> final(self).plain(),
            old(self).plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            old(self).plain() && r is Ok ==> final(self).facts_below(final(self).ir.nodes@.len() as int),
            final(self).same_kept(*old(self)),
            old(self).bits_plain() ==> final(self).bits_plain(),
            old(self).bits_plain() && r is Ok ==> final(self).facts_ok(final(self).ir.nodes@.len() as int),
    {
        let n = self.ir.nodes.len();
        let ghost m0 = m.n;
        proof {
            // The table's entries, before it is reserved.
            m.n = m.n + n as nat;
            lemma_facts_step(self.bodies, n as int, 0);
        }
        self.facts = filled(n, None)?;
        // (A `for index in 0..n` loop.)
        let mut index = 0;
        while index < n
            invariant
                self.wf(),
                m0 == old(m).n,
                m0 + n + index <= m.n <= m0 + facts_upto(self.bodies, n as int, index as int),
                self.ir == old(self).ir,
                self.bodies == old(self).bodies,
                n == self.ir.nodes@.len(),
                index <= n,
                self.facts@.len() == n,
                old(self).plain() ==> self.plain(),
                self.plain() ==> self.facts_below(index as int),
                self.same_kept(*old(self)),
                old(self).bits_plain() ==> self.bits_plain(),
                self.bits_plain() ==> self.facts_ok(index as int),
            decreases n - index,
        {
            proof {
                // One per node, and its body's `regex_facts`.
                m.n = m.n + 1;
                lemma_facts_step(self.bodies, n as int, index as int);
                lemma_facts_step(self.bodies, n as int, index + 1);
            }
            self.fact_at(index, Tracked(m))?;
            index += 1;
        }
        proof {
            lemma_facts_step(self.bodies, n as int, n as int);
        }
        Ok(())
    }

    /// Node `index`'s compile facts, when it has a body: one round of
    /// [`Study::compile_facts`]' pass, split out of it for its rlimit
    /// share (PW11).
    #[verifier::spinoff_prover]
    fn fact_at(&mut self, index: usize, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<
        (),
        CompileError,
    >)
        requires
            old(self).wf(),
            index < old(self).ir.nodes@.len(),
            old(self).facts@.len() == old(self).ir.nodes@.len(),
            old(self).plain() ==> old(self).facts_below(index as int),
            old(self).bits_plain() ==> old(self).facts_ok(index as int),
        ensures
            // PW11: at most its body's `regex_facts`.
            old(m).n <= final(m).n <= old(m).n + regex_work(old(self).bodies),
            final(self).wf(),
            final(self).ir == old(self).ir,
            final(self).bodies == old(self).bodies,
            final(self).facts@.len() == old(self).facts@.len(),
            final(self).same_kept(*old(self)),
            old(self).plain() ==> final(self).plain(),
            old(self).plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            old(self).plain() && r is Ok ==> final(self).facts_below(index + 1),
            old(self).bits_plain() ==> final(self).bits_plain(),
            old(self).bits_plain() && r is Ok ==> final(self).facts_ok(index + 1),
    {
        let id = NodeId::new(index);
        proof {
            if old(self).plain() {
                assert(plain_node(self.ir.nodes@, index as int));
            }
            lemma_regex_step(self.bodies, 0);
        }
        if let Some(body) = self.body(id)? {
            let f = self.facts_entry(index, body, Tracked(m))?;
            let ghost pre = self.facts@;
            if let Some(slot) = self.facts.get_mut(index) {
                *slot = Some(f);
            }
            proof {
                if old(self).plain() {
                    assert(self.facts@ == pre.update(index as int, Some(f)));
                }
                if old(self).bits_plain() {
                    let x = body->Plain_0;
                    assert(gf_ok(f.first, sb_body(self.ir.nodes@, x)));
                    lemma_facts_next(self.ir.nodes@, pre, index as int, f);
                }
            }
        }
        Ok(())
    }

    fn top_facts(&self, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<GroupFacts, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: one `regex_facts`.
            old(m).n + 1 <= final(m).n <= old(m).n + regex_work(self.bodies),
            self.plain() && self.facts_below(self.ir.nodes@.len() as int) ==> r is Ok,
            self.plain() && self.facts_below(self.ir.nodes@.len() as int) && lead_lit(self.ir) ==> r->Ok_0.first.is_set(),
            self.bits_plain() && self.facts_below(self.ir.nodes@.len() as int) && self.facts_ok(self.ir.nodes@.len() as int) ==> gf_ok(
                r->Ok_0.first,
                sb_body(self.ir.nodes@, self.ir.root),
            ),
    {
        proof {
            if self.plain() {
                lemma_sbranches_items(self.ir.nodes@, self.ir.root);
            }
        }
        self.regex_facts(Body::Plain(self.ir.root), Ghost(self.ir.nodes@.len() as int), Tracked(m))
    }

    /// compile_regex(): merges the branches' first and required code units.
    /// (`p` bounds the branches' items, for the proof.)
    fn regex_facts(&self, body: Body, Ghost(p): Ghost<int>, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<
        GroupFacts,
        CompileError,
    >)
        requires
            self.wf(),
        ensures
            // PW11: one, and per branch at most `branch_work`.
            old(m).n + 1 <= final(m).n <= old(m).n + regex_work(self.bodies),
            self.body_ok(body, p) ==> ({
                &&& r is Ok
                &&& sbranches(self.ir.nodes@, body->Plain_0).len() == 1 && lit_first(
                    self.ir.nodes@,
                    sbranches(self.ir.nodes@, body->Plain_0)[0],
                ) ==> r->Ok_0.first.is_set()
            }),
            self.body_ok(body, p) && self.bits_plain() && self.facts_ok(p) ==> gf_ok(r->Ok_0.first, sb_body(self.ir.nodes@, body->Plain_0)),
    {
        let ghost good = self.body_ok(body, p);
        let ghost bgood = good && self.bits_plain() && self.facts_ok(p);
        let ghost bs = match body {
            Body::Plain(x) => sbranches(self.ir.nodes@, x),
            Body::Cond(_) => Seq::empty(),
        };
        let ghost kx = body->Plain_0.spec_index() as int;
        proof {
            if bgood {
                lemma_items_ok(self.ir.nodes@, body->Plain_0, p);
                let x = body->Plain_0;
                assert(plain_node(self.ir.nodes@, kx));
                assert(bs.len() > 0) by {
                    if self.ir.nodes@[kx].kind is Alternation {
                        assert(cls_facts(self.ir));
                    }
                }
            }
        }
        let ghost mut fs: Seq<Cu> = Seq::empty();
        let mut first = Cu::UNSET;
        let mut req = Cu::UNSET;
        let mut ret = 1;
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            lemma_regex_step(self.bodies, 0);
        }
        // (A `for i in 0..list.len()` loop.)
        let list = self.branches(body)?;
        let n = list.len();
        proof {
            assert(n <= self.bodies.branches@.len());
        }
        let mut i = 0;
        while i < n
            invariant
                self.wf(),
                i <= n,
                n == list.spec_len(),
                n <= self.bodies.branches@.len(),
                m0 == old(m).n,
                m0 + 1 + i <= m.n <= m0 + regex_upto(self.bodies, i as int),
                self.bodies.list_ok(list),
                good ==> bview_of(self.bodies, list) == bs,
                good ==> forall|a: int, j: int| 0 <= a < bs.len() && 0 <= j < bs[a].len() ==> flat_item(
                    self.ir.nodes@,
                    #[trigger] bs[a][j],
                    p,
                ),
                good && n == 1 && lit_first(self.ir.nodes@, bs[0]) && i == 1 ==> first.is_set(),
                bgood ==> self.bits_plain() && self.facts_ok(p) && self.facts_below(p) && items_ok(self.ir.nodes@, body->Plain_0, p),
                bgood ==> fs.len() == i && bs.len() == n,
                bgood ==> forall|j: int, o: Sb|
                    0 <= j < i ==> #[trigger] br_rel(fs[j], o, sb_items(self.ir.nodes@, kx, bs[j], 0, o)),
                bgood && i == 0 ==> first.flags == REQ_UNSET,
                bgood && first.flags == REQ_UNSET ==> forall|j: int| 0 <= j < i ==> (#[trigger] fs[j]).flags == REQ_UNSET,
                bgood && first.is_set() ==> forall|j: int| 0 <= j < i ==> #[trigger] fs[j] == first,
            decreases n - i,
        {
            proof {
                lemma_regex_step(self.bodies, i as int);
            }
            let items = self.branch(list, i)?;
            let ghost ii = i as int;
            i += 1;
            proof {
                lemma_regex_step(self.bodies, i as int);
                if good {
                    assert(items@ == bs[ii]);
                    assert forall|j: int| 0 <= j < items@.len() implies flat_item(self.ir.nodes@, #[trigger] items@[j], p) by {
                        assert(items@[j] == bs[ii][j]);
                    }
                }
                if bgood {
                    assert forall|j: int| 0 <= j < items@.len() implies {
                        &&& flat_item(self.ir.nodes@, #[trigger] items@[j], p)
                        &&& items@[j].spec_index() <= kx
                        &&& (self.ir.nodes@[items@[j].spec_index() as int].kind is Alternation ==> items@[j].spec_index() < kx)
                    } by {
                        assert(items@[j] == bs[ii][j]);
                    }
                }
            }
            let b = self.branch_facts(items, Ghost(p), Ghost(kx), Tracked(m))?;
            proof {
                if bgood {
                    let fs0 = fs;
                    fs = fs.push(b.first);
                    assert forall|j: int, o: Sb| 0 <= j < i implies #[trigger] br_rel(fs[j], o, sb_items(self.ir.nodes@, kx, bs[j], 0, o)) by {
                        if j < ii {
                            assert(fs[j] == fs0[j]);
                        } else {
                            assert(bs[j] == items@);
                        }
                    }
                }
            }
            if b.ret < 0 {
                ret = -1;
            }
            if i == 1 {
                first = b.first;
                req = b.req;
                continue;
            }
            let mut breq = b.req;
            // (A `!=` of the two.)
            if first.unit != b.first.unit || first.flags != b.first.flags {
                if first.is_set() && !req.is_set() {
                    req = first;
                }
                first = first.none();
            }
            if !first.is_set() && b.first.is_set() && !breq.is_set() {
                breq = b.first;
            }
            if (req.flags & !REQ_VARY) != (breq.flags & !REQ_VARY) || req.unit != breq.unit {
                req = req.none();
            } else {
                req = Cu {
                    unit: breq.unit,
                    flags: req.flags | breq.flags,
                };
            }
        }
        proof {
            lemma_regex_step(self.bodies, i as int);
            if bgood {
                let x = body->Plain_0;
                assert(sb_body(self.ir.nodes@, x) == sb_brs(self.ir.nodes@, kx, bs, 0, sb_init()));
                if first.flags == REQ_UNSET {
                    lemma_brs_unset(self.ir.nodes@, kx, bs, fs, 0, sb_init());
                } else if first.is_set() {
                    assert forall|j: int, o: Sb| 0 <= j < bs.len() implies #[trigger] br_rel(first, o, sb_items(self.ir.nodes@, kx, bs[j], 0, o)) by {
                        assert(br_rel(fs[j], o, sb_items(self.ir.nodes@, kx, bs[j], 0, o)));
                    }
                    lemma_brs_set(self.ir.nodes@, kx, bs, first, 0, sb_init());
                    assert(br_rel(first, sb_init(), sb_items(self.ir.nodes@, kx, bs[0], 0, sb_init())));
                }
            }
        }
        Ok(GroupFacts { first, req, ret })
    }

    /// compile_branch() over one branch's items.
    fn branch_facts(
        &self,
        items: &[NodeId],
        Ghost(p): Ghost<int>,
        Ghost(kb): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<GroupFacts, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: one, and per item at most `item_work(0)`, 66; at
            // least one per item when it succeeds.
            old(m).n + 1 <= final(m).n <= old(m).n + 1 + 66 * items@.len(),
            r is Ok ==> final(m).n >= old(m).n + 1 + items@.len(),
            self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && (forall|j: int|
                0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], p)) ==> ({
                &&& r is Ok
                &&& lit_first(self.ir.nodes@, items@) ==> r->Ok_0.first.is_set()
            }),
            self.bits_plain() && self.facts_below(p) && self.facts_ok(p) && p <= self.ir.nodes@.len() && (forall|j: int|
                0 <= j < items@.len() ==> {
                    &&& flat_item(self.ir.nodes@, #[trigger] items@[j], p)
                    &&& items@[j].spec_index() <= kb
                    &&& (self.ir.nodes@[items@[j].spec_index() as int].kind is Alternation ==> items@[j].spec_index() < kb)
                }) ==> forall|o: Sb|
                #![trigger sb_items(self.ir.nodes@, kb, items@, 0, o)]
                br_rel(r->Ok_0.first, o, sb_items(self.ir.nodes@, kb, items@, 0, o)),
    {
        let ghost good = self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && (forall|j: int|
            0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], p));
        let ghost bgood = self.bits_plain() && self.facts_below(p) && self.facts_ok(p) && p <= self.ir.nodes@.len() && (forall|j: int|
            0 <= j < items@.len() ==> {
                &&& flat_item(self.ir.nodes@, #[trigger] items@[j], p)
                &&& items@[j].spec_index() <= kb
                &&& (self.ir.nodes@[items@[j].spec_index() as int].kind is Alternation ==> items@[j].spec_index() < kb)
            });
        let mut b = Branch {
            first: Cu::UNSET,
            req: Cu::UNSET,
            zfirst: Cu::UNSET,
            zreq: Cu::UNSET,
            group_set_first: false,
            ok: -1,
            had_accept: false,
        };
        proof {
            m.n = m.n + 1;
        }
        // (A `for &id in items` loop.)
        let mut k = 0;
        while k < items.len()
            invariant
                self.wf(),
                k <= items@.len(),
                old(m).n + 1 + k <= m.n <= old(m).n + 1 + 66 * k,
                good ==> forall|j: int| 0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], p),
                good && lit_first(self.ir.nodes@, items@) && (k > 1 || (k > 0 && lit_kind(
                    &self.ir.nodes@[items@[0].spec_index() as int].kind,
                ))) ==> b.first.is_set(),
                good && k == 1 && anc_kind(&self.ir.nodes@[items@[0].spec_index() as int].kind) ==> b.first == Cu::UNSET,
                k == 0 ==> b.first == Cu::UNSET,
                bgood ==> self.bits_plain() && self.facts_ok(p) && br_inv(self.ir.nodes@, kb, items@, k as int, b.first),
            decreases items@.len() - k,
        {
            proof {
                if good {
                    assert(flat_item(self.ir.nodes@, items@[k as int], p));
                }
            }
            let ghost f0 = b.first;
            let matched = self.item_facts(&mut b, items[k], 0, Ghost(p), Ghost(kb), Tracked(m))?;
            proof {
                if bgood {
                    lemma_br_step(self.ir.nodes@, kb, items@, k as int, f0, b.first);
                }
            }
            if matched && !b.had_accept {
                b.ok = 1;
            }
            k += 1;
        }
        proof {
            if bgood {
                lemma_br_end(self.ir.nodes@, kb, items@, b.first);
            }
        }
        Ok(GroupFacts {
            first: b.first,
            req: b.req,
            ret: b.ok,
        })
    }

    /// One item of compile_branch(). Returns whether it matched a
    /// character (`matched_char`). `depth` counts the quantifiers this item
    /// sits directly inside ([`REPEAT_NEST`], RN1).
    fn item_facts(
        &self,
        b: &mut Branch,
        id: NodeId,
        depth: u32,
        Ghost(p): Ghost<int>,
        Ghost(k): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
            depth <= REPEAT_NEST,
        ensures
            // PW11: one, and `single_facts`' at this depth.
            old(m).n + 1 <= final(m).n <= old(m).n + item_work(depth as int),
            self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && flat_item(self.ir.nodes@, id, p) ==> ({
                &&& r is Ok
                &&& old(b).first.is_set() ==> final(b).first == old(b).first
                &&& old(b).first.is_set() && !(self.ir.nodes@[id.spec_index() as int].kind is Assertion) ==> final(b).zfirst
                    == old(b).first
                &&& old(b).first == Cu::UNSET && lit_kind(&self.ir.nodes@[id.spec_index() as int].kind) ==> final(b).first.is_set()
                &&& old(b).first == Cu::UNSET && anc_kind(&self.ir.nodes@[id.spec_index() as int].kind) ==> final(b).first == Cu::UNSET
            }),
            self.bits_plain() && self.facts_below(p) && self.facts_ok(p) && p <= self.ir.nodes@.len() && flat_item(
                self.ir.nodes@,
                id,
                p,
            ) && id.spec_index() <= k && (self.ir.nodes@[id.spec_index() as int].kind is Alternation ==> id.spec_index() < k)
                ==> item_all(self.ir.nodes@, k, id, old(b).first, final(b).first),
        // `single_facts` on the same item or a repeat's child, at the same
        // depth; it comes back here only one quantifier deeper.
        decreases REPEAT_NEST - depth, 2int,
    {
        let ghost good = self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && flat_item(self.ir.nodes@, id, p);
        let ghost bgood = good && self.bits_plain() && self.facts_ok(p) && id.spec_index() <= k && (self.ir.nodes@[id.spec_index() as int].kind is Alternation
            ==> id.spec_index() < k);
        let ghost f0 = b.first;
        proof {
            m.n = m.n + 1;
        }
        let node = self.ir.get(id).ok_or_else(internal)?;
        let NodeKind::Repeat(r) = &node.kind else {
            return Ok(self.single_facts(b, id, depth, Ghost(p), Ghost(k), Tracked(m))?.matched);
        };
        proof {
            if good {
                assert(plain_node(self.ir.nodes@, id.spec_index() as int));
                assert(flat_item(self.ir.nodes@, r.child, p));
                assert(children_below(&self.ir.nodes@[id.spec_index() as int].kind, id.spec_index() as int));
            }
        }
        // Upstream compiles `(?!)` to OP_FAIL only when no quantifier
        // follows; a quantified one is an OP_ASSERT_NOT group, which saves
        // the first and required code units for a zero repeat to restore.
        let item = if self.is_fail_assert(r.child)? {
            let start = self.ir.get(r.child).ok_or_else(internal)?.span.start;
            self.group_item_facts(b, r.child, start)?
        } else {
            self.single_facts(b, r.child, depth, Ghost(p), Ghost(k), Tracked(m))?
        };
        let matched = item.matched && r.min > 0;
        let ghost f1 = b.first;
        if r.min == 0 {
            b.first = b.zfirst;
            b.req = b.zreq;
        }
        proof {
            if bgood {
                let t = r.child;
                assert(item_all(self.ir.nodes@, k, t, f0, f1));
                if opt_node(self.ir.nodes@, id.spec_index() as int) {
                    lemma_opt_rel(self.ir.nodes@, k, id, f0, f1, b.first);
                } else {
                    assert(plain_leaf(&self.ir.nodes@[t.spec_index() as int].kind));
                    assert forall|o: Sb| #[trigger] item_rel(f0, b.first, o, sb_item(self.ir.nodes@, k, id, o)) by {
                        assert(item_rel(f0, f1, o, sb_item(self.ir.nodes@, k, t, o)));
                        if r.min != 0 {
                            assert(sb_item(self.ir.nodes@, k, id, o) == sb_item(self.ir.nodes@, k, t, o));
                        }
                    }
                }
            }
        }
        if r.min == 1 && r.max == Some(1) && r.greed != Greed::Possessive {
            return Ok(matched);
        }
        match item.op {
            ItemOp::Char {
                c,
                caseless,
                single,
            } => {
                if single && r.min > 1 {
                    b.req = Cu {
                        unit: c,
                        flags: self.vary(node.span.start) | if caseless { REQ_CASELESS } else { 0 },
                    };
                }
            }
            ItemOp::Group if r.min > 1 && b.group_set_first && !b.req.is_set() => {
                b.req = b.first;
            }
            _ => {}
        }
        Ok(matched)
    }

    /// One unquantified item of compile_branch(), `depth` quantifiers deep.
    fn single_facts(
        &self,
        b: &mut Branch,
        id: NodeId,
        depth: u32,
        Ghost(p): Ghost<int>,
        Ghost(k): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<ItemFacts, CompileError>)
        requires
            self.wf(),
            depth <= REPEAT_NEST,
        ensures
            // PW11: one, and a nested quantifier's `item_facts` one
            // deeper.
            old(m).n + 1 <= final(m).n <= old(m).n + item_work(depth as int) - 1,
            self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && flat_item(self.ir.nodes@, id, p)
                && !(self.ir.nodes@[id.spec_index() as int].kind is Repeat) ==> ({
                &&& r is Ok
                &&& old(b).first.is_set() ==> final(b).first == old(b).first
                &&& old(b).first.is_set() && !(self.ir.nodes@[id.spec_index() as int].kind is Assertion) ==> final(b).zfirst
                    == old(b).first
                &&& old(b).first == Cu::UNSET && lit_kind(&self.ir.nodes@[id.spec_index() as int].kind) ==> final(b).first.is_set()
                &&& old(b).first == Cu::UNSET && anc_kind(&self.ir.nodes@[id.spec_index() as int].kind) ==> final(b).first == Cu::UNSET
                &&& (self.ir.nodes@[id.spec_index() as int].kind is Group || self.ir.nodes@[id.spec_index() as int].kind is Capture)
                    && !old(b).first.is_set() ==> final(b).zfirst.flags
                    == if final(b).first.flags == REQ_UNSET {
                    REQ_UNSET
                } else {
                    REQ_NONE
                }
            }),
            self.bits_plain() && self.facts_below(p) && self.facts_ok(p) && p <= self.ir.nodes@.len() && flat_item(
                self.ir.nodes@,
                id,
                p,
            ) && !(self.ir.nodes@[id.spec_index() as int].kind is Repeat) && id.spec_index() <= k && (self.ir.nodes@[id.spec_index() as int].kind is Alternation
                ==> id.spec_index() < k) ==> ({
                &&& item_all(self.ir.nodes@, k, id, old(b).first, final(b).first)
                &&& plain_leaf(&self.ir.nodes@[id.spec_index() as int].kind) && !old(b).first.is_set() ==> final(b).zfirst.flags
                    == REQ_NONE
            }),
        decreases REPEAT_NEST - depth, 1int,
    {
        let ghost good = self.plain() && self.facts_below(p) && p <= self.ir.nodes@.len() && flat_item(self.ir.nodes@, id, p)
            && !(self.ir.nodes@[id.spec_index() as int].kind is Repeat);
        let ghost bgood = good && self.bits_plain() && self.facts_ok(p) && id.spec_index() <= k && (self.ir.nodes@[id.spec_index() as int].kind is Alternation
            ==> id.spec_index() < k);
        let ghost f0 = b.first;
        proof {
            m.n = m.n + 1;
            if good {
                assert(plain_node(self.ir.nodes@, id.spec_index() as int));
                assert(leaf_ok(self.leaves@[id.spec_index() as int], self.ir.nodes@[id.spec_index() as int]));
                if sbody(self.ir.nodes@, id.spec_index() as int) is Some {
                    assert(self.facts@[id.spec_index() as int] is Some);
                }
            }
            if bgood {
                assert(cls_leaf(self.leaves@[id.spec_index() as int], self.ir.nodes@[id.spec_index() as int]));
            }
        }
        let node = self.ir.get(id).ok_or_else(internal)?;
        let start = node.span.start;
        let other = ItemFacts {
            matched: false,
            op: ItemOp::Other,
        };
        if let Some(leaf) = self.leaf(id)? {
            return Ok(match leaf {
                Leaf::Char { c, caseless } => {
                    let r = self.char_facts(b, c, caseless, start);
                    proof {
                        if bgood {
                            lemma_char_rel(self.ir.nodes@, k, id, leaf, self.fcc@, f0, b.first);
                        }
                    }
                    r
                },
                Leaf::CaseSet(_) => {
                    if b.first.flags == REQ_UNSET {
                        b.first.flags = REQ_NONE;
                        b.zfirst.flags = REQ_NONE;
                    }
                    ItemFacts {
                        matched: true,
                        op: ItemOp::Other,
                    }
                }
                _ => {
                    // Classes, types, `.`: no first code unit from here on.
                    if b.first.flags == REQ_UNSET {
                        b.first.flags = REQ_NONE;
                    }
                    b.zfirst = b.first;
                    if !self.is_empty_literal_class(id)? {
                        b.zreq = b.req;
                    }
                    proof {
                        if bgood {
                            assert(f0.flags == REQ_UNSET ==> b.first.flags == REQ_NONE);
                            assert forall|o: Sb| #[trigger] item_rel(f0, b.first, o, sb_item(self.ir.nodes@, k, id, o)) by {}
                        }
                    }
                    ItemFacts {
                        matched: true,
                        op: ItemOp::Other,
                    }
                }
            });
        }
        match &node.kind {
            NodeKind::Assertion(Anchor::CircMultiline { .. }) => {
                if b.first.flags == REQ_UNSET {
                    b.first.flags = REQ_NONE;
                    b.zfirst.flags = REQ_NONE;
                }
            }
            NodeKind::Assertion(
                Anchor::SubjectStart
                | Anchor::SubjectEnd
                | Anchor::SubjectEndOrNewline
                | Anchor::MatchStart
                | Anchor::WordBoundary { .. },
            )
            | NodeKind::ResetMatchStart => {
                b.zfirst = b.first;
                b.zreq = b.req;
            }
            NodeKind::Verb(v) if v.kind == VerbKind::Accept => {
                b.had_accept = true;
                if b.first.flags == REQ_UNSET {
                    b.first.flags = REQ_NONE;
                }
            }
            NodeKind::Backref(groups) => {
                if b.first.flags == REQ_UNSET {
                    b.first.flags = REQ_NONE;
                    if groups.len() < 2 {
                        b.zfirst.flags = REQ_NONE;
                    }
                }
            }
            NodeKind::Recurse(_) => {
                b.group_set_first = false;
                if b.first.flags == REQ_UNSET {
                    b.first.flags = REQ_NONE;
                }
                b.zfirst = b.first;
            }
            NodeKind::Lookaround(_) if self.is_fail_assert(id)? => {}
            NodeKind::Conditional(c) if matches!(c.cond, Condition::Define) => {}
            NodeKind::Group(_)
            | NodeKind::Capture { .. }
            | NodeKind::Atomic(_)
            | NodeKind::ScriptRun { .. }
            | NodeKind::Lookaround(_)
            | NodeKind::ScanSubstring { .. }
            | NodeKind::Conditional(_)
            | NodeKind::Alternation(_)
            | NodeKind::Concat(_) => {
                let r = self.group_item_facts(b, id, start);
                proof {
                    if bgood {
                        lemma_group_rel(self, k, id, p, f0, b.first);
                    }
                }
                return r;
            },
            // A quantified item inside a quantifier is a group upstream.
            NodeKind::Repeat(_) => {
                // Past REPEAT_NEST the native stack would grow with the
                // pattern (RN1); no pattern the parser accepts gets there.
                if depth >= REPEAT_NEST {
                    return Err(internal());
                }
                let mut inner = Branch {
                    first: Cu::UNSET,
                    req: Cu::UNSET,
                    zfirst: Cu::UNSET,
                    zreq: Cu::UNSET,
                    group_set_first: false,
                    ok: -1,
                    had_accept: false,
                };
                let matched = self.item_facts(&mut inner, id, depth + 1, Ghost(p), Ghost(k), Tracked(m))?;
                let sub = GroupFacts {
                    first: inner.first,
                    req: inner.req,
                    ret: if matched { 1 } else { -1 },
                };
                return Ok(self.apply_group(b, sub, GroupKind::Bracket, start));
            }
            _ => {
                proof {
                    // `^` goes on and `$` gives up, the first code unit
                    // as it was.
                    if bgood {
                        assert forall|o: Sb| #[trigger] item_rel(f0, b.first, o, sb_item(self.ir.nodes@, k, id, o)) by {}
                    }
                }
            }
        }
        Ok(other)
    }

    /// NORMAL_CHAR in compile_branch().
    fn char_facts(&self, b: &mut Branch, c: u32, caseless: bool, start: usize) -> (r: ItemFacts)
        requires
            self.wf(),
        ensures
            !self.utf ==> (old(b).first.is_set() ==> final(b).first == old(b).first && final(b).zfirst == old(b).first),
            !self.utf ==> (old(b).first == Cu::UNSET ==> final(b).first.is_set()),
            !self.utf && self.width == Width::W8 && old(b).first.flags == REQ_UNSET ==> final(b).first == (Cu {
                unit: c & 0xff,
                flags: if caseless {
                    REQ_CASELESS
                } else {
                    0
                },
            }) && final(b).zfirst.flags == REQ_NONE,
            !self.utf && old(b).first.flags == REQ_NONE ==> final(b).first.flags == REQ_NONE && final(b).zfirst.flags == REQ_NONE,
    {
        let (lead, last, len) = self.units(c);
        let caseopt = if caseless { REQ_CASELESS } else { 0 };
        let vary = self.vary(start);
        if b.first.flags == REQ_UNSET {
            b.zfirst.flags = REQ_NONE;
            b.zreq = b.req;
            if len == 1 || caseopt == 0 {
                b.first = Cu {
                    unit: lead,
                    flags: caseopt,
                };
                if len != 1 {
                    b.req = Cu {
                        unit: last,
                        flags: vary,
                    };
                }
            } else {
                b.first.flags = REQ_NONE;
                b.req.flags = REQ_NONE;
            }
        } else {
            b.zfirst = b.first;
            b.zreq = b.req;
            if len == 1 || caseopt == 0 {
                b.req = Cu {
                    unit: last,
                    flags: caseopt | vary,
                };
            }
        }
        ItemFacts {
            matched: true,
            op: ItemOp::Char {
                c: lead,
                caseless,
                single: len == 1,
            },
        }
    }

    /// GROUP_PROCESS in compile_branch().
    fn group_item_facts(
        &self,
        b: &mut Branch,
        id: NodeId,
        start: usize,
    ) -> (r: Result<ItemFacts, CompileError>)
        requires
            self.wf(),
        ensures
            id.spec_index() < self.ir.nodes@.len() && id.spec_index() < self.facts@.len() && self.facts@[id.spec_index() as int] is Some
                && (self.ir.nodes@[id.spec_index() as int].kind is Group || self.ir.nodes@[id.spec_index() as int].kind is Capture
                || self.ir.nodes@[id.spec_index() as int].kind is Alternation) ==> ({
                let sub = self.facts@[id.spec_index() as int]->0.first;
                &&& r is Ok
                &&& old(b).first.is_set() ==> final(b).first == old(b).first && final(b).zfirst == old(b).first
                &&& old(b).first.flags != REQ_UNSET ==> final(b).first == old(b).first
                &&& old(b).first.flags == REQ_UNSET ==> if sub.flags == REQ_UNSET {
                    final(b).first.flags == REQ_UNSET
                } else if sub.is_set() {
                    final(b).first == sub
                } else {
                    final(b).first.flags == REQ_NONE
                }
                &&& (self.ir.nodes@[id.spec_index() as int].kind is Group || self.ir.nodes@[id.spec_index() as int].kind is Capture)
                    ==> if old(b).first.flags == REQ_UNSET && sub.flags
                    != REQ_UNSET {
                    final(b).zfirst.flags == REQ_NONE
                } else {
                    final(b).zfirst == old(b).first
                }
            }),
    {
        let mut sub = self.group_facts(id)?;
        let kind = match self.kind(id)? {
            NodeKind::Lookaround(l) if l.direction == LookDirection::Ahead && !l.negated => {
                GroupKind::PositiveLookahead
            }
            NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. } => GroupKind::Assertion,
            NodeKind::Conditional(c) => {
                if c.no.is_none() {
                    sub.first = sub.first.none();
                    sub.req = sub.req.none();
                    GroupKind::OneBranchCond
                } else {
                    GroupKind::Cond
                }
            }
            _ => GroupKind::Bracket,
        };
        Ok(self.apply_group(b, sub, kind, start))
    }

    fn apply_group(
        &self,
        b: &mut Branch,
        sub: GroupFacts,
        kind: GroupKind,
        start: usize,
    ) -> (r: ItemFacts)
        requires
            self.wf(),
        ensures
            kind is Bracket && old(b).first.is_set() ==> final(b).first == old(b).first && final(b).zfirst == old(b).first,
            kind is Bracket && old(b).first.flags != REQ_UNSET ==> final(b).first == old(b).first,
            kind is Bracket && old(b).first.flags == REQ_UNSET ==> if sub.first.flags == REQ_UNSET {
                final(b).first.flags == REQ_UNSET
            } else if sub.first.is_set() {
                final(b).first == sub.first
            } else {
                final(b).first.flags == REQ_NONE
            },
            // A zero repeat of the group gets back the first code unit
            // before it, none once the group gave one.
            kind is Bracket ==> if old(b).first.flags == REQ_UNSET && sub.first.flags != REQ_UNSET {
                final(b).zfirst.flags == REQ_NONE
            } else {
                final(b).zfirst == old(b).first
            },
    {
        let matched = match kind {
            GroupKind::Bracket | GroupKind::Cond => sub.ret > 0,
            GroupKind::OneBranchCond | GroupKind::Assertion | GroupKind::PositiveLookahead => false,
        };
        b.zreq = b.req;
        b.zfirst = b.first;
        b.group_set_first = false;
        match kind {
            GroupKind::Bracket | GroupKind::Cond | GroupKind::OneBranchCond => {
                let mut subreq = sub.req;
                if b.first.flags == REQ_UNSET && sub.first.flags != REQ_UNSET {
                    if sub.first.is_set() {
                        b.first = sub.first;
                        b.group_set_first = true;
                    } else {
                        b.first.flags = REQ_NONE;
                    }
                    b.zfirst.flags = REQ_NONE;
                } else if sub.first.is_set() && !subreq.is_set() {
                    subreq = Cu {
                        unit: sub.first.unit,
                        flags: sub.first.flags | self.vary(start),
                    };
                }
                if subreq.is_set() {
                    b.req = subreq;
                }
            }
            GroupKind::PositiveLookahead => {
                if sub.req.is_set() && sub.first.is_set() {
                    b.req = sub.req;
                }
            }
            GroupKind::Assertion => {}
        }
        ItemFacts {
            matched,
            op: ItemOp::Group,
        }
    }

    // ---- First significant item (first_significant_code) ----

    /// The first item of the branch `items` that upstream does not skip,
    /// or `None` when the scan reaches the end of a branch (`OP_ALT` or
    /// `OP_KET`, which nothing accepts).
    ///
    /// Upstream steps over an `OP_SKIPZERO` group (`(...){0}`) by the
    /// length of its first branch only. With more than one branch it
    /// lands on the second branch's items and carries on there, so
    /// `(?:a|^b){0}c` is anchored (#272). Each landing enters a child
    /// node, so the loop ends.
    fn first_significant(
        &self,
        items: &[NodeId],
        skip_assert: bool,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<Option<NodeId>, CompileError>)
        requires
            self.wf(),
            items@.len() <= self.bodies.items@.len(),
        ensures
            // PW11: one per round, paid from the potential.
            old(m).n + 1 <= final(m).n <= old(m).n + sig_work(self.bodies.items@.len() as int, self.ir.nodes@.len() as int),
            self.plain() && (forall|j: int| 0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], self.ir.nodes@.len() as int)) ==> ({
                &&& r is Ok
                &&& r matches Ok(Some(id)) ==> flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int)
                &&& r == Ok::<Option<NodeId>, CompileError>(if items@.len() == 0 { None } else { Some(items@[0]) })
            }),
    {
        let ghost n: int = self.ir.nodes@.len() as int;
        let ghost good = self.plain() && (forall|j: int| 0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], n));
        let mut cur = items;
        let mut i = 0;
        // Above every item of `cur` once a landing has happened; `n + 1`
        // before (the first landing is from a node in the arena).
        let ghost mut level: int = n + 1;
        // PW11: each round is paid from `per(level, w)` and the items left.
        let ghost ni: int = self.bodies.items@.len() as int;
        let ghost w: int = ni + 2;
        let ghost m0 = m.n;
        proof {
            lemma_per(n + 1, w);
        }
        loop
            invariant
                self.wf(),
                n == self.ir.nodes@.len(),
                ni == self.bodies.items@.len(),
                w == ni + 2,
                m0 == old(m).n,
                m0 <= m.n,
                1 <= level,
                i <= cur@.len() <= ni,
                m.n + per(level, w) + (cur@.len() - i) <= m0 + sig_work(ni, n),
                level <= n + 1,
                level <= n ==> forall|j: int| 0 <= j < cur@.len() ==> (#[trigger] cur@[j]).spec_index() < level,
                good ==> self.plain() && cur@ == items@ && i == 0,
                good ==> forall|j: int| 0 <= j < items@.len() ==> flat_item(self.ir.nodes@, #[trigger] items@[j], n),
            decreases level, cur@.len() - i,
        {
            proof {
                // One per round.
                lemma_per(level - 1, w);
                m.n = m.n + 1;
            }
            ids_len(cur);
            let Some(&id) = cur.get(i) else {
                return Ok(None);
            };
            proof {
                if good {
                    assert(id == items@[i as int]);
                    assert(flat_item(self.ir.nodes@, id, n));
                    assert(plain_node(self.ir.nodes@, id.spec_index() as int));
                }
            }
            i += 1;
            let node = self.ir.get(id).ok_or_else(internal)?;
            let skip = match &node.kind {
                NodeKind::Callout(_) => true,
                NodeKind::Verb(v) => {
                    v.kind == VerbKind::Mark
                        || (v.name.is_some()
                            && matches!(
                                v.kind,
                                VerbKind::Commit
                                    | VerbKind::Prune
                                    | VerbKind::Skip
                                    | VerbKind::Then
                            ))
                }
                NodeKind::Conditional(_) => self.is_false_cond(id)?,
                // Upstream ignores a repeat of `(?(DEFINE)...)` (or of a
                // false version test with one branch) and compiles the
                // group alone, which is skipped (#340).
                NodeKind::Repeat(r) if self.is_false_cond(r.child)? => true,
                NodeKind::Repeat(r) if r.max == Some(0) => match self.skip_zero(r.child)? {
                    SkipZero::Skip => true,
                    SkipZero::Stop => return Ok(None),
                    SkipZero::Branch(items) => {
                        proof {
                            let k = id.spec_index() as int;
                            assert(children_below(&self.ir.nodes@[k].kind, k));
                        }
                        flag_set(&self.landed);
                        let ghost l0 = level;
                        cur = items;
                        i = 0;
                        proof {
                            level = r.child.spec_index() as int + 1;
                            // A lower level, and a branch of the pool.
                            assert(level <= l0 - 1);
                            lemma_per_mono(level, w, l0 - 1, w);
                            lemma_per(l0 - 1, w);
                        }
                        continue;
                    },
                },
                // Copies of a lookbehind or negative lookahead, skipped
                // like one (#2486).
                NodeKind::Repeat(r) if skip_assert && self.assert_copies(r)? => true,
                NodeKind::Lookaround(l) => {
                    skip_assert
                        && (l.direction == LookDirection::Behind || l.negated)
                        && !self.is_fail_assert(id)?
                }
                NodeKind::Assertion(Anchor::WordBoundary { .. }) => skip_assert,
                _ => false,
            };
            if !skip {
                return Ok(Some(id));
            }
        }
    }

    /// Where first_significant_code() goes on after `child` repeated
    /// `{0}`: past it, unless it is a bracket (`OP_SKIPZERO`) with more
    /// than one branch. Then it lands on the second branch, whose items
    /// follow, or on its `OP_REVERSE` in a lookbehind, which stops the
    /// scan.
    fn skip_zero(&self, child: NodeId) -> (r: Result<SkipZero<'_>, CompileError>)
        requires
            self.wf(),
        ensures
            r matches Ok(SkipZero::Branch(v)) ==> forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).spec_index() <= child.spec_index(),
            // PW11: a branch of the pool.
            r matches Ok(SkipZero::Branch(v)) ==> v@.len() <= self.bodies.items@.len(),
    {
        // A repeated `(?(DEFINE)...)` keeps no repeat, and is skipped.
        if self.is_false_cond(child)? {
            return Ok(SkipZero::Skip);
        }
        // An atomic script run is an `OP_SCRIPT_RUN` bracket around one
        // `OP_ONCE`, a single branch, so first_significant_code() skips it
        // whole (#1993); the non-atomic form's branches stay (#272).
        if let NodeKind::ScriptRun { atomic: true, .. } = self.kind(child)? {
            return Ok(SkipZero::Skip);
        }
        let Some(body) = self.body(child)? else {
            return Ok(SkipZero::Skip);
        };
        let branches = self.branches(body)?;
        if branches.len() < 2 {
            return Ok(SkipZero::Skip);
        }
        if let NodeKind::Lookaround(l) = self.kind(child)? {
            if l.direction == LookDirection::Behind
                && l.branches.get(1).is_none_or(|len: &Length| len.max > 0)
            {
                return Ok(SkipZero::Stop);
            }
        }
        let second = self.branch(branches, 1)?;
        proof {
            assert(forall|j: int| 0 <= j < second@.len() ==> (#[trigger] second@[j]).spec_index() <= body_bound(body));
        }
        Ok(SkipZero::Branch(second))
    }

    /// An atomic group repeated `++` (`{1,}+`): upstream turns its
    /// `OP_ONCE` into a plain bracket, as `(?>x)++` is `(?:x)++`, and makes
    /// it `OP_BRAPOS` (or `OP_SBRAPOS` when it can match empty).
    fn once_to_bra(&self, r: &Repeat) -> (o: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            r.child.spec_index() < self.ir.nodes@.len() ==> o is Ok,
            o == Ok::<bool, CompileError>(true) ==> self.ir.nodes@[r.child.spec_index() as int].kind is Atomic,
    {
        Ok(r.greed == Greed::Possessive
            && r.min == 1
            && r.max.is_none()
            && matches!(self.kind(r.child)?, NodeKind::Atomic(_)))
    }

    /// The group number bit of `n` in upstream's `backref_map`.
    fn referenced(&self, n: u32) -> bool
        requires
            self.wf(),
    {
        let bit = if n < 32 { 1 << n } else { 1 };
        self.backref_map & bit != 0
    }

    // ---- Anchoring (is_anchored, is_startline) ----

    /// is_anchored() or is_startline() on the whole pattern. The groups'
    /// answers, `[.* allowed, not allowed]`, are computed bottom up first.
    /// `memo` is scratch space.
    fn line_top(
        &self,
        line: Line,
        dotstar: bool,
        memo: &mut Vec<[bool; 2]>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: within `line_work`, failed or not, and at least the
            // memo, one per node and the last scan when it succeeds.
            final(m).n <= old(m).n + line_work(self.bodies, self.ir.nodes@.len() as int),
            r is Ok ==> final(m).n >= old(m).n + 2 * self.ir.nodes@.len() + 1,
            self.plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            self.bits_plain() && line == Line::Start ==> (r == Ok::<bool, CompileError>(true) ==> sb_body(self.ir.nodes@, self.ir.root).rc
                == Ssb::Fail || ca_body(self.ir.nodes@, self.ir.root)),
            self.bits_plain() && line == Line::Anchored && ca_body(self.ir.nodes@, self.ir.root) ==> r != Ok::<bool, CompileError>(false),
    {
        let ghost bgood = self.bits_plain();
        let n = self.ir.nodes.len();
        let ghost m0 = m.n;
        let ghost aw = abr_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, n as int);
        proof {
            // The memo's entries, before it is reserved.
            m.n = m.n + n as nat;
            lemma_per(n as int + 1, self.bodies.items@.len() as int + 2);
            lemma_per(self.bodies.branches@.len() as int, sig_work(self.bodies.items@.len() as int, n as int) + aitem_work(self.bodies.items@.len() as int, n as int) + 1);
            assert(aw >= 1);
            lemma_scan_step(n as int, aw, 0);
        }
        memo.clear();
        if crate::vm::verify::vec_try_reserve_exact(memo, n).is_err() {
            return Err(heap_failed());
        }
        let no = [false; 2];
        proof {
            broadcast use vstd::array::group_array_axioms;

            assert(!no[0] && !no[1]);
        }
        // (A `memo.resize(n, [false; 2])`.)
        while memo.len() < n
            invariant
                memo@.len() <= n,
                m.n == m0 + n,
                !no[0] && !no[1],
                forall|j: int| 0 <= j < memo@.len() ==> #[trigger] memo@[j] == no,
                crate::budget::spec_capacity(memo) >= n,
            decreases n - memo@.len(),
        {
            crate::budget::push_within(memo, no);
        }
        proof {
            if bgood {
                assert forall|j: int| 0 <= j < memo@.len() implies (#[trigger] memo@[j][0] || memo@[j][1]) ==> line_led(
                    self.ir.nodes@,
                    j,
                ) by {
                    assert(memo@[j] == no);
                }
            }
        }
        // (A `for index in 0..n` loop.)
        let mut index = 0;
        while index < n
            invariant
                self.wf(),
                n == self.ir.nodes@.len(),
                memo@.len() == n,
                index <= n,
                bgood ==> self.bits_plain() && memo_line(self.ir.nodes@, memo@),
                bgood ==> memo_full(self.ir.nodes@, memo@, index as int),
                m0 == old(m).n,
                aw == abr_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, n as int),
                aw >= 1,
                m0 + n + index <= m.n <= m0 + n + per(index as int, 2 * aw + 1),
            decreases n - index,
        {
            let id = NodeId::new(index);
            proof {
                // One per node, and at most two scans.
                m.n = m.n + 1;
                lemma_scan_step(n as int, aw, index as int);
                lemma_scan_step(n as int, aw, index + 1);
                if self.plain() {
                    assert(plain_node(self.ir.nodes@, index as int));
                    if let Some(Body::Plain(x)) = sbody(self.ir.nodes@, index as int) {
                        assert(self.bodies.listed(self.ir));
                        lemma_sbranches_items(self.ir.nodes@, x);
                        assert forall|i: int, j: int|
                            0 <= i < sbranches(self.ir.nodes@, x).len() && 0 <= j < sbranches(self.ir.nodes@, x)[i].len()
                                implies flat_item(self.ir.nodes@, #[trigger] sbranches(self.ir.nodes@, x)[i][j], n as int) by {
                            assert(flat_item(self.ir.nodes@, sbranches(self.ir.nodes@, x)[i][j], x.spec_index() as int + 1));
                        }
                        if bgood {
                            lemma_items_ok(self.ir.nodes@, x, n as int);
                            lemma_body_items(self.ir.nodes@, index as int, x);
                        }
                    }
                }
            }
            if let Some(body) = self.body(id)? {
                let r = match self.shared(index, body)? {
                    Some(c) => {
                        proof {
                            if bgood {
                                assert(sbody(self.ir.nodes@, c as int) == Some(Body::Plain(NodeId::spec_new(c))));
                                NodeId::lemma_index(body->Plain_0, c);
                            }
                        }
                        let m = match memo.get(c) {
                            Some(m) => *m,
                            None => return Err(internal()),
                        };
                        proof {
                            if bgood {
                                assert(memo@[c as int] == m);
                                lemma_line_at(self.ir.nodes@, memo@, c as int);
                            }
                        }
                        m
                    },
                    None => {
                        let a = self.anchor_branches(body, true, memo, line, Ghost(index as int), Tracked(m))?;
                        let b = self.anchor_branches(body, false, memo, line, Ghost(index as int), Tracked(m))?;
                        [a, b]
                    },
                };
                proof {
                    if bgood {
                        assert((r[0] || r[1]) ==> line_led(self.ir.nodes@, index as int));
                    }
                }
                let ghost pre = memo@;
                if let Some(slot) = memo.get_mut(index) {
                    *slot = r;
                }
                proof {
                    if bgood {
                        assert(memo@ == pre.update(index as int, r));
                        lemma_line_next(self.ir.nodes@, pre, index as int, r);
                        lemma_full_next(self.ir.nodes@, pre, index as int, r);
                    }
                }
            } else {
                proof {
                    if bgood {
                        assert(memo@.update(index as int, memo@[index as int]) =~= memo@);
                        lemma_full_next(self.ir.nodes@, memo@, index as int, memo@[index as int]);
                    }
                }
            }
            index += 1;
        }
        let ok = dotstar && !self.prune_or_skip;
        proof {
            lemma_scan_step(n as int, aw, n as int);
            if self.plain() {
                lemma_sbranches_items(self.ir.nodes@, self.ir.root);
                if bgood {
                    lemma_items_ok(self.ir.nodes@, self.ir.root, n as int);
                }
            }
        }
        self.anchor_branches(Body::Plain(self.ir.root), ok, memo, line, Ghost(n as int), Tracked(m))
    }

    /// `body` is a built plain body whose branches' items are listed
    /// items, for the anchoring scans.
    spec fn line_ok(&self, body: Body) -> bool {
        &&& self.plain()
        &&& body is Plain
        &&& body->Plain_0.spec_index() < self.ir.nodes@.len()
        &&& self.bodies.plain@[body->Plain_0.spec_index() as int].start != u32::MAX
        &&& forall|i: int, j: int|
            0 <= i < sbranches(self.ir.nodes@, body->Plain_0).len() && 0 <= j < sbranches(self.ir.nodes@, body->Plain_0)[i].len()
                ==> flat_item(self.ir.nodes@, #[trigger] sbranches(self.ir.nodes@, body->Plain_0)[i][j], self.ir.nodes@.len() as int)
    }

    /// is_anchored()/is_startline() over a body: every branch must start
    /// with an anchor. `ok` is false inside an atomic group, an assertion
    /// or a backreferenced capture (where `.*` does not count). The memo
    /// is [`memo_full`] below `lim`, above the body's items.
    #[verifier::spinoff_prover]
    fn anchor_branches(
        &self,
        body: Body,
        ok: bool,
        memo: &[[bool; 2]],
        line: Line,
        Ghost(lim): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: one, and per branch a round, a `first_significant`
            // and an `anchor_item`.
            old(m).n + 1 <= final(m).n <= old(m).n + abr_work(
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                self.ir.nodes@.len() as int,
            ),
            self.line_ok(body) ==> r is Ok,
            self.line_ok(body) && self.bits_plain() && memo_line(self.ir.nodes@, memo@) && items_ok(
                self.ir.nodes@,
                body->Plain_0,
                self.ir.nodes@.len() as int,
            ) ==> (r == Ok::<bool, CompileError>(true) ==> sb_body(self.ir.nodes@, body->Plain_0).rc == Ssb::Fail || ca_body(
                self.ir.nodes@,
                body->Plain_0,
            )),
            self.line_ok(body) && memo_full(self.ir.nodes@, memo@, lim) && (forall|i: int, j: int|
                0 <= i < sbranches(self.ir.nodes@, body->Plain_0).len() && 0 <= j < sbranches(self.ir.nodes@, body->Plain_0)[i].len()
                    ==> (#[trigger] sbranches(self.ir.nodes@, body->Plain_0)[i][j]).spec_index() < lim) && ca_body(
                self.ir.nodes@,
                body->Plain_0,
            ) ==> r == Ok::<bool, CompileError>(true),
    {
        let ghost good = self.line_ok(body);
        let ghost bgood = good && self.bits_plain() && memo_line(self.ir.nodes@, memo@) && items_ok(
            self.ir.nodes@,
            body->Plain_0,
            self.ir.nodes@.len() as int,
        );
        let ghost bs = sbranches(self.ir.nodes@, body->Plain_0);
        let ghost kx = body->Plain_0.spec_index() as int;
        let ghost cgood = good && memo_full(self.ir.nodes@, memo@, lim) && (forall|i: int, j: int|
            0 <= i < bs.len() && 0 <= j < bs[i].len() ==> (#[trigger] bs[i][j]).spec_index() < lim) && ca_body(self.ir.nodes@, body->Plain_0);
        // Some branch so far gives up at its first item.
        let ghost mut failed = false;
        proof {
            reveal(ca_body);
            if cgood {
                lemma_ca_brs(self.ir.nodes@, kx, bs, 0);
            }
        }
        proof {
            if bgood {
                assert(plain_node(self.ir.nodes@, kx));
                assert(bs.len() > 0) by {
                    if self.ir.nodes@[kx].kind is Alternation {
                        assert(cls_facts(self.ir));
                    }
                }
            }
        }
        // PW11: one, and `wr` per round.
        let ghost ni = self.bodies.items@.len() as int;
        let ghost nb = self.bodies.branches@.len() as int;
        let ghost nn = self.ir.nodes@.len() as int;
        let ghost wr = sig_work(ni, nn) + aitem_work(ni, nn) + 1;
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            lemma_per(nn + 1, ni + 2);
            lemma_per(0, wr);
            lemma_per(nb, wr);
        }
        // (A `for i in 0..list.len()` loop.)
        let list = self.branches(body)?;
        let n = list.len();
        proof {
            assert(n <= self.bodies.branches@.len());
        }
        let mut k = 0;
        while k < n
            invariant
                self.wf(),
                k <= n,
                n == list.spec_len(),
                n <= nb,
                ni == self.bodies.items@.len(),
                nb == self.bodies.branches@.len(),
                nn == self.ir.nodes@.len(),
                wr == sig_work(ni, nn) + aitem_work(ni, nn) + 1,
                wr >= 1,
                m0 == old(m).n,
                m0 + 1 + k <= m.n <= m0 + 1 + per(k as int, wr),
                self.bodies.list_ok(list),
                good ==> self.line_ok(body) && bview_of(self.bodies, list) == bs,
                bgood ==> self.bits_plain() && memo_line(self.ir.nodes@, memo@) && items_ok(self.ir.nodes@, body->Plain_0, self.ir.nodes@.len() as int) && bs.len() == n && n > 0,
                bgood && failed ==> sb_body(self.ir.nodes@, body->Plain_0).rc == Ssb::Fail,
                bgood && !failed ==> forall|i: int| 0 <= i < k ==> (#[trigger] bs[i]).len() > 0 && ca_item(self.ir.nodes@, kx, bs[i][0]),
                cgood ==> memo_full(self.ir.nodes@, memo@, lim) && bs.len() == n && kx == body->Plain_0.spec_index(),
                cgood ==> forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]).len() > 0 && ca_item(self.ir.nodes@, kx, bs[i][0]),
                cgood ==> forall|i: int, j: int| 0 <= i < bs.len() && 0 <= j < bs[i].len() ==> (#[trigger] bs[i][j]).spec_index() < lim,
            decreases n - k,
        {
            proof {
                // One per round; the round's calls are within `wr`.
                m.n = m.n + 1;
                lemma_per(k as int, wr);
                lemma_per_mono(k + 1, wr, nb, wr);
            }
            let items = self.branch(list, k)?;
            proof {
                if good {
                    assert(items@ == bs[k as int]);
                    assert forall|j: int| 0 <= j < items@.len() implies flat_item(
                        self.ir.nodes@,
                        #[trigger] items@[j],
                        self.ir.nodes@.len() as int,
                    ) by {
                        assert(items@[j] == bs[k as int][j]);
                    }
                }
            }
            let ghost k0 = k as int;
            k += 1;
            let Some(id) = self.first_significant(items, false, Tracked(m))? else {
                return Ok(false);
            };
            proof {
                if bgood || cgood {
                    assert(id == bs[k0][0]);
                }
                if cgood {
                    assert(bs[k0].len() > 0 && ca_item(self.ir.nodes@, kx, bs[k0][0]));
                    assert(bs[k0][0].spec_index() < lim);
                }
            }
            if !self.anchor_item(id, ok, memo, line, Ghost(kx), Tracked(m))? {
                return Ok(false);
            }
            proof {
                if bgood {
                    if sb_item(self.ir.nodes@, kx, id, sb_init()).1 is Fail {
                        lemma_brs_fail(self.ir.nodes@, kx, bs, 0, sb_init(), k0);
                        assert(sb_body(self.ir.nodes@, body->Plain_0) == sb_brs(self.ir.nodes@, kx, bs, 0, sb_init()));
                        failed = true;
                    }
                }
            }
        }
        proof {
            lemma_per_mono(k as int, wr, nb, wr);
            if bgood && !failed {
                reveal(ca_body);
                lemma_ca_brs(self.ir.nodes@, kx, bs, 0);
            }
        }
        Ok(true)
    }

    fn memo_at(memo: &[[bool; 2]], id: NodeId, ok: bool) -> (r: bool)
        ensures
            r ==> id.spec_index() < memo@.len() && (memo@[id.spec_index() as int][0] || memo@[id.spec_index() as int][1]),
            id.spec_index() < memo@.len() && memo@[id.spec_index() as int][0] && memo@[id.spec_index() as int][1] ==> r,
    {
        // (An `is_some_and`.)
        match memo.get(id.index()) {
            Some(m) => if ok {
                m[0]
            } else {
                m[1]
            },
            None => false,
        }
    }

    /// is_anchored()/is_startline() on a branch's first significant item.
    fn anchor_item(
        &self,
        id: NodeId,
        ok: bool,
        memo: &[[bool; 2]],
        line: Line,
        Ghost(kx): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<bool, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: at most two rounds and one `first_significant`.
            old(m).n + 1 <= final(m).n <= old(m).n + aitem_work(self.bodies.items@.len() as int, self.ir.nodes@.len() as int),
            self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) ==> r is Ok,
            self.bits_plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) && memo_line(self.ir.nodes@, memo@)
                && id.spec_index() <= kx && (self.ir.nodes@[id.spec_index() as int].kind is Alternation ==> id.spec_index() < kx)
                ==> (r == Ok::<bool, CompileError>(true) ==> sb_item(self.ir.nodes@, kx, id, sb_init()).1 is Fail || ca_item(
                self.ir.nodes@,
                kx,
                id,
            )),
            self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) && memo_full(
                self.ir.nodes@,
                memo@,
                id.spec_index() as int + 1,
            ) && ca_item(self.ir.nodes@, kx, id) ==> r == Ok::<bool, CompileError>(true),
    {
        let ghost good = self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int);
        let ghost nodes = self.ir.nodes@;
        let ghost i0 = id.spec_index() as int;
        let ghost bgood = good && self.bits_plain() && memo_line(nodes, memo@) && i0 <= kx && (nodes[i0].kind is Alternation
            ==> i0 < kx);
        let ghost cgood = good && memo_full(nodes, memo@, i0 + 1) && ca_item(nodes, kx, id);
        proof {
            reveal(ca_body);
            if cgood {
                // `^`, or a group whose memo entries are both set.
                NodeId::lemma_index_max(id);
                NodeId::lemma_index(id, i0 as usize);
                if sbody(nodes, i0) is Some {
                    assert(memo@[i0][0] && memo@[i0][1]);
                }
            }
        }
        proof {
            if good {
                assert(plain_node(self.ir.nodes@, id.spec_index() as int));
            }
            if bgood {
                // What a `true` answer below means for the start bits.
                let o = sb_init();
                assert(children_below(&nodes[i0].kind, i0));
                if let NodeKind::Repeat(r) = nodes[i0].kind {
                    let t = r.child.spec_index() as int;
                    assert(plain_node(nodes, t));
                    assert(leaf_ok(self.leaves@[t], nodes[t]));
                    assert(cls_leaf(self.leaves@[t], nodes[t]));
                    assert(self.leaves@[t] matches Some(Leaf::Dot { .. }) ==> leaf_fail(nodes[t]));
                }
                if line_led(nodes, i0) {
                    NodeId::lemma_index_max(id);
                    NodeId::lemma_index(id, i0 as usize);
                    let x = sbody(nodes, i0)->0->Plain_0;
                    if nodes[i0].kind is Alternation {
                        assert(x == id);
                    }
                    if nodes[i0].kind is Group || nodes[i0].kind is Capture || nodes[i0].kind is Alternation {
                        if ca_body(nodes, x) {
                            reveal(ca_body);
                            assert(ca_item(nodes, kx, id));
                        } else {
                            assert(sb_item(nodes, kx, id, o) == sb_group(o, sb_body(nodes, x)));
                            assert(sb_item(nodes, kx, id, o).1 is Fail);
                        }
                    }
                }
                assert(memo_line(nodes, memo@));
                if i0 < memo@.len() && (memo@[i0][0] || memo@[i0][1]) {
                    assert(line_led(nodes, i0));
                }
            }
        }
        let ghost id0 = id;
        let mut id = id;
        let mut ok = ok;
        let mut after_cond = false;
        // PW11: one per round, and the condition's `first_significant`.
        let ghost m0 = m.n;
        let ghost sw = sig_work(self.bodies.items@.len() as int, self.ir.nodes@.len() as int);
        proof {
            lemma_per(self.ir.nodes@.len() as int + 1, self.bodies.items@.len() as int + 2);
        }
        loop
            invariant
                self.wf(),
                m0 == old(m).n,
                sw == sig_work(self.bodies.items@.len() as int, self.ir.nodes@.len() as int),
                sw >= 0,
                !after_cond ==> m.n == m0,
                after_cond ==> m0 + 1 <= m.n <= m0 + 1 + sw,
                good ==> self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) && !after_cond,
                good ==> plain_node(self.ir.nodes@, id.spec_index() as int),
                bgood ==> id == id0 && self.bits_plain() && memo_line(nodes, memo@),
                cgood ==> id == id0 && memo_full(nodes, memo@, i0 + 1) && ca_item(nodes, kx, id),
            decreases if after_cond { 0int } else { 1int },
        {
            proof {
                // One per round, at most two.
                m.n = m.n + 1;
            }
            let mut kind = self.kind(id)?;
            if let NodeKind::Repeat(r) = kind {
                if r.min == 0 {
                    // Only a leading `.*` counts; a zero-minimum group has
                    // OP_BRAZERO first.
                    return Ok(r.max.is_none()
                        && match self.leaf(r.child)? {
                            Some(Leaf::Dot { all }) => ok && all == (line == Line::Anchored),
                            _ => false,
                        });
                }
                let child = self.kind(r.child)?;
                if self.body(r.child)?.is_none()
                    || matches!(child, NodeKind::ScriptRun { .. })
                    || (line == Line::Start && matches!(child, NodeKind::Conditional(_)))
                {
                    return Ok(false);
                }
                // A possessive repeat is wrapped in OP_ONCE unless it is
                // unlimited with a minimum of 1 (OP_BRAPOS): `(.*){1}+` is
                // not at a line start (#284).
                ok = ok && !(r.greed == Greed::Possessive && (r.min > 1 || r.max.is_some()));
                id = r.child;
                kind = child;
                if self.once_to_bra(r)? {
                    // `(?>.*)++` is OP_BRAPOS (#333).
                    return Ok(Self::memo_at(memo, id, ok));
                }
            }
            return Ok(match kind {
                NodeKind::Group(_) | NodeKind::Alternation(_) | NodeKind::Concat(_) => {
                    Self::memo_at(memo, id, ok)
                }
                NodeKind::Capture { group, .. } => {
                    Self::memo_at(memo, id, ok && !self.referenced(*group))
                }
                NodeKind::Atomic(_) => Self::memo_at(memo, id, false),
                NodeKind::Lookaround(l) if l.direction == LookDirection::Ahead && !l.negated => {
                    Self::memo_at(memo, id, false)
                }
                NodeKind::Conditional(c) => match line {
                    Line::Anchored => c.no.is_some() && Self::memo_at(memo, id, ok),
                    Line::Start => {
                        // The assertion condition and what follows it in
                        // the "yes" branch must both be at a line start;
                        // the "no" branch is not looked at.
                        let Condition::Assertion { assertion, callout } = &c.cond else {
                            return Ok(false);
                        };
                        if after_cond || !Self::memo_at(memo, *assertion, false) {
                            return Ok(false);
                        }
                        // The "yes" items follow the condition (and its
                        // callout) in the first branch.
                        let list = self.branches(Body::Cond(id))?;
                        let skip: usize = if callout.is_some() {
                            2
                        } else {
                            1
                        };
                        let first = self.branch(list, 0)?;
                        if skip > first.len() {
                            return Err(internal());
                        }
                        let yes = vstd::slice::slice_subrange(first, skip, first.len());
                        let Some(j) = self.first_significant(yes, false, Tracked(m))? else {
                            return Ok(false);
                        };
                        id = j;
                        after_cond = true;
                        continue;
                    }
                },
                NodeKind::Assertion(a) => matches!(
                    (a, line),
                    (Anchor::Circ, _)
                        | (Anchor::SubjectStart | Anchor::MatchStart, Line::Anchored)
                        | (Anchor::CircMultiline { .. }, Line::Start)
                ),
                _ => false,
            });
        }
    }

    // ---- Asserted first code unit (find_firstassertedcu) ----

    fn asserted_top(&self, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<Cu, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: within `asserted_work`, failed or not, and at least
            // the memo, one per node and the last scan when it succeeds.
            final(m).n <= old(m).n + asserted_work(self.bodies, self.ir.nodes@.len() as int),
            r is Ok ==> final(m).n >= old(m).n + 2 * self.ir.nodes@.len() + 1,
            self.plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            self.plain() ==> (r matches Ok(c) ==> !c.is_set()),
    {
        let ghost good = self.plain();
        let n = self.ir.nodes.len();
        let ghost m0 = m.n;
        let ghost aw = asr_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, n as int);
        proof {
            // The memo's entries, before it is filled.
            m.n = m.n + n as nat;
            lemma_per(n as int + 1, self.bodies.items@.len() as int + 2);
            lemma_per(self.bodies.branches@.len() as int, sig_work(self.bodies.items@.len() as int, n as int) + 1);
            assert(aw >= 1);
            lemma_scan_step(n as int, aw, 0);
        }
        let none = Cu {
            unit: 0,
            flags: REQ_NONE,
        };
        let fill = [none; 2];
        proof {
            broadcast use vstd::array::group_array_axioms;

            assert(fill[0] == none);
        }
        let mut memo: Vec<[Cu; 2]> = try_filled(n, fill)?;
        proof {
            assert forall|j: int| 0 <= j < memo@.len() implies !(#[trigger] memo@[j])[0].is_set() by {
                assert(memo@[j] == fill);
            }
        }
        // (A `for index in 0..n` loop.)
        let mut index = 0;
        while index < n
            invariant
                self.wf(),
                n == self.ir.nodes@.len(),
                index <= n,
                memo@.len() == n,
                good ==> self.plain() && memo_none(memo@),
                m0 == old(m).n,
                aw == asr_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, n as int),
                aw >= 1,
                m0 + n + index <= m.n <= m0 + n + per(index as int, 2 * aw + 1),
            decreases n - index,
        {
            let id = NodeId::new(index);
            proof {
                // One per node, and at most two scans.
                m.n = m.n + 1;
                lemma_scan_step(n as int, aw, index as int);
                lemma_scan_step(n as int, aw, index + 1);
                if good {
                    assert(plain_node(self.ir.nodes@, index as int));
                    assert(self.bodies.listed(self.ir));
                    if let Some(Body::Plain(x)) = sbody(self.ir.nodes@, index as int) {
                        lemma_sbranches_items(self.ir.nodes@, x);
                    }
                }
            }
            if let Some(body @ Body::Plain(_)) = self.body(id)? {
                let r = match self.shared(index, body)? {
                    Some(c) => match memo.get(c) {
                        Some(m) => *m,
                        None => return Err(internal()),
                    },
                    None => [
                        self.asserted(body, false, &memo, Tracked(m))?,
                        self.asserted(body, true, &memo, Tracked(m))?,
                    ],
                };
                let ghost pre = memo@;
                if let Some(slot) = memo.get_mut(index) {
                    *slot = r;
                }
                proof {
                    broadcast use vstd::array::group_array_axioms;

                    if good {
                        assert(!r[0].is_set());
                        assert forall|j: int| 0 <= j < memo@.len() implies !(#[trigger] memo@[j])[0].is_set() by {
                            if j != index {
                                assert(memo@[j] == pre[j]);
                            }
                        }
                    }
                }
            }
            index += 1;
        }
        proof {
            lemma_scan_step(n as int, aw, n as int);
            if good {
                lemma_sbranches_items(self.ir.nodes@, self.ir.root);
            }
        }
        self.asserted(Body::Plain(self.ir.root), false, &memo, Tracked(m))
    }

    fn asserted(
        &self,
        body: Body,
        inassert: bool,
        memo: &[[Cu; 2]],
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<Cu, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: one, and per branch a round and a `first_significant`.
            old(m).n + 1 <= final(m).n <= old(m).n + asr_work(
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                self.ir.nodes@.len() as int,
            ),
            self.plain() && body is Plain && body->Plain_0.spec_index() < self.ir.nodes@.len()
                && self.bodies.plain@[body->Plain_0.spec_index() as int].start != u32::MAX && (forall|i: int, j: int|
                0 <= i < sbranches(self.ir.nodes@, body->Plain_0).len() && 0 <= j < sbranches(self.ir.nodes@, body->Plain_0)[i].len()
                    ==> flat_item(self.ir.nodes@, #[trigger] sbranches(self.ir.nodes@, body->Plain_0)[i][j], body->Plain_0.spec_index() as int + 1))
                ==> ({
                &&& r is Ok
                &&& !inassert && memo_none(memo@) ==> !r->Ok_0.is_set()
            }),
    {
        let ghost good = self.plain() && body is Plain && body->Plain_0.spec_index() < self.ir.nodes@.len()
            && self.bodies.plain@[body->Plain_0.spec_index() as int].start != u32::MAX && (forall|i: int, j: int|
            0 <= i < sbranches(self.ir.nodes@, body->Plain_0).len() && 0 <= j < sbranches(self.ir.nodes@, body->Plain_0)[i].len()
                ==> flat_item(self.ir.nodes@, #[trigger] sbranches(self.ir.nodes@, body->Plain_0)[i][j], body->Plain_0.spec_index() as int + 1));
        let ghost bs = sbranches(self.ir.nodes@, body->Plain_0);
        let none = Cu {
            unit: 0,
            flags: REQ_NONE,
        };
        let mut c = none;
        // PW11: one, and `wr` per round.
        let ghost ni = self.bodies.items@.len() as int;
        let ghost nb = self.bodies.branches@.len() as int;
        let ghost nn = self.ir.nodes@.len() as int;
        let ghost wr = sig_work(ni, nn) + 1;
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            lemma_per(nn + 1, ni + 2);
            lemma_per(0, wr);
            lemma_per(nb, wr);
        }
        // (A `for i in 0..list.len()` loop.)
        let list = self.branches(body)?;
        let n = list.len();
        proof {
            assert(n <= self.bodies.branches@.len());
        }
        let mut k = 0;
        while k < n
            invariant
                self.wf(),
                k <= n,
                n == list.spec_len(),
                n <= nb,
                ni == self.bodies.items@.len(),
                nb == self.bodies.branches@.len(),
                nn == self.ir.nodes@.len(),
                wr == sig_work(ni, nn) + 1,
                wr >= 1,
                m0 == old(m).n,
                m0 + 1 + k <= m.n <= m0 + 1 + per(k as int, wr),
                self.bodies.list_ok(list),
                good ==> self.plain() && bview_of(self.bodies, list) == bs,
                good && !inassert && memo_none(memo@) ==> !c.is_set(),
            decreases n - k,
        {
            proof {
                // One per round; the round's call is within `wr`.
                m.n = m.n + 1;
                lemma_per(k as int, wr);
                lemma_per_mono(k + 1, wr, nb, wr);
            }
            let items = self.branch(list, k)?;
            proof {
                if good {
                    assert(items@ == bs[k as int]);
                    assert forall|j: int| 0 <= j < items@.len() implies flat_item(
                        self.ir.nodes@,
                        #[trigger] items@[j],
                        self.ir.nodes@.len() as int,
                    ) by {
                        assert(items@[j] == bs[k as int][j]);
                        assert(flat_item(self.ir.nodes@, bs[k as int][j], body->Plain_0.spec_index() as int + 1));
                    }
                }
            }
            k += 1;
            let Some(id) = self.first_significant(items, true, Tracked(m))? else {
                return Ok(none);
            };
            let d = self.asserted_item(id, inassert, memo)?;
            if !d.is_set() {
                return Ok(none);
            }
            if !c.is_set() {
                c = d;
            } else if c != d {
                return Ok(none);
            }
        }
        proof {
            lemma_per_mono(k as int, wr, nb, wr);
        }
        Ok(c)
    }

    fn asserted_item(
        &self,
        id: NodeId,
        inassert: bool,
        memo: &[[Cu; 2]],
    ) -> (r: Result<Cu, CompileError>)
        requires
            self.wf(),
        ensures
            self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) ==> ({
                &&& r is Ok
                &&& !inassert && memo_none(memo@) ==> !r->Ok_0.is_set()
            }),
    {
        proof {
            if self.plain() && flat_item(self.ir.nodes@, id, self.ir.nodes@.len() as int) {
                let ii = id.spec_index() as int;
                assert(plain_node(self.ir.nodes@, ii));
                assert(children_below(&self.ir.nodes@[ii].kind, ii));
            }
        }
        let none = Cu {
            unit: 0,
            flags: REQ_NONE,
        };
        let (target, min, max, bra) = match self.kind(id)? {
            NodeKind::Repeat(r) => (r.child, r.min, r.max, self.once_to_bra(r)?),
            _ => (id, 1, Some(1), false),
        };
        if min == 0 {
            return Ok(none);
        }
        let unlimited = max.is_none();
        let kind = self.kind(target)?;
        let plain = bra
            || matches!(
                kind,
                NodeKind::Group(_) | NodeKind::Alternation(_) | NodeKind::Concat(_)
            );
        Ok(match kind {
            _ if plain => {
                // An unlimited repeat of a group that can match empty is
                // OP_SBRA, which the scan does not enter (unless the
                // possessive copies are wrapped in OP_ONCE).
                if unlimited && min == 1 && self.group_facts(target)?.ret < 0 {
                    none
                } else {
                    memo_cu(memo, target, inassert)
                }
            }
            NodeKind::Capture { .. } | NodeKind::Atomic(_) | NodeKind::ScriptRun { .. } => {
                memo_cu(memo, target, inassert)
            }
            NodeKind::Lookaround(l) if l.direction == LookDirection::Ahead && !l.negated => {
                memo_cu(memo, target, true)
            }
            _ => match self.leaf(target)? {
                Some(Leaf::Char { c, caseless }) if inassert => {
                    let (unit, _, _) = self.units(c);
                    // A caseless code unit that may be part of a longer
                    // character is refused, with or without UTF: from 0x80
                    // in the 8-bit library (#273), a surrogate in the
                    // 16-bit one.
                    let multi = match self.width {
                        Width::W8 => unit >= 0x80,
                        Width::W16 => (0xd800..=0xdfff).contains(&unit),
                        Width::W32 => false,
                    };
                    if caseless && multi {
                        none
                    } else {
                        Cu {
                            unit,
                            flags: if caseless { REQ_CASELESS } else { 0 },
                        }
                    }
                }
                _ => none,
            },
        })
    }

    // ---- Start bitmap (set_start_bits) ----

    #[verifier::spinoff_prover]
    fn start_bits(&self, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<GroupBits, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: within `bits_work`, failed or not, and at least the
            // memo, one per node and the last scan when it succeeds.
            final(m).n <= old(m).n + bits_work(self.bodies, self.ir.nodes@.len() as int, self.cls()),
            r is Ok ==> final(m).n >= old(m).n + 2 * self.ir.nodes@.len() + 1,
            self.bits_plain() ==> (r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED),
            self.bits_plain() ==> (r matches Ok(g) ==> gb_is(g, sb_body(self.ir.nodes@, self.ir.root))),
    {
        let ghost good = self.bits_plain();
        let ghost nodes = self.ir.nodes@;
        let n = self.ir.nodes.len();
        let ghost m0 = m.n;
        let ghost bw = brs_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, self.cls());
        proof {
            // The memo's entries, before it is reserved.
            m.n = m.n + n as nat;
            lemma_bits_mono(
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                n as int,
                self.cls(),
                self.cls(),
            );
            lemma_sbits_step(n as int, bw, 0);
        }
        let mut memo: Vec<Option<GroupBits>> = filled(n, None)?;
        // (A `for index in 0..n` loop.)
        let mut index = 0;
        while index < n
            invariant
                self.wf(),
                n == nodes.len(),
                nodes == self.ir.nodes@,
                index <= n,
                memo@.len() == n,
                good ==> self.bits_plain() && memo_ok(nodes, memo@, index as int),
                m0 == old(m).n,
                bw == brs_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, self.cls()),
                bw >= 1,
                m0 + n + index <= m.n <= m0 + n + per(index as int, bw + 1),
            decreases n - index,
        {
            let id = NodeId::new(index);
            proof {
                // One per node, and at most one scan.
                m.n = m.n + 1;
                lemma_sbits_step(n as int, bw, index as int);
                lemma_sbits_step(n as int, bw, index + 1);
                if good {
                    assert(plain_node(nodes, index as int));
                    assert(children_below(&nodes[index as int].kind, index as int));
                }
            }
            if let Some(body) = self.body(id)? {
                let r = self.bits_entry(index, id, body, &memo, Tracked(m))?;
                let ghost pre = memo@;
                if let Some(slot) = memo.get_mut(index) {
                    *slot = Some(r);
                }
                proof {
                    if good {
                        assert(memo@ == pre.update(index as int, Some(r)));
                        lemma_memo_next(nodes, pre, index as int, Some(r));
                    }
                }
            } else {
                proof {
                    if good {
                        assert(memo@.update(index as int, memo@[index as int]) =~= memo@);
                        lemma_memo_next(nodes, memo@, index as int, memo@[index as int]);
                    }
                }
            }
            index += 1;
        }
        proof {
            lemma_sbits_step(n as int, bw, n as int);
            if good {
                lemma_sbranches_items(nodes, self.ir.root);
                lemma_items_ok(nodes, self.ir.root, n as int);
            }
        }
        self.bits_branches(self.branches(Body::Plain(self.ir.root))?, &memo, Ghost(self.ir.root), Ghost(n as int), Tracked(m))
    }

    /// `start_bits`' memo entry for node `index` (`id`), whose body is
    /// `body`: an earlier node's with the same body, or its own.
    fn bits_entry(
        &self,
        index: usize,
        id: NodeId,
        body: Body,
        memo: &[Option<GroupBits>],
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<GroupBits, CompileError>)
        requires
            self.wf(),
            id.spec_index() == index,
        ensures
            // PW11: at most one `bits_branches`.
            old(m).n <= final(m).n <= old(m).n + brs_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, self.cls()),
            self.bits_plain() && memo_ok(self.ir.nodes@, memo@, index as int) && index < self.ir.nodes@.len() && sbody(
                self.ir.nodes@,
                index as int,
            ) == Some(body) ==> (r matches Ok(g) && gb_is(g, sb_body(self.ir.nodes@, body->Plain_0))),
    {
        let ghost nodes = self.ir.nodes@;
        let ghost good = self.bits_plain() && memo_ok(nodes, memo@, index as int) && index < nodes.len() && sbody(nodes, index as int)
            == Some(body);
        proof {
            lemma_bits_mono(
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                0,
                self.cls(),
                self.cls(),
            );
            if good {
                assert(plain_node(nodes, index as int));
                assert(children_below(&nodes[index as int].kind, index as int));
            }
        }
        let lookbehind = match self.kind(id)? {
            NodeKind::Lookaround(l) => l.direction == LookDirection::Behind,
            _ => false,
        };
        let ghost x = body->Plain_0;
        match self.shared(index, body)? {
            Some(c) if !lookbehind => {
                proof {
                    if good {
                        assert(sbody(nodes, c as int) == Some(Body::Plain(NodeId::spec_new(c))));
                        NodeId::lemma_index(x, c);
                    }
                }
                match memo.get(c) {
                    Some(Some(r)) => Ok(*r),
                    _ => Err(internal()),
                }
            },
            _ => {
                proof {
                    if good {
                        lemma_body_items(nodes, index as int, x);
                        lemma_items_ok(nodes, x, index as int);
                    }
                }
                self.bits_body(id, body, memo, Ghost(index as int), Tracked(m))
            },
        }
    }

    /// set_start_bits() on a group bracket.
    fn bits_body(
        &self,
        id: NodeId,
        body: Body,
        memo: &[Option<GroupBits>],
        Ghost(lim): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<GroupBits, CompileError>)
        requires
            self.wf(),
        ensures
            // PW11: at most one `bits_branches`.
            old(m).n <= final(m).n <= old(m).n + brs_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, self.cls()),
            self.bits_plain() && memo_ok(self.ir.nodes@, memo@, lim) && lim <= self.ir.nodes@.len() && id.spec_index()
                < self.ir.nodes@.len() && sbody(self.ir.nodes@, id.spec_index() as int) == Some(body) && body is Plain
                && items_ok(self.ir.nodes@, body->Plain_0, lim) ==> (r matches Ok(g) && gb_is(
                g,
                sb_body(self.ir.nodes@, body->Plain_0),
            )),
    {
        let ghost good = self.bits_plain() && memo_ok(self.ir.nodes@, memo@, lim) && lim <= self.ir.nodes@.len()
            && id.spec_index() < self.ir.nodes@.len() && sbody(self.ir.nodes@, id.spec_index() as int) == Some(body)
            && body is Plain && items_ok(self.ir.nodes@, body->Plain_0, lim);
        proof {
            lemma_bits_mono(
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                self.bodies.items@.len() as int,
                self.bodies.branches@.len() as int,
                0,
                self.cls(),
                self.cls(),
            );
            if good {
                assert(plain_node(self.ir.nodes@, id.spec_index() as int));
                assert(self.bodies.listed(self.ir));
            }
        }
        let fail = GroupBits {
            rc: Ssb::Fail,
            bits: [0; 32],
            calls: 1,
        };
        match body {
            Body::Cond(_) => {
                // Entered only through OP_BRAZERO: the condition is the
                // first item, and only an assertion condition is skipped.
                let NodeKind::Conditional(c) = self.kind(id)? else {
                    return Err(internal());
                };
                if !matches!(c.cond, Condition::Assertion { .. }) {
                    return Ok(fail);
                }
                self.bits_branches(self.branches(body)?, memo, Ghost(id), Ghost(lim), Tracked(m))
            }
            Body::Plain(_) => {
                // (A let chain.)
                if let NodeKind::Lookaround(l) = self.kind(id)? {
                    if l.direction == LookDirection::Behind && l.length.is_some_and(|len| len.max > 0) {
                        // Each branch starts with OP_REVERSE.
                        return Ok(fail);
                    }
                }
                if let NodeKind::ScanSubstring { .. } = self.kind(id)? {
                    // Entered only through OP_BRAZERO: the first branch
                    // starts with the list's OP_CREF items.
                    return Ok(fail);
                }
                self.bits_branches(self.branches(body)?, memo, Ghost(body->Plain_0), Ghost(lim), Tracked(m))
            }
        }
    }

    /// set_start_bits() over a body's branches. (`x` names the body and
    /// `lim` bounds its items, for the proof.)
    #[verifier::allow_complex_invariants]
    #[verifier::spinoff_prover]
    fn bits_branches(
        &self,
        branches: List,
        memo: &[Option<GroupBits>],
        Ghost(x): Ghost<NodeId>,
        Ghost(lim): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<GroupBits, CompileError>)
        requires
            self.wf(),
            self.bodies.list_ok(branches),
        ensures
            // PW11: one, and per branch one and its rounds over the items.
            old(m).n + 1 <= final(m).n <= old(m).n + brs_work(self.bodies.items@.len() as int, self.bodies.branches@.len() as int, self.cls()),
            self.bits_plain() && memo_ok(self.ir.nodes@, memo@, lim) && lim <= self.ir.nodes@.len() && x.spec_index()
                < self.ir.nodes@.len() && bview_of(self.bodies, branches) == sbranches(self.ir.nodes@, x) && items_ok(
                self.ir.nodes@,
                x,
                lim,
            ) ==> (r matches Ok(g) && gb_is(g, sb_body(self.ir.nodes@, x))),
    {
        let ghost nodes = self.ir.nodes@;
        let ghost good = self.bits_plain() && memo_ok(nodes, memo@, lim) && lim <= nodes.len() && x.spec_index() < nodes.len()
            && bview_of(self.bodies, branches) == sbranches(nodes, x) && items_ok(nodes, x, lim);
        let ghost k = x.spec_index() as int;
        let ghost bs = sbranches(nodes, x);
        let mut out = GroupBits {
            rc: Ssb::Done,
            bits: [0; 32],
            calls: 1,
        };
        let ghost mut so = sb_init();
        proof {
            broadcast use vstd::array::group_array_axioms;

            assert forall|i: int| 0 <= i < 32 implies #[trigger] out.bits[i] == 0 by {}
            lemma_zero_bits(out.bits);
        }
        // PW11: one, and `wb` per branch.
        let ghost ni = self.bodies.items@.len() as int;
        let ghost nbp = self.bodies.branches@.len() as int;
        let ghost w = bround_work(ni, self.cls());
        let ghost wb = bbranch_work(ni, self.cls());
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            lemma_bits_mono(ni, nbp, ni, nbp, 0, self.cls(), self.cls());
            lemma_per(0, wb);
            lemma_per(nbp, wb);
        }
        let last = branches.len().saturating_sub(1);
        // (A `for bi in 0..branches.len()` loop.)
        let nb = branches.len();
        proof {
            assert(nb <= nbp);
        }
        let mut bi = 0;
        while bi < nb
            invariant
                nb <= nbp,
                ni == self.bodies.items@.len(),
                nbp == self.bodies.branches@.len(),
                w == bround_work(ni, self.cls()),
                wb == bbranch_work(ni, self.cls()),
                wb >= 1,
                m0 == old(m).n,
                m0 + 1 + bi <= m.n <= m0 + 1 + per(bi as int, wb),
                self.wf(),
                self.bodies.list_ok(branches),
                nb == branches.spec_len(),
                nb == bview_of(self.bodies, branches).len(),
                bi <= nb,
                last == if nb == 0 { 0 } else { nb - 1 },
                good ==> self.bits_plain() && memo_ok(nodes, memo@, lim) && items_ok(nodes, x, lim) && bs.len() == nb,
                good ==> gb_is(out, so) && (so.rc == Ssb::Done || so.rc == Ssb::Continue),
                good ==> sb_body(nodes, x) == sb_brs(nodes, k, bs, bi as int, so),
            decreases nb - bi,
        {
            proof {
                // One per branch; its rounds are within `wb`.
                m.n = m.n + 1;
                lemma_per(bi as int, wb);
                lemma_per_mono(bi + 1, wb, nbp, wb);
                lemma_per(ni + 1, w);
            }
            let ghost mb = m.n;
            let items = self.branch(branches, bi)?;
            let ghost sb0 = so;
            proof {
                if good {
                    assert(items@ == bs[bi as int]);
                }
            }
            // Built when a positive lookahead needs it.
            let mut next: Option<Vec<(usize, Option<NodeId>)>> = None;
            let mut i = 0;
            loop
                invariant_except_break
                    good ==> gb_is(out, so) && so.rc == sb0.rc,
                    good ==> sb_items(nodes, k, items@, 0, sb0) == sb_items(nodes, k, items@, i as int, so),
                    mb <= m.n <= mb + per(i as int, w),
                invariant
                    items@.len() <= ni,
                    ni == self.bodies.items@.len(),
                    nbp == self.bodies.branches@.len(),
                    w == bround_work(ni, self.cls()),
                    wb == bbranch_work(ni, self.cls()),
                    m0 == old(m).n,
                    m0 + 1 + bi + 1 <= mb,
                    mb + per(ni + 1, w) <= m0 + 1 + per(bi + 1, wb),
                    per(bi + 1, wb) <= per(nbp, wb),
                    i <= items.len(),
                    next_ok_opt(next, items@.len() as int),
                    bi < nb,
                    good ==> self.bits_plain() && memo_ok(nodes, memo@, lim) && items_ok(nodes, x, lim) && items@ == bs[bi as int],
                    good ==> (sb0.rc == Ssb::Done || sb0.rc == Ssb::Continue),
                ensures
                    good ==> gb_is(out, so) && (so.rc == Ssb::Done || so.rc == Ssb::Continue),
                    good ==> sb_brs(nodes, k, bs, bi as int, sb0) == sb_brs(nodes, k, bs, bi + 1, so),
                    mb <= m.n <= mb + per(ni + 1, w),
                decreases items@.len() + 1 - i,
            {
                proof {
                    // One per round; the round's `bits_item` is within `w`.
                    m.n = m.n + 1;
                    lemma_per(i as int, w);
                    lemma_per_mono(i + 1, w, ni + 1, w);
                }
                let Some(&id) = items.get(i) else {
                    proof {
                        if good {
                            assert(sb_items(nodes, k, items@, i as int, so) == (so, 0u8));
                        }
                    }
                    // OP_ALT or OP_KET: nothing mandatory in this branch.
                    if bi == last {
                        out.rc = Ssb::Continue;
                        proof {
                            if good {
                                let s2 = Sb { rc: Ssb::Continue, bits: so.bits, calls: so.calls };
                                assert(sb_brs(nodes, k, bs, bi + 1, s2) == s2);
                            }
                        }
                        return Ok(out);
                    }
                    out.rc = Ssb::Continue;
                    proof {
                        so = Sb { rc: Ssb::Continue, bits: so.bits, calls: so.calls };
                    }
                    break;
                };
                proof {
                    if good {
                        assert(id == bs[bi as int][i as int]);
                        assert(items_ok(nodes, x, lim));
                    }
                }
                let ghost so1 = so;
                proof {
                    // One per call of `bits_item`.
                    m.n = m.n + 1;
                }
                match self.bits_item(items, &mut next, i, id, &mut out, memo, Ghost(k), Ghost(lim), Ghost(so1), Tracked(m))? {
                    Step::Next => {
                        proof {
                            so = sb_item(nodes, k, id, so1).0;
                        }
                        i += 1
                    },
                    Step::Jump(j) => {
                        proof {
                            lemma_per_mono(i + 1, w, j as int, w);
                        }
                        i = j
                    },
                    Step::Stop => {
                        proof {
                            so = sb_item(nodes, k, id, so1).0;
                        }
                        break
                    },
                    Step::Fail => {
                        out.rc = Ssb::Fail;
                        return Ok(out);
                    },
                }
            }
            bi += 1;
        }
        proof {
            lemma_per_mono(bi as int, wb, nbp, wb);
            if good {
                assert(sb_brs(nodes, k, bs, bi as int, so) == so);
                assert(sb_body(nodes, x) == so);
            }
        }
        // A branch that set mandatory bits keeps the earlier yield.
        if matches!(out.rc, Ssb::Continue) {
            return Ok(out);
        }
        out.rc = Ssb::Done;
        proof {
            if good {
                assert(so.rc == Ssb::Done);
                assert(holds(out.bits, so.bits));
                assert(gb_is(out, so));
            }
        }
        Ok(out)
    }

    /// Calls set_start_bits() on group `id` from inside `out`'s scan.
    fn bits_call(
        &self,
        id: NodeId,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
    ) -> (r: Result<Ssb, CompileError>)
        requires
            self.wf(),
        ensures
            final(out).rc == old(out).rc,
            id.spec_index() < memo@.len() && memo@[id.spec_index() as int] is Some ==> ({
                let g = memo@[id.spec_index() as int]->0;
                &&& r == Ok::<Ssb, CompileError>(g.rc)
                &&& final(out).calls == sat(old(out).calls, g.calls)
                &&& forall|x: u32| #[trigger] bit_set(final(out).bits, x) <==> bit_set(old(out).bits, x) || bit_set(g.bits, x)
            }),
    {
        // (A `.copied().flatten().ok_or_else(..)`.)
        let g = match memo.get(id.index()) {
            Some(Some(g)) => *g,
            _ => return Err(internal()),
        };
        let ghost b0 = out.bits;
        // (A `for (o, b) in out.bits.iter_mut().zip(g.bits.iter())` loop.)
        let mut k = 0;
        while k < out.bits.len()
            invariant
                k <= 32,
                forall|j: int| 0 <= j < k ==> #[trigger] out.bits[j] == b0[j] | g.bits[j],
                forall|j: int| k <= j < 32 ==> #[trigger] out.bits[j] == b0[j],
                out.rc == old(out).rc,
                out.calls == old(out).calls,
            decreases 32 - k,
        {
            out.bits[k] |= g.bits[k];
            k += 1;
        }
        out.calls = sat_add(out.calls, g.calls);
        proof {
            broadcast use vstd::array::group_array_axioms;

            assert forall|x: u32| #[trigger] bit_set(out.bits, x) <==> bit_set(b0, x) || bit_set(g.bits, x) by {
                if x < 256 {
                    assert(x >> 3 < 32 && x & 7 < 8) by (bit_vector)
                        requires
                            x < 256,
                    ;
                    let j = (x >> 3) as int;
                    let a = b0[j];
                    let b = g.bits[j];
                    assert(out.bits[j] == a | b);
                    assert(((a | b) & (1u8 << (x & 7)) != 0) == ((a & (1u8 << (x & 7)) != 0) || (b & (1u8 << (x & 7)) != 0)))
                        by (bit_vector)
                        requires
                            x & 7 < 8,
                    ;
                }
            }
        }
        Ok(g.rc)
    }

    // The bound, the memo's limit and the bits so far are ghost.
    #[allow(clippy::too_many_arguments)]
    #[verifier::spinoff_prover]
    fn bits_item(
        &self,
        items: &[NodeId],
        next: &mut Option<Vec<(usize, Option<NodeId>)>>,
        i: usize,
        id: NodeId,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
        Ghost(k): Ghost<int>,
        Ghost(lim): Ghost<int>,
        Ghost(so): Ghost<Sb>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<Step, CompileError>)
        requires
            self.wf(),
            next_ok_opt(*old(next), items@.len() as int),
            i < items@.len(),
            items@.len() <= self.bodies.items@.len(),
        ensures
            // PW11: at most one `next_significant`, or one leaf's loops
            // in its class's size (the call's own step is its caller's,
            // for this function's rlimit share).
            old(m).n <= final(m).n <= old(m).n + nsig_work(self.bodies.items@.len() as int) + self.cls(),
            next_ok_opt(*final(next), items@.len() as int),
            r matches Ok(Step::Jump(j)) ==> i < j <= items@.len(),
            self.bits_plain() && memo_ok(self.ir.nodes@, memo@, lim) && lim <= self.ir.nodes@.len() && flat_item(
                self.ir.nodes@,
                id,
                lim,
            ) && id.spec_index() <= k && (self.ir.nodes@[id.spec_index() as int].kind is Alternation ==> id.spec_index() < k)
                && gb_is(*old(out), so) ==> ({
                let (s2, st) = sb_item(self.ir.nodes@, k, id, so);
                &&& r == Ok::<Step, CompileError>(st)
                &&& gb_is(*final(out), s2)
            }),
    {
        let ghost nodes = self.ir.nodes@;
        let ghost good = self.bits_plain() && memo_ok(nodes, memo@, lim) && lim <= nodes.len() && flat_item(nodes, id, lim)
            && id.spec_index() <= k && (nodes[id.spec_index() as int].kind is Alternation ==> id.spec_index() < k) && gb_is(
            *old(out),
            so,
        );
        let ghost b0 = out.bits;
        let node = self.ir.get(id).ok_or_else(internal)?;
        let (target, min, max, possessive) = match &node.kind {
            NodeKind::Repeat(r) => (r.child, r.min, r.max, r.greed == Greed::Possessive),
            _ => (id, 1, Some(1), false),
        };
        let ghost t = target.spec_index() as int;
        proof {
            if good {
                let ii = id.spec_index() as int;
                assert(plain_node(nodes, ii));
                assert(children_below(&nodes[ii].kind, ii));
                assert(leaf_ok(self.leaves@[t], nodes[t]));
                assert(cls_leaf(self.leaves@[t], nodes[t]));
                if nodes[ii].kind is Repeat {
                    assert(plain_node(nodes, t));
                }
            }
        }
        let repeated = !(min == 1 && max == Some(1));
        // Upstream ignores any repeat of a group whose condition is always
        // false and that has one branch, `{0}` included: its OP_COND stays
        // in place and gives no bits (#379).
        if self.is_false_cond(target)? {
            return Ok(Step::Fail);
        }
        if max == Some(0) {
            // x{0} is omitted; a group gets OP_SKIPZERO.
            return Ok(Step::Next);
        }
        // What follows a single-character item: continue after a zero
        // minimum, stop otherwise.
        let after = if min == 0 { Step::Next } else { Step::Stop };
        if let Some(leaf) = self.leaf(target)? {
            return Ok(match leaf {
                Leaf::Char { c, caseless } => {
                    self.set_table_bit(&mut out.bits, c, caseless);
                    proof {
                        if good {
                            lemma_char_leaf(nodes[t], leaf, self.fcc@);
                        }
                    }
                    after
                }
                Leaf::CaseSet(members) => {
                    if min == 0 {
                        // OP_TYPESTAR with a property: no bits.
                        return Ok(Step::Fail);
                    }
                    self.case_set_bits(&mut out.bits, members, Ghost(t), Tracked(m));
                    Step::Stop
                }
                Leaf::Class(set, esc) => match esc {
                    Some(Esc::NotH | Esc::NotV) => Step::Fail,
                    Some(Esc::H) => {
                        self.hspace_bits(&mut out.bits);
                        after
                    }
                    Some(Esc::V) => {
                        self.vspace_bits(&mut out.bits);
                        after
                    }
                    Some(Esc::Type(cbit)) => {
                        self.type_bits(&mut out.bits, cbit);
                        proof {
                            if good {
                                // Only `\d`'s leaf is a type's here.
                                lemma_dig_leaf(nodes[t]);
                            }
                        }
                        after
                    }
                    Some(Esc::NotType(cbit)) => {
                        self.nottype_bits(&mut out.bits, cbit);
                        after
                    }
                    None => {
                        if !self.class_leaf_bits(&mut out.bits, target, set, Tracked(m)) {
                            return Ok(Step::Fail);
                        }
                        proof {
                            if good {
                                lemma_class_leaf(nodes[t], leaf);
                            }
                        }
                        after
                    }
                },
                Leaf::AnyNl => {
                    self.vspace_bits(&mut out.bits);
                    after
                }
                Leaf::Empty => after,
                Leaf::NotChar
                | Leaf::Eclass
                | Leaf::Dot { .. }
                | Leaf::AnyByte
                | Leaf::Prop
                | Leaf::Extuni => Step::Fail,
            });
        }
        let kind = self.kind(target)?;
        if self.is_fail_assert(target)? && !repeated {
            return Ok(Step::Fail);
        }
        Ok(match kind {
            NodeKind::Assertion(Anchor::Circ | Anchor::WordBoundary { .. })
            | NodeKind::Callout(_) => Step::Next,
            NodeKind::Group(_)
            | NodeKind::Capture { .. }
            | NodeKind::Atomic(_)
            | NodeKind::ScriptRun { .. }
            | NodeKind::Alternation(_)
            | NodeKind::Concat(_)
            | NodeKind::Lookaround(_)
            | NodeKind::ScanSubstring { .. }
            | NodeKind::Conditional(_) => {
                if min == 0 {
                    // A conditional group repeated `{0,n}` (n > 1) has its
                    // copies in an OP_BRA, and one repeated `*+` is wrapped
                    // in an OP_BRAPOS or OP_SBRAPOS: either way the scan
                    // enters a bracket whose first item is the OP_COND or
                    // OP_SCOND, which gives no bits (#379).
                    if matches!(kind, NodeKind::Conditional(_))
                        && match max {
                            Some(m) => m > 1,
                            None => possessive,
                        }
                    {
                        return Ok(Step::Fail);
                    }
                    // OP_BRAZERO: the bracket's bits, then carry on.
                    return self.bits_opt_item(
                        id,
                        target,
                        out,
                        memo,
                        Ghost(k),
                        Ghost(lim),
                        Ghost(so),
                    );
                }
                // An assertion repeated with no maximum is repeated
                // `min + 1` times upstream. A varying repeat is the `min`
                // copies, then OP_BRAZERO copies, which are not mandatory
                // items after a positive lookahead and give the bracket's
                // bits (#327). A repeat written possessive is wrapped in
                // OP_ONCE, where nothing follows the assertion.
                let varying = max != Some(min);
                let once = self.written.get(id);
                // (The positive lookahead arm's jump, taken before the match
                // on `kind`, which a positive lookahead reaches only in that
                // arm.)
                let ahead = match kind {
                    NodeKind::Lookaround(l) => l.direction == LookDirection::Ahead && !l.negated,
                    _ => false,
                };
                if ahead && !varying && !once {
                    if let Some(j) = self.lookahead_jump(items, next, i, Tracked(m))? {
                        return Ok(Step::Jump(j));
                    }
                }
                let step = match kind {
                    NodeKind::Conditional(_) => Step::Fail,
                    NodeKind::Lookaround(l)
                        if l.direction == LookDirection::Ahead && !l.negated =>
                    {
                        self.bits_group_step(target, out, memo, 1, Some(1), false)?
                    }
                    NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. } => Step::Next,
                    _ => {
                        let copies = if repeated { min } else { 1 };
                        proof {
                            if good {
                                let ii = id.spec_index() as int;
                                assert(!(nodes[ii].kind is Repeat));
                                assert(target == id && min == 1 && max == Some(1u32));
                                assert(!repeated && !possessive);
                                assert(sbody(nodes, ii) is Some);
                                assert(memo@[ii] is Some);
                            }
                        }
                        let ghost o0 = *out;
                        let st = self.bits_group_step(target, out, memo, copies, max, possessive);
                        proof {
                            if good {
                                let ii = id.spec_index() as int;
                                NodeId::lemma_index_max(id);
                                NodeId::lemma_index(id, ii as usize);
                                let y = sbody(nodes, ii)->0->Plain_0;
                                assert(nodes[ii].kind is Alternation ==> y == id);
                                let sb = sb_body(nodes, y);
                                assert(sb_item(nodes, k, id, so) == sb_group(so, sb));
                                let g = memo@[ii]->0;
                                assert(gb_is(g, sb));
                                let s2 = sb_group(so, sb).0;
                                assert forall|x: u32| #[trigger] bit_set(out.bits, x) <==> s2.bits.contains(x) by {
                                    assert(bit_set(out.bits, x) <==> bit_set(o0.bits, x) || bit_set(g.bits, x));
                                }
                                assert(s2.bits.contains(0) == (so.bits.contains(0) || sb.bits.contains(0)));
                            }
                        }
                        return st;
                    }
                };
                if varying && matches!(step, Step::Next) {
                    // The OP_BRAZERO copy of the assertion.
                    match self.bits_call(target, out, memo)? {
                        Ssb::Fail => Step::Fail,
                        _ => Step::Next,
                    }
                } else {
                    step
                }
            }
            _ => Step::Fail,
        })
    }

    /// After a positive lookahead at `i`: where the scan continues, if the
    /// next significant item sets a mandatory character
    /// ([`after_assertion`](Self::after_assertion)), building the branch's
    /// table of next items the first time.
    fn lookahead_jump(
        &self,
        items: &[NodeId],
        next: &mut Option<Vec<(usize, Option<NodeId>)>>,
        i: usize,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<Option<usize>, CompileError>)
        requires
            self.wf(),
            next_ok_opt(*old(next), items@.len() as int),
            i < items@.len(),
            items@.len() <= self.bodies.items@.len(),
        ensures
            // PW11: at most one `next_significant`.
            old(m).n <= final(m).n <= old(m).n + nsig_work(self.bodies.items@.len() as int),
            next_ok_opt(*final(next), items@.len() as int),
            r matches Ok(Some(j)) ==> i < j <= items@.len(),
    {
        if next.is_none() {
            *next = Some(self.next_significant(items, Tracked(m))?);
        }
        let nx = match &*next {
            Some(v) => v.as_slice(),
            None => return Err(internal()),
        };
        if let Some(j) = self.after_assertion(nx, i)? {
            assert(i < j <= nx@.len() - 1);
            return Ok(Some(j));
        }
        Ok(None)
    }

    /// A bracket item: its bits, then stop (DONE) or carry on (CONTINUE).
    /// `copies` is how many times upstream scans it in a row (repeat
    /// copies), up to `max` times, written possessive or not: the nested
    /// OP_BRAZERO copies past `copies` and the OP_ONCE around them
    /// ([`rep_extra`]) are charged by
    /// [`charge_copies`](Self::charge_copies) (#1976).
    fn bits_group_step(
        &self,
        id: NodeId,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
        copies: u32,
        max: Option<u32>,
        possessive: bool,
    ) -> (r: Result<Step, CompileError>)
        requires
            self.wf(),
        ensures
            !(r matches Ok(Step::Jump(_))),
            final(out).rc == old(out).rc,
            copies == 1 && max == Some(1u32) && !possessive && id.spec_index() < memo@.len() && memo@[id.spec_index() as int] is Some ==> ({
                let g = memo@[id.spec_index() as int]->0;
                &&& r is Ok
                &&& r->Ok_0 == match g.rc {
                    Ssb::Done => Step::Stop,
                    Ssb::Continue => Step::Next,
                    Ssb::Fail => Step::Fail,
                }
                &&& final(out).calls == sat(old(out).calls, g.calls)
                &&& forall|x: u32| #[trigger] bit_set(final(out).bits, x) <==> bit_set(old(out).bits, x) || bit_set(g.bits, x)
            }),
    {
        let rc = self.bits_call(id, out, memo)?;
        let (opt, wrap) = rep_extra(copies, max, possessive);
        if copies != 1 || opt != 0 || wrap != 0 {
            self.charge_copies(id, rc, out, memo, copies, opt, wrap)?;
        }
        Ok(match rc {
            Ssb::Done => Step::Stop,
            Ssb::Continue => Step::Next,
            Ssb::Fail => Step::Fail,
        })
    }

    /// [`bits_item`](Self::bits_item) for item `id`, bracket `target`
    /// repeated with a zero minimum: OP_BRAZERO, the bracket's bits, then
    /// carry on, and the calls of the repeat's other copies
    /// ([`bits_zero_rep`](Self::bits_zero_rep), #1976). A plain item's (a
    /// greedy `?`, [`opt_node`]) is the bracket's scan alone.
    // The bound, the memo's limit and the bits so far are ghost.
    #[allow(clippy::too_many_arguments)]
    fn bits_opt_item(
        &self,
        id: NodeId,
        target: NodeId,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
        Ghost(k): Ghost<int>,
        Ghost(lim): Ghost<int>,
        Ghost(so): Ghost<Sb>,
    ) -> (r: Result<Step, CompileError>)
        requires
            self.wf(),
            id.spec_index() < self.ir.nodes@.len(),
            self.ir.nodes@[id.spec_index() as int].kind matches NodeKind::Repeat(rp) && rp.child == target,
            target.spec_index() < self.leaves@.len() ==> self.leaves@[target.spec_index() as int] is None,
        ensures
            !(r matches Ok(Step::Jump(_))),
            self.bits_plain() && memo_ok(self.ir.nodes@, memo@, lim) && lim <= self.ir.nodes@.len() && flat_item(
                self.ir.nodes@,
                id,
                lim,
            ) && id.spec_index() <= k && gb_is(*old(out), so) ==> ({
                let (s2, st) = sb_item(self.ir.nodes@, k, id, so);
                &&& r == Ok::<Step, CompileError>(st)
                &&& gb_is(*final(out), s2)
            }),
    {
        let ghost nodes = self.ir.nodes@;
        let ghost good = self.bits_plain() && memo_ok(nodes, memo@, lim) && lim <= nodes.len() && flat_item(nodes, id, lim)
            && id.spec_index() <= k && gb_is(*old(out), so);
        let ghost ii = id.spec_index() as int;
        let ghost t = target.spec_index() as int;
        let ghost o0 = *out;
        proof {
            if good {
                assert(plain_node(nodes, ii));
                assert(children_below(&nodes[ii].kind, ii));
                assert(t < ii);
                assert(leaf_ok(self.leaves@[t], nodes[t]));
                assert(!plain_leaf(&nodes[t].kind));
                assert(opt_node(nodes, ii));
                assert(children_below(&nodes[t].kind, t));
                assert(sbody(nodes, t) is Some);
                assert(memo@[t] is Some);
            }
        }
        let rc = self.bits_call(target, out, memo)?;
        if !matches!(rc, Ssb::Fail) {
            self.bits_zero_rep(id, rc, out, memo)?;
        }
        proof {
            if good {
                let c = match nodes[t].kind {
                    NodeKind::Group(c) => c,
                    NodeKind::Capture { child: c, .. } => c,
                    _ => target,
                };
                assert(0 <= c.spec_index() < k);
                assert(sbody(nodes, t) == Some(Body::Plain(c)));
                let g = memo@[t]->0;
                let sb = sb_body(nodes, c);
                assert(gb_is(g, sb));
                let s2 = sb_item(nodes, k, id, so).0;
                assert(s2.calls == sat(so.calls, sb.calls));
                assert forall|x: u32| #[trigger] bit_set(out.bits, x) <==> s2.bits.contains(x) by {
                    assert(bit_set(out.bits, x) <==> bit_set(o0.bits, x) || bit_set(g.bits, x));
                }
            }
        }
        Ok(match rc {
            Ssb::Fail => Step::Fail,
            _ => Step::Next,
        })
    }

    /// Item `id`, a bracket repeated with a zero minimum, after its
    /// OP_BRAZERO scan gave `rc`. A group repeated `{0,n}` (n > 1) is
    /// OP_BRAZERO, then an OP_BRA holding the group and its `n - 1` nested
    /// OP_BRAZERO copies; one written possessive with a maximum is wrapped
    /// in OP_ONCE. Each is a call, and the scan goes on into the copies
    /// past a `Continue` ([`charge_copies`](Self::charge_copies), #1976).
    /// A plain item's (a greedy `?`, [`opt_node`]) is the bracket's scan
    /// alone: `out` stays.
    fn bits_zero_rep(
        &self,
        id: NodeId,
        rc: Ssb,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
    ) -> (r: Result<(), CompileError>)
        requires
            self.wf(),
        ensures
            final(out).rc == old(out).rc,
            id.spec_index() < self.ir.nodes@.len() && plain_node(self.ir.nodes@, id.spec_index() as int) ==> r is Ok
                && *final(out) == *old(out),
    {
        let node = self.ir.get(id).ok_or_else(internal)?;
        let NodeKind::Repeat(rep) = &node.kind else {
            return Ok(());
        };
        let max = rep.max;
        let possessive = matches!(rep.greed, Greed::Possessive);
        let kind = self.kind(rep.child)?;
        let bracket = matches!(
            kind,
            NodeKind::Group(_)
                | NodeKind::Capture { .. }
                | NodeKind::Atomic(_)
                | NodeKind::ScriptRun { .. }
                | NodeKind::Alternation(_)
                | NodeKind::Concat(_)
        );
        if bracket {
            let (opt, bra): (u32, u32) = match max {
                Some(m) if m > 1 => (m - 1, 1),
                _ => (0, 0),
            };
            let once: u32 = if possessive && max.is_some() {
                1
            } else {
                0
            };
            proof {
                let ii = id.spec_index() as int;
                if plain_node(self.ir.nodes@, ii) {
                    assert(self.ir.nodes@[ii].kind is Repeat);
                    assert(!plain_leaf(&self.ir.nodes@[rep.child.spec_index() as int].kind));
                    assert(opt_node(self.ir.nodes@, ii));
                }
            }
            if opt != 0 || bra + once != 0 {
                self.charge_copies(rep.child, rc, out, memo, 1, opt, bra + once)?;
            }
        }
        Ok(())
    }

    /// The calls of a bracket item past its first scan (`group_extra`):
    /// `copies`, `opt` and `wrap` as in
    /// [`bits_group_step`](Self::bits_group_step), `rc` the bracket's
    /// result. Its bits and result stay.
    // The bracket's result is the memo's; the rest are the counts.
    #[allow(clippy::too_many_arguments)]
    fn charge_copies(
        &self,
        id: NodeId,
        rc: Ssb,
        out: &mut GroupBits,
        memo: &[Option<GroupBits>],
        copies: u32,
        opt: u32,
        wrap: u32,
    ) -> (r: Result<(), CompileError>)
        ensures
            final(out).rc == old(out).rc,
            final(out).bits == old(out).bits,
            id.spec_index() < memo@.len() && memo@[id.spec_index() as int] is Some ==> ({
                let g = memo@[id.spec_index() as int]->0;
                &&& r is Ok
                &&& final(out).calls == sat(old(out).calls, group_extra(rc == Ssb::Continue, g.calls, copies, opt, wrap))
            }),
    {
        // (A `.copied().flatten().ok_or_else(..)`, as in `bits_call`.)
        let per = match memo.get(id.index()) {
            Some(Some(g)) => g.calls,
            _ => return Err(internal()),
        };
        let cont = matches!(rc, Ssb::Continue);
        let mut more: u32 = 0;
        let mut nested: u32 = 0;
        if copies >= 1 {
            more = per.saturating_mul(copies - 1);
        }
        if opt >= 1 {
            nested = sat_add(per.saturating_mul(opt), opt - 1);
        }
        let extra = sat_add(
            if cont {
                sat_add(more, nested)
            } else {
                0
            },
            wrap,
        );
        proof {
            if id.spec_index() < memo@.len() && memo@[id.spec_index() as int] is Some {
                let g = memo@[id.spec_index() as int]->0;
                assert(per == g.calls);
                assert(cont == (rc == Ssb::Continue));
                assert(extra == group_extra(cont, per, copies, opt, wrap));
            }
        }
        out.calls = sat_add(out.calls, extra);
        Ok(())
    }

    /// For each position of a branch, the first item from there on that
    /// set_start_bits() does not skip after a positive lookahead
    /// (assertions, word boundaries, callouts and omitted `{0}` items are
    /// skipped).
    fn next_significant(
        &self,
        items: &[NodeId],
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: Result<Vec<(usize, Option<NodeId>)>, CompileError>)
        requires
            self.wf(),
            items@.len() <= self.bodies.items@.len(),
        ensures
            // PW11: the table's entries and one per round.
            old(m).n + 1 <= final(m).n <= old(m).n + nsig_work(self.bodies.items@.len() as int),
            r matches Ok(next) ==> next@.len() == items@.len() + 1 && forall|p: int|
                0 <= p < next@.len() ==> p <= (#[trigger] next@[p]).0 <= items@.len(),
    {
        ids_len(items);
        let ghost m0 = m.n;
        let ghost len = items@.len() as int;
        proof {
            // The table's entries, before it is reserved.
            m.n = m.n + (len + 1) as nat;
        }
        let mut next = try_filled(items.len().saturating_add(1), (items.len(), None))?;
        // (A `for (j, &id) in items.iter().enumerate().rev()` loop.)
        let mut j = items.len();
        while j > 0
            invariant
                j <= items@.len(),
                next@.len() == items@.len() + 1,
                forall|p: int| 0 <= p < next@.len() ==> p <= (#[trigger] next@[p]).0 <= items@.len(),
                len == items@.len(),
                len <= self.bodies.items@.len(),
                m0 == old(m).n,
                m.n == m0 + len + 1 + (len - j),
            decreases j,
        {
            proof {
                // One per round.
                m.n = m.n + 1;
            }
            j -= 1;
            let id = items[j];
            // An assertion repeated a fixed number of times is that many
            // copies, all skipped, unless it is written possessive
            // (OP_ONCE).
            let item = match self.kind(id)? {
                NodeKind::Repeat(r)
                    if r.min >= 1 && r.max == Some(r.min) && !self.written.get(id) =>
                {
                    self.kind(r.child)?
                }
                kind => kind,
            };
            let skip = matches!(
                item,
                NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. }
            ) || matches!(
                self.kind(id)?,
                NodeKind::Assertion(Anchor::WordBoundary { .. }) | NodeKind::Callout(_)
            ) || self.is_omitted(id)?;
            let after = next
                .get(j.saturating_add(1))
                .copied()
                .ok_or_else(internal)?;
            if let Some(slot) = next.get_mut(j) {
                *slot = if skip { after } else { (j, Some(id)) };
            }
        }
        Ok(next)
    }

    /// set_start_bits() for a positive lookahead at `i`: if the next
    /// significant item sets a mandatory character, the scan continues
    /// there.
    fn after_assertion(
        &self,
        next: &[(usize, Option<NodeId>)],
        i: usize,
    ) -> (r: Result<Option<usize>, CompileError>)
        requires
            self.wf(),
            next@.len() >= 1,
            forall|p: int| 0 <= p < next@.len() ==> p <= (#[trigger] next@[p]).0 <= next@.len() - 1,
            i < next@.len() - 1,
        ensures
            r matches Ok(Some(j)) ==> i < j <= next@.len() - 1,
    {
        let Some(&(j, Some(id))) = next.get(i.saturating_add(1)) else {
            return Ok(None);
        };
        assert(j == next@[i + 1].0);
        assert(i < j <= next@.len() - 1);
        let (target, min, max) = match self.kind(id)? {
            NodeKind::Repeat(r) => (r.child, r.min, r.max),
            _ => (id, 1, Some(1)),
        };
        // A type repeated {1,n} keeps the bare type opcode first, unless it
        // is written possessive with n > 1: the bare type and its repeat
        // have no possessive opcode, so upstream wraps them in OP_ONCE,
        // which is not mandatory (#322).
        let possessive = self.written.get(id);
        let bare = min == 1 && max.is_some_and(|m: u32| m == 1 || !possessive);
        let mandatory = match self.leaf(target)? {
            Some(Leaf::Char { .. }) => min >= 1,
            Some(Leaf::CaseSet(_) | Leaf::AnyNl) => bare,
            Some(Leaf::Class(_, Some(Esc::H | Esc::V | Esc::Type(_) | Esc::NotType(_)))) => bare,
            _ => false,
        };
        Ok(mandatory.then_some(j))
    }
}


impl<'a> Study<'a> {
    /// set_table_bit(): the character's first code unit, and its other
    /// case's when caseless. In the wide libraries a unit from 0xff sets
    /// bit 0xff.
    fn set_table_bit(&self, bits: &mut Bitmap, c: u32, caseless: bool)
        requires
            self.wf(),
        ensures
            !self.utf && !self.ucp && self.width == Width::W8 && self.fcc@.len() == 256 ==> forall|x: u32|
                #[trigger] bit_set(*final(bits), x) <==> bit_set(*old(bits), x) || x == c & 0xff || (caseless && c < 256 && x
                    == self.fcc@[c as int] as u32),
    {
        proof {
            assert(c & 0xff < 256) by (bit_vector);
        }
        set_bit(bits, self.unit_bit(self.units(c).0));
        if caseless {
            if self.utf || self.ucp {
                let o = other_case(c).unwrap_or(c);
                if self.utf8() {
                    set_bit(bits, u32::from(ord2utf(o).0[0]));
                } else if self.wide() {
                    set_bit(bits, o.min(0xff));
                } else if o < 256 {
                    set_bit(bits, o);
                }
            } else if c < 256 {
                set_bit(bits, self.flip(c));
            }
        }
    }

    /// set_type_bits(): the type's `cbits` map, for characters below 128 in
    /// UTF mode. In UTF-8 the first code units of the type's characters
    /// 128-255 follow. Upstream reads those from the first map (`\s`),
    /// whatever the type, so under tables where they differ its bitmap
    /// leaves out characters the type matches (ABI-040).
    fn type_bits(&self, bits: &mut Bitmap, cbit: usize)
        requires
            self.wf(),
        ensures
            // `\d` with the default tables, outside UTF: the digits.
            self.cbits_ok() && !self.utf && cbit == CBIT_DIGIT ==> forall|x: u32|
                #[trigger] bit_set(*final(bits), x) <==> bit_set(*old(bits), x) || (0x30 <= x <= 0x39),
    {
        let ghost b0 = *bits;
        let ghost dig = self.cbits_ok() && !self.utf && cbit == CBIT_DIGIT;
        let limit = if self.utf8() { 16 } else { 32 };
        // (`self.cbits.get(cbit..).unwrap_or_default()`.)
        let map: &[u8] = if cbit <= self.cbits.len() {
            vstd::slice::slice_subrange(self.cbits, cbit, self.cbits.len())
        } else {
            &[]
        };
        // The first `limit` bytes of both (a `zip(..).take(limit)` loop).
        let mut i = 0;
        while i < limit && i < map.len()
            invariant
                limit <= 32,
                dig ==> limit == 32 && map@ == self.cbits@.subrange(CBIT_DIGIT as int, self.cbits@.len() as int),
                dig ==> map@.len() >= 32,
                dig ==> forall|j: int| i <= j < 32 ==> #[trigger] bits[j] == b0[j],
                dig ==> forall|j: int| 0 <= j < i ==> #[trigger] bits[j] == b0[j] | map@[j],
            decreases limit - i,
        {
            bits[i] |= map[i];
            i += 1;
        }
        proof {
            if dig {
                broadcast use vstd::array::group_array_axioms;

                assert forall|x: u32| #[trigger] bit_set(*bits, x) <==> bit_set(b0, x) || (0x30 <= x <= 0x39) by {
                    if x < 256 {
                        assert(x >> 3 < 32 && x & 7 < 8) by (bit_vector)
                            requires
                                x < 256u32,
                        ;
                        let j = (x >> 3) as int;
                        let m = map@[j];
                        assert(m == self.cbits@[CBIT_DIGIT + j]);
                        assert(m == crate::tables::default_block()[CBITS_OFFSET + 32 * 2 + (x >> 3)]);
                        crate::tables::lemma_default_cbit(2, x);
                        let b = b0[j];
                        assert(((b | m) & (1u8 << (x & 7)) != 0) == ((b & (1u8 << (x & 7)) != 0) || (m & (1u8 << (x & 7)) != 0)))
                            by (bit_vector);
                    } else {
                        assert(!(0x30 <= x <= 0x39));
                    }
                }
            }
        }
        if self.utf8() {
            for c in 128u32..256 {
                if map.get((c / 8) as usize).is_some_and(
                    |&m: &u8| {
                        assert(c & 7 < 8) by (bit_vector);
                        m & (1 << (c & 7)) != 0
                    },
                ) {
                    set_bit(bits, u32::from(ord2utf(c).0[0]));
                }
            }
        }
    }

    /// set_nottype_bits(): the complement of the type's `cbits` map (below
    /// 128 in UTF-8, where every lead byte from 0xc0 is added; in the wide
    /// libraries bit 0xff covers the units above 255).
    fn nottype_bits(&self, bits: &mut Bitmap, cbit: usize)
        requires
            self.wf(),
    {
        let limit = if self.utf8() { 16 } else { 32 };
        let map = self.cbits.get(cbit..).unwrap_or_default();
        // The first `limit` bytes of both (a `zip(..).take(limit)` loop).
        let mut i = 0;
        while i < limit && i < map.len()
            invariant
                limit <= 32,
            decreases limit - i,
        {
            bits[i] |= !map[i];
            i += 1;
        }
        if self.utf8() {
            // Bytes 24 to 31 (a `skip(24)` loop).
            let mut i = 24;
            while i < bits.len()
                decreases 32 - i,
            {
                bits[i] = 0xff;
                i += 1;
            }
        }
    }

    /// `\h`: in the wide libraries NBSP and bit 0xff, UTF or not.
    fn hspace_bits(&self, bits: &mut Bitmap)
        requires
            self.wf(),
    {
        set_bit(bits, 0x09);
        set_bit(bits, 0x20);
        if self.wide() {
            set_bit(bits, 0xa0);
            set_bit(bits, 0xff);
        } else if self.utf {
            // Each lead byte in turn (a `for b in [..]` loop).
            let leads = [0xc2, 0xe1, 0xe2, 0xe3];
            let mut i = 0;
            while i < leads.len()
                decreases 4 - i,
            {
                set_bit(bits, leads[i]);
                i += 1;
            }
        } else {
            set_bit(bits, 0xa0);
        }
    }

    /// `\v` and `\R`: in the wide libraries NEL and bit 0xff, UTF or not.
    fn vspace_bits(&self, bits: &mut Bitmap)
        requires
            self.wf(),
    {
        // Each unit in turn (a `for b in [..]` loop).
        let units = [0x0a, 0x0b, 0x0c, 0x0d];
        let mut i = 0;
        while i < units.len()
            decreases 4 - i,
        {
            set_bit(bits, units[i]);
            i += 1;
        }
        if self.wide() {
            set_bit(bits, 0x85);
            set_bit(bits, 0xff);
        } else if self.utf {
            set_bit(bits, 0xc2);
            set_bit(bits, 0xe2);
        } else {
            set_bit(bits, 0x85);
        }
    }

    /// [`bits_item`](Self::bits_item)'s caseless set `members`, leaf `t`:
    /// each member's first code unit. Split out of `bits_item` for its
    /// rlimit share (PW11).
    fn case_set_bits(
        &self,
        bits: &mut Bitmap,
        members: &'static [u32],
        Ghost(t): Ghost<int>,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    )
        requires
            self.wf(),
            0 <= t < self.leaves@.len(),
            self.leaves@[t] == Some(Leaf::CaseSet(members)),
        ensures
            // PW11: one round per member, within the leaves' class sizes.
            old(m).n <= final(m).n <= old(m).n + self.cls(),
    {
        // (A `for &ch in members` loop.)
        let mut k = 0;
        while k < members.len()
            invariant
                self.wf(),
                k <= members@.len(),
                m.n == old(m).n + k,
            decreases members@.len() - k,
        {
            proof {
                m.n = m.n + 1;
            }
            let ch = members[k];
            let b = if self.utf8() {
                u32::from(ord2utf(ch).0[0])
            } else {
                ch.min(0xff)
            };
            set_bit(bits, b);
            k += 1;
        }
        proof {
            lemma_leaf_le(self.leaves@, t);
        }
    }

    /// [`bits_item`](Self::bits_item)'s class leaf `set` of item `target`
    /// with no escape: its bits, or false when it has none. Split out of
    /// `bits_item` for its rlimit share (PW11).
    fn class_leaf_bits(
        &self,
        bits: &mut Bitmap,
        target: NodeId,
        set: &'a ClassSet,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: bool)
        requires
            self.wf(),
            target.spec_index() < self.leaves@.len(),
            self.leaves@[target.spec_index() as int] == Some(Leaf::Class(set, None)),
        ensures
            // PW11: within the leaves' class sizes.
            old(m).n <= final(m).n <= old(m).n + self.cls(),
            cls_facts(self.ir) && !self.utf && self.width == Width::W8 && set.props@.len() == 0 ==> r && forall|x: u32|
                #[trigger] bit_set(*final(bits), x) <==> bit_set(*old(bits), x) || (x < 256 && covers(set.ranges@, x as int)
                    != set.negated),
    {
        proof {
            lemma_leaf_le(self.leaves@, target.spec_index() as int);
        }
        let shape = self.ir.class_shape(target);
        proof {
            // Every shape recorded is one of two characters or `\d`'s.
            if cls_facts(self.ir) && shape is Some {
                let j = choose|j: int| 0 <= j < self.ir.class_shapes@.len() && #[trigger] self.ir.class_shapes@[j].1
                    == shape->0 && self.ir.class_shapes@[j].0.spec_index() == target.spec_index();
                assert(cg_pcre2_syntax::subset::gshape(self.ir.class_shapes@[j].1));
            }
        }
        if let Some(ClassShape::FoldedXclass { negated, map }) = shape {
            // A negated set's gaps between its ranges hold every character
            // above 255 it matches, whatever its property items, as the
            // OP_XCLASS's list does (#378). A positive set's property
            // items can add characters its ranges leave out.
            if set.props.is_empty() || set.negated {
                return self.xclass_bits(bits, set, negated, map, Tracked(m));
            }
        }
        if !set.props.is_empty() {
            return self.folded_bits(bits, target, set, Tracked(m));
        }
        // A negated OP_XCLASS without a bitmap. A negated class of every
        // character above 255 is an OP_CLASS of all the others.
        if set.negated && (self.utf || self.wide()) && all_above_255(&set.ranges, Tracked(m)) && self.matches_above_255(
            set,
            Tracked(m),
        ) {
            return false;
        }
        self.class_bits(bits, set, Tracked(m));
        true
    }

    /// The bits of a class without properties (`OP_CLASS`, `OP_NCLASS`,
    /// `OP_XCLASS`): its characters' first code units. In UTF mode a class
    /// that matches every character above 255 (`OP_NCLASS`, as `[\S]` and
    /// `[a-\x{10ffff}]` are, #274) or a negated one (`OP_XCLASS` with
    /// `XCL_NOT`) allows every lead byte from 0xc4, and one that matches
    /// none of them (`OP_CLASS`, as a folded `[^[^A]]` is, #286) only its
    /// characters below 256.
    fn class_bits(&self, bits: &mut Bitmap, set: &ClassSet, Tracked(m): Tracked<&mut crate::compile::work::Meter>)
        requires
            self.wf(),
        ensures
            // PW11: three passes over the ranges and a bitmap at most.
            old(m).n <= final(m).n <= old(m).n + 3 * set.ranges@.len() + cg_pcre2_syntax::ir::bitmap_bound(
                set.ranges@.len() as int,
                set.props@.len() as int,
            ),
            !self.utf && self.width == Width::W8 && set.props@.len() == 0 ==> forall|x: u32|
                #[trigger] bit_set(*final(bits), x) <==> bit_set(*old(bits), x) || (x < 256 && covers(set.ranges@, x as int)
                    != set.negated),
    {
        let ghost m0 = m.n;
        let ghost nr = set.ranges@.len() as int;
        let ghost bb = cg_pcre2_syntax::ir::bitmap_bound(nr, set.props@.len() as int);
        if self.wide() {
            // The bitmap, and bit 0xff for an OP_NCLASS or OP_XCLASS: a
            // class that matches some character above 255. (A `for c in
            // members_below_256(set)` loop.)
            let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
            let words = set.bitmap_below_256_counted(Tracked(&mut st));
            proof {
                m.n = m.n + st.n;
            }
            let mut c: u32 = 0;
            while c < 256
                decreases 256 - c,
            {
                if member_below_256(&words, c) {
                    set_bit(bits, c);
                }
                c += 1;
            }
            if self.matches_above_255(set, Tracked(m)) {
                set_bit(bits, 0xff);
            }
            return;
        }
        // Whether every character above 255 is in the set (`Some(true)`),
        // none is (`Some(false)`), or only some are (`None`). (An `any`
        // then an `all` over the ranges.)
        let mut spans_all = false;
        let mut k = 0;
        while k < set.ranges.len()
            invariant
                k <= nr,
                nr == set.ranges@.len(),
                m.n == m0 + k,
            decreases set.ranges@.len() - k,
        {
            let (lo, hi) = set.ranges[k];
            if lo <= 0x100 && hi >= 0x10_ffff {
                spans_all = true;
                break;
            }
            proof {
                m.n = m.n + 1;
            }
            k += 1;
        }
        proof {
            // The round that broke off.
            if k < nr {
                m.n = m.n + 1;
            }
        }
        let ghost m1 = m.n;
        let all_above = if spans_all {
            Some(!set.negated)
        } else {
            let mut below = true;
            let mut k = 0;
            while k < set.ranges.len()
                invariant
                    k <= nr,
                    nr == set.ranges@.len(),
                    m.n == m1 + k,
                decreases set.ranges@.len() - k,
            {
                let (_, hi) = set.ranges[k];
                if hi > 0xff {
                    below = false;
                    break;
                }
                proof {
                    m.n = m.n + 1;
                }
                k += 1;
            }
            proof {
                // The round that broke off.
                if k < nr {
                    m.n = m.n + 1;
                }
            }
            if below {
                Some(set.negated)
            } else {
                None
            }
        };
        let ghost m2 = m.n;
        proof {
            assert(m2 <= m0 + 2 * nr);
        }
        if self.utf && all_above.is_none() && !set.negated {
            // A positive OP_XCLASS: the lead bytes of its ranges. (A `for
            // &(lo, hi) in &set.ranges` loop.)
            let mut k = 0;
            while k < set.ranges.len()
                invariant
                    k <= nr,
                    nr == set.ranges@.len(),
                    m.n == m2 + k,
                decreases set.ranges@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                let (lo, hi) = set.ranges[k];
                // ASCII members (a `for c in lo..=hi.min(127)` loop).
                let top = hi.min(127);
                let mut c = lo;
                while c <= top
                    invariant
                        top <= 127,
                    decreases top + 1 - c,
                {
                    set_bit(bits, c);
                    c += 1;
                }
                let lo = lo.max(128);
                if lo <= hi {
                    let a = u32::from(ord2utf(lo).0[0]);
                    let z = u32::from(ord2utf(hi).0[0]);
                    // Their lead bytes (a `for b in a..=z` loop).
                    let mut b = a;
                    while b <= z
                        invariant
                            z <= 255,
                        decreases z + 1 - b,
                    {
                        set_bit(bits, b);
                        b += 1;
                    }
                }
                k += 1;
            }
            return;
        }
        // (A `for c in members_below_256(set)` loop.)
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        let words = set.bitmap_below_256_counted(Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
        let ghost b0 = *bits;
        let ghost plain = !self.utf && set.props@.len() == 0;
        let mut c: u32 = 0;
        while c < 256
            invariant
                c <= 256,
                plain ==> forall|x: u32| #[trigger] bit_set(*bits, x) <==> bit_set(b0, x) || (x < c && covers(set.ranges@, x as int)
                    != set.negated),
            decreases 256 - c,
        {
            if member_below_256(&words, c) {
                let b = if c < 128 || !self.utf {
                    c
                } else {
                    (c >> 6) | 0xc0
                };
                set_bit(bits, b);
            }
            c += 1;
        }
        if self.utf && !matches!(all_above, Some(false)) {
            if let Some(b) = bits.get_mut(24) {
                *b |= 0xf0;
            }
            // Bytes 25 to 31 (a `skip(25)` loop).
            let mut i = 25;
            while i < bits.len()
                decreases 32 - i,
            {
                bits[i] = 0xff;
                i += 1;
            }
        }
    }

    /// The bits of an extended class that upstream folds to one
    /// `OP_XCLASS` without property tests, whose polarity (`XCL_NOT`) and
    /// bitmap (`XCL_MAP`) the fold decides, not `set` (UTF mode). A
    /// negative one without a bitmap has no start bits (returns false); a
    /// negative one with a bitmap allows every lead byte from 0xc4; a
    /// positive one allows the lead bytes of the characters above 255 it
    /// matches. Either adds its characters below 256 (#323).
    fn xclass_bits(
        &self,
        bits: &mut Bitmap,
        set: &ClassSet,
        negated: bool,
        map: bool,
        Tracked(m): Tracked<&mut crate::compile::work::Meter>,
    ) -> (r: bool)
        requires
            self.wf(),
        ensures
            // PW11: a bitmap and a pass over the ranges at most.
            old(m).n <= final(m).n <= old(m).n + set.ranges@.len() + cg_pcre2_syntax::ir::bitmap_bound(
                set.ranges@.len() as int,
                set.props@.len() as int,
            ),
    {
        if negated && !map {
            return false;
        }
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        let words = set.bitmap_below_256_counted(Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
        let ghost m1 = m.n;
        if self.wide() {
            // Upstream sets bit 0xff for every OP_XCLASS, then its bitmap.
            // (A `for c in members_below_256(set)` loop.)
            let mut c: u32 = 0;
            while c < 256
                decreases 256 - c,
            {
                if member_below_256(&words, c) {
                    set_bit(bits, c);
                }
                c += 1;
            }
            set_bit(bits, 0xff);
            return true;
        }
        // (A `for c in members_below_256(set)` loop.)
        let mut c: u32 = 0;
        while c < 256
            decreases 256 - c,
        {
            if member_below_256(&words, c) {
                let b = if c < 128 { c } else { (c >> 6) | 0xc0 };
                set_bit(bits, b);
            }
            c += 1;
        }
        if negated {
            if let Some(b) = bits.get_mut(24) {
                *b |= 0xf0;
            }
            // Bytes 25 to 31 (a `skip(25)` loop).
            let mut i = 25;
            while i < bits.len()
                decreases 32 - i,
            {
                bits[i] = 0xff;
                i += 1;
            }
            return true;
        }
        // The matched ranges above 255: `set.ranges`, or the gaps between
        // them when the set is negated. (`for` loops over the ranges.)
        if set.negated {
            let mut next = 0u32;
            let mut k: usize = 0;
            while k < set.ranges.len()
                invariant
                    k <= set.ranges@.len(),
                    m.n == m1 + k,
                decreases set.ranges@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                let (lo, hi) = set.ranges[k];
                if lo > next {
                    lead_bits(bits, next, lo - 1);
                }
                next = hi.saturating_add(1);
                k += 1;
            }
            if next <= 0x10_ffff {
                lead_bits(bits, next, 0x10_ffff);
            }
        } else {
            let mut k: usize = 0;
            while k < set.ranges.len()
                invariant
                    k <= set.ranges@.len(),
                    m.n == m1 + k,
                decreases set.ranges@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                let (lo, hi) = set.ranges[k];
                lead_bits(bits, lo, hi.min(0x10_ffff));
                k += 1;
            }
        }
        true
    }
}

/// The UTF-8 lead bytes of the characters from `lo` (at least 0x100) to
/// `hi` ([`Study::xclass_bits`]'s `lead` closure).
fn lead_bits(bits: &mut Bitmap, lo: u32, hi: u32) {
    let lo = lo.max(0x100);
    if lo <= hi {
        let a = u32::from(ord2utf(lo).0[0]);
        let z = u32::from(ord2utf(hi).0[0]);
        // (A `for b in a..=z` loop.)
        let mut b = a;
        while b <= z
            invariant
                z <= 255,
            decreases z + 1 - b,
        {
            set_bit(bits, b);
            b += 1;
        }
    }
}

impl<'a> Study<'a> {
    /// The bits of an extended class with property tests that upstream
    /// folds to a plain bitmap class (`OP_CLASS` or `OP_NCLASS`), where the
    /// properties decide only characters below 256. Returns false, setting
    /// nothing, for any other class with property tests (`OP_XCLASS`,
    /// which has no start bits).
    fn folded_bits(&self, bits: &mut Bitmap, id: NodeId, set: &ClassSet, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: bool)
        requires
            self.wf(),
        ensures
            // PW11: a pass over the ranges and a bitmap at most.
            old(m).n <= final(m).n <= old(m).n + set.ranges@.len() + cg_pcre2_syntax::ir::bitmap_bound(
                set.ranges@.len() as int,
                set.props@.len() as int,
            ),
    {
        if self.ir.class_shape(id) != Some(ClassShape::Folded) {
            return false;
        }
        // In UTF mode and in the wide libraries the ranges must decide
        // every character above 255: then all of them match (`OP_NCLASS`)
        // unless the set is negated.
        let above = if self.utf || self.wide() {
            let max = max_char_for(self.utf, self.width);
            let covered = covers_from_256_counted(&set.ranges, max, Tracked(m));
            if !covered {
                return false;
            }
            !set.negated
        } else {
            false
        };
        // (A `for c in members_below_256(set)` loop.)
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        let words = set.bitmap_below_256_counted(Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
        let mut c: u32 = 0;
        while c < 256
            decreases 256 - c,
        {
            if member_below_256(&words, c) {
                let b = if self.utf8() && c >= 128 {
                    (c >> 6) | 0xc0
                } else {
                    c
                };
                set_bit(bits, b);
            }
            c += 1;
        }
        if above && self.wide() {
            set_bit(bits, 0xff);
        } else if above {
            if let Some(b) = bits.get_mut(24) {
                *b |= 0xf0;
            }
            for b in bits.iter_mut().skip(25) {
                *b = 0xff;
            }
        }
        true
    }
}


impl<'a> Study<'a> {
    /// study(): a bitmap of one character, or of two that are case
    /// partners, becomes a first code unit ([`bitmap_pair_in`]). Returns
    /// the unit and the partner.
    fn bitmap_pair(&self, map: &Bitmap, Tracked(m): Tracked<&mut crate::compile::work::Meter>) -> (r: Option<
        (u32, Option<u32>),
    >)
        requires
            self.wf(),
        ensures
            // PW11: at most one round per character below 256.
            old(m).n <= final(m).n <= old(m).n + pair_work(),
            !self.utf && !self.ucp && self.width == Width::W8 && self.fcc@.len() == 256 ==> r == sp_pair(
                ISet::new(|x: u32| bit_set(*map, x)),
                self.fcc@,
                0,
                None,
                None,
            ),
    {
        bitmap_pair_in(map, self.fcc, self.utf, self.ucp, self.width, Tracked(m))
    }
}

/// study(): a bitmap of one character, or of two that are case partners,
/// becomes a first code unit, under the case flips `fcc` and the pattern's
/// modes. Returns the unit and the partner. [`Study::bitmap_pair`], and
/// [`class_start_of`] outside UTF and UCP.
// Verus reads the match, not an `Option::map` closure.
#[allow(clippy::manual_map)]
fn bitmap_pair_in(
    map: &Bitmap,
    fcc: &[u8],
    utf: bool,
    ucp: bool,
    width: Width,
    Tracked(m): Tracked<&mut crate::compile::work::Meter>,
) -> (r: Option<(u32, Option<u32>)>)
    ensures
        // PW11: at most one round per character below 256.
        old(m).n <= final(m).n <= old(m).n + pair_work(),
        !utf && !ucp && width == Width::W8 && fcc@.len() == 256 ==> r == sp_pair(
            ISet::new(|x: u32| bit_set(*map, x)),
            fcc@,
            0,
            None,
            None,
        ),
{
    let ghost plain = !utf && !ucp && width == Width::W8 && fcc@.len() == 256;
    let ghost s = ISet::new(|x: u32| bit_set(*map, x));
    let mut a: Option<u32> = None;
    let mut b: Option<u32> = None;
    // Each character with its bit set, in order, a byte with no bit
    // left from `c` passed over whole (a byte with more than one bit
    // set giving none).
    let ghost m0 = m.n;
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            m0 == old(m).n,
            m0 <= m.n <= m0 + c,
            s == ISet::new(|x: u32| bit_set(*map, x)),
            plain ==> sp_pair(s, fcc@, 0, None, None) == sp_pair(s, fcc@, c as int, a, b),
            a matches Some(f) ==> f < c,
            b matches Some(f) ==> f < c,
        decreases 256 - c,
    {
        proof {
            // One per round; a round moves on by at least one character.
            m.n = m.n + 1;
        }
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            assert(c >> 3 < 32 && c & 7 < 8) by (bit_vector)
                requires
                    c < 256,
            ;
        }
        let byte = map[(c >> 3) as usize];
        let rest = byte >> (c & 7);
        if rest == 0 {
            // No bit from `c` to the end of its byte.
            proof {
                assert(c | 7 < 256 && c < (c | 7) + 1) by (bit_vector)
                    requires
                        c < 256,
                ;
            }
            let next = (c | 7) + 1;
            proof {
                broadcast use vstd::iset::lemma_iset_new;

                assert forall|x: u32| c <= x < next implies !#[trigger] s.contains(x) by {
                    assert(x >> 3 == c >> 3 && c & 7 <= x & 7 && x & 7 < 8 && x < 256) by (bit_vector)
                        requires
                            c <= x,
                            x < (c | 7) + 1,
                            c < 256,
                    ;
                    assert(byte & (1u8 << (x & 7)) == 0) by (bit_vector)
                        requires
                            byte >> (c & 7) == 0u8,
                            c & 7 <= x & 7,
                            x & 7 < 8,
                    ;
                }
                lemma_sp_pair_skip(s, fcc@, c as int, next as int, a, b);
            }
            c = next;
            continue;
        }
        proof {
            assert((rest & 1 == 0) == (byte & (1u8 << (c & 7)) == 0)) by (bit_vector)
                requires
                    rest == byte >> (c & 7),
                    c & 7 < 8,
            ;
        }
        if rest & 1 == 0 {
            proof {
                assert(!s.contains(c));
            }
            c += 1;
            continue;
        }
        proof {
            assert(s.contains(c));
        }
        // In UTF-8 a unit from 128 is a lead byte; in the wide
        // libraries bit 0xff stands for every unit from 0xff.
        if (utf && width == Width::W8 && c > 127) || (width != Width::W8 && c == 0xff) {
            return None;
        }
        match a {
            None => a = Some(c),
            Some(first) if b.is_none() => {
                // A second bit in the same byte.
                if first / 8 == c / 8 {
                    return None;
                }
                let mut d = flip_in(fcc, c);
                if utf || ucp {
                    if caseless_set(c).is_some() {
                        return None;
                    }
                    if c > 127 {
                        d = other_case(c).unwrap_or(c);
                    }
                }
                if d != first {
                    return None;
                }
                b = Some(c);
            }
            Some(_) => return None,
        }
        c += 1;
    }
    // (An `a.map(..)`.)
    match a {
        Some(a) => Some((a, b)),
        None => None,
    }
}

/// `fcc`'s other case of `c`, or `c` itself beyond the table
/// ([`Study::flip`]).
fn flip_in(fcc: &[u8], c: u32) -> (r: u32)
    ensures
        c < fcc@.len() ==> r == fcc@[c as int] as u32,
{
    // (A `map_or`.)
    match fcc.get(c as usize) {
        Some(f) => u32::from(*f),
        None => c,
    }
}

/// [`case_pair`] with the other case of `c` from the case flips `fcc`
/// (`c` itself above 255): [`Study::case_pair`], and [`class_start_of`]
/// outside UTF and UCP.
fn case_pair_in(fcc: &[u8], c: u32, d2: u32, extra: u32, utf: bool, ucp: bool) -> (r: Option<u32>)
    ensures
        r matches Some(x) ==> x == c,
        r is Some && !utf && !ucp && c < 256 && c < fcc@.len() ==> d2 == fcc@[c as int] as u32 && c != fcc@[c as int] as u32,
{
    let flip_c = if c > 255 {
        c
    } else {
        flip_in(fcc, c)
    };
    case_pair(c, d2, extra, utf, ucp, flip_c)
}

/// [`Study::bitmap_pair`] outside UTF and UCP in the 8-bit library, on
/// the characters `s`, from `c` on, `a` and `b` found before: one
/// character, or two in different bytes, the second's flip the first.
pub open spec fn sp_pair(s: ISet<u32>, fcc: Seq<u8>, c: int, a: Option<u32>, b: Option<u32>) -> Option<(u32, Option<u32>)>
    decreases 256 - c,
{
    if c < 0 || c >= 256 {
        match a {
            Some(x) => Some((x, b)),
            None => None,
        }
    } else if !s.contains(c as u32) {
        sp_pair(s, fcc, c + 1, a, b)
    } else {
        match a {
            None => sp_pair(s, fcc, c + 1, Some(c as u32), b),
            Some(f) => if b is None && f / 8 != c / 8 && fcc[c] as u32 == f {
                sp_pair(s, fcc, c + 1, a, Some(c as u32))
            } else {
                None
            },
        }
    }
}

/// [`sp_pair`] passes over the characters not in `s`: from `c` it is
/// what it is from `e` when none from `c` up to `e` is in `s`.
proof fn lemma_sp_pair_skip(s: ISet<u32>, fcc: Seq<u8>, c: int, e: int, a: Option<u32>, b: Option<u32>)
    requires
        0 <= c <= e <= 256,
        forall|x: u32| c <= x < e ==> !#[trigger] s.contains(x),
    ensures
        sp_pair(s, fcc, c, a, b) == sp_pair(s, fcc, e, a, b),
    decreases e - c,
{
    if c < e {
        assert(!s.contains(c as u32));
        lemma_sp_pair_skip(s, fcc, c + 1, e, a, b);
    }
}


/// compile_branch()'s per-branch state.
#[derive(Clone, Copy, Debug)]
struct Branch {
    first: Cu,
    req: Cu,
    zfirst: Cu,
    zreq: Cu,
    group_set_first: bool,
    /// `okreturn`.
    ok: i8,
    had_accept: bool,
}

/// What an unquantified item was, for the quantifier that may follow.
#[derive(Clone, Copy, Debug)]
enum ItemOp {
    /// `OP_CHAR`/`OP_CHARI`; `single` when it is one code unit.
    Char {
        c: u32,
        caseless: bool,
        single: bool,
    },
    /// A bracket.
    Group,
    Other,
}

#[derive(Clone, Copy, Debug)]
struct ItemFacts {
    matched: bool,
    op: ItemOp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GroupKind {
    /// A non-assertion bracket (`OP_ONCE` and above).
    Bracket,
    /// A conditional group with two branches.
    Cond,
    /// A conditional group with one branch.
    OneBranchCond,
    /// A positive lookahead.
    PositiveLookahead,
    /// Any other assertion.
    Assertion,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Line {
    /// is_anchored()
    Anchored,
    /// is_startline()
    Start,
}

/// Where first_significant_code() goes after a `{0}` item.
#[derive(Debug)]
enum SkipZero<'s> {
    /// On to the next item.
    Skip,
    /// It lands on something no scan accepts.
    Stop,
    /// On to these items: the group's second branch.
    Branch(&'s [NodeId]),
}

/// What set_start_bits() does after an item.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// Look at the next item.
    Next,
    /// Continue at this item.
    Jump(usize),
    /// Mandatory bits found: the branch is done.
    Stop,
    /// Give up.
    Fail,
}

// ---- Minimum length (find_minlength) ----

/// What a frame was doing when it called another group.
#[derive(Clone, Debug)]
enum Wait {
    None,
    /// Bracket `node`, not capturing, repeated `copies` times: its first
    /// copy is being measured.
    Group {
        copies: i32,
        node: NodeId,
    },
    /// A capture (cached by number) contributing `copies` times; with
    /// `node`, each copy is measured (under `(?|`).
    Capture {
        group: u32,
        copies: i32,
        node: Option<NodeId>,
    },
    /// A later copy (second or after) of a repeated bracket, `node`, is
    /// being measured; `left` more copies follow it. The copies before
    /// it are already in the branch length. `stores` and `count_before`
    /// are the cache's writes and the call count before it.
    Later {
        node: NodeId,
        left: i32,
        stores: u64,
        count_before: u32,
    },
    /// A backreference, node `node`: its `groups[k]` is being measured;
    /// `d` is the shortest so far; the result is repeated `min` times.
    /// (The groups are read again from the node, so the walk's length is
    /// the node's, PW5.)
    Backref {
        node: NodeId,
        k: usize,
        d: i32,
        min: i32,
    },
    /// A recursion into `group`, contributing `copies` times.
    Recurse {
        group: u32,
        copies: i32,
    },
    /// A recursion repeated possessively, a bounded `copies` times
    /// (`(?1){2}+`), measured inside the `OP_ONCE` around its copies: it
    /// contributes `copies` times, and the frame does not remember it, as
    /// the `OP_ONCE`'s own call of find_minlength() does (#2441).
    Once {
        copies: i32,
    },
}

/// One find_minlength() call in progress.
struct Frame {
    branches: List,
    /// The branches' items ([`bview_of`]).
    #[allow(dead_code)]
    bview: Ghost<Seq<Seq<NodeId>>>,
    bi: usize,
    ii: usize,
    length: i32,
    branchlength: i32,
    had_recurse: bool,
    prev_cap: Option<(u32, i32)>,
    prev_rec: Option<(u32, i32)>,
    /// The frame was entered through a reference and its group is on the
    /// recursion chain.
    chained: bool,
    /// The outermost repeated bracket whose later copy (second or after)
    /// holds this frame's items: upstream's find_bracket() finds a group's
    /// first copy, which a reference here is not inside.
    later: Option<NodeId>,
    wait: Wait,
}

/// What one round of [`MinLength::run`] leaves.
enum Round {
    /// The work goes on with the frame now on top.
    Next,
    /// The result: the length, or `None` when upstream gives up.
    Done(Option<i32>),
}

/// What happened to the current item.
enum Flow {
    /// It is done; go on with the next item.
    Next,
    /// It called a group: a new frame is on top.
    Called,
    /// Upstream gives up (`-1`): the minimum length stays unset.
    Abort,
}

struct MinLength<'s, 'a> {
    st: &'s Study<'a>,
    unset_backref: bool,
    dupcap: bool,
    count: u32,
    /// Upstream's `backref_cache`: `[0]` is the highest number set.
    cache: Vec<i32>,
    /// How many times `store_cache` has written the cache (saturating).
    stores: u64,
    /// The groups being measured through references (`recurses`).
    chain: Vec<NodeId>,
    /// For each group number, its first capture node (pattern order),
    /// whether another capture with that number follows it in upstream's
    /// bytecode (a later one, or a copy of a repeat), and whether upstream
    /// compiles that first capture as an S bracket (`OP_SCBRA`).
    captures: Vec<Option<(NodeId, bool, bool)>>,
    frames: Vec<Frame>,
    /// The rounds `run` has taken (PW5).
    work: Ghost<int>,
    /// The steps of the rounds' own loops (PW5): the backreference walk's
    /// groups and `store_cache`'s entries.
    steps: Ghost<int>,
}

/// The items of `s` from branch `from` on.
spec fn lens(s: Seq<Seq<NodeId>>, from: int) -> int
    decreases s.len() - from,
{
    if from < 0 || from >= s.len() {
        0
    } else {
        s[from].len() + lens(s, from + 1)
    }
}

proof fn lemma_lens_nonneg(s: Seq<Seq<NodeId>>, from: int)
    ensures
        lens(s, from) >= 0,
    decreases s.len() - from,
{
    if 0 <= from < s.len() {
        lemma_lens_nonneg(s, from + 1);
    }
}

/// A `Wait` carries no negative length or count.
spec fn wait_ok(w: Wait) -> bool {
    match w {
        Wait::None => true,
        Wait::Group { copies, .. } => copies >= 0,
        Wait::Capture { copies, .. } => copies >= 0,
        Wait::Later { left, .. } => left >= 0,
        Wait::Backref { d, min, .. } => d >= 0 && min >= 0,
        Wait::Recurse { copies, .. } => copies >= 0,
        Wait::Once { copies } => copies >= 0,
    }
}

impl Frame {
    /// The work left in this frame: the branches still to start, and the
    /// items still to read.
    spec fn rem(&self) -> int {
        let n = self.bview@.len() as int;
        let bi = self.bi as int;
        if bi >= n {
            0
        } else {
            let l = self.bview@[bi].len() as int;
            let done = if (self.ii as int) < l {
                self.ii as int
            } else {
                l
            };
            (n - bi) + (l - done) + lens(self.bview@, bi + 1)
        }
    }

    /// The lengths it holds are within upstream's 16-bit range.
    spec fn ok(&self) -> bool {
        &&& 0 <= self.branchlength <= MAX_MINLENGTH
        &&& (self.prev_cap matches Some(p) ==> p.1 >= 0)
        &&& (self.prev_rec matches Some(p) ==> p.1 >= 0)
        &&& wait_ok(self.wait)
    }
}

proof fn lemma_rem_nonneg(f: Frame)
    ensures
        f.rem() >= 0,
{
    lemma_lens_nonneg(f.bview@, f.bi + 1);
}

/// The work left in a stack of frames.
spec fn fm(fs: Seq<Frame>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        fm(fs.drop_last()) + fs.last().rem() + 1
    }
}

/// The work left is never negative.
proof fn lemma_fm_nonneg(fs: Seq<Frame>)
    ensures
        fm(fs) >= 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_fm_nonneg(fs.drop_last());
        lemma_rem_nonneg(fs.last());
    }
}

/// The calls left before the limit.
spec fn lim(count: u32) -> int {
    if count > CALL_LIMIT + 1 {
        0
    } else {
        CALL_LIMIT + 2 - count
    }
}

/// The recursion chain holds at most one group per call charged (PW5).
/// Opaque, so that the functions that keep the chain and the count do
/// not carry it.
#[verifier::opaque]
spec fn chain_ok(chain: Seq<NodeId>, count: u32) -> bool {
    chain.len() + lim(count) <= CALL_LIMIT + 2
}

/// Another call charged keeps the chain within the calls charged.
proof fn lemma_chain_count(chain: Seq<NodeId>, c0: u32, c1: u32)
    requires
        chain_ok(chain, c0),
        lim(c1) <= lim(c0),
    ensures
        chain_ok(chain, c1),
{
    reveal(chain_ok);
}

/// A group goes on the chain with the call charged for it.
proof fn lemma_chain_push(chain: Seq<NodeId>, c0: u32, c1: u32, id: NodeId)
    requires
        chain_ok(chain, c0),
        lim(c1) < lim(c0),
    ensures
        chain_ok(chain.push(id), c1),
{
    reveal(chain_ok);
}

/// A shorter chain is within the calls charged too.
proof fn lemma_chain_pop(a: Seq<NodeId>, b: Seq<NodeId>, count: u32)
    requires
        chain_ok(a, count),
        b.len() <= a.len(),
    ensures
        chain_ok(b, count),
{
    reveal(chain_ok);
}

/// The chain is never longer than `CALL_LIMIT + 2`.
proof fn lemma_chain_len(chain: Seq<NodeId>, count: u32)
    requires
        chain_ok(chain, count),
    ensures
        chain.len() <= CALL_LIMIT + 2,
{
    reveal(chain_ok);
}

/// Replacing the top frame by one with the same work left keeps the work.
proof fn lemma_fm_update(fs: Seq<Frame>, x: Frame)
    requires
        fs.len() > 0,
        x.rem() == fs.last().rem(),
    ensures
        fm(fs.update(fs.len() - 1, x)) == fm(fs),
{
    assert(fs.update(fs.len() - 1, x).drop_last() =~= fs.drop_last());
}

/// Replacing the top frame by one with less work left lowers the work.
proof fn lemma_fm_update_le(fs: Seq<Frame>, x: Frame)
    requires
        fs.len() > 0,
        x.rem() <= fs.last().rem(),
    ensures
        fm(fs.update(fs.len() - 1, x)) == fm(fs) - fs.last().rem() + x.rem(),
{
    assert(fs.update(fs.len() - 1, x).drop_last() =~= fs.drop_last());
}

/// The frames below the top keep their work when the top changes.
proof fn lemma_fm_push(fs: Seq<Frame>, x: Frame)
    ensures
        fm(fs.push(x)) == fm(fs) + x.rem() + 1,
{
    assert(fs.push(x).drop_last() =~= fs);
}

impl<'s, 'a> MinLength<'s, 'a> {
    /// The IR is well formed and every frame's lengths are in range. The
    /// recursion chain holds at most one group per call charged, so
    /// never more than `CALL_LIMIT + 2` (PW5).
    spec fn inv(&self) -> bool {
        &&& self.st.wf()
        &&& chain_ok(self.chain@, self.count)
        &&& forall|i: int| 0 <= i < self.frames@.len() ==> (#[trigger] self.frames@[i]).ok()
        &&& forall|i: int| 0 <= i < self.frames@.len() ==> self.st.view_ok(#[trigger] self.frames@[i])
    }

    /// The work left (PW5): [`kf`] for each call left before the limit,
    /// and the frames' work.
    spec fn pot(&self) -> int {
        lim(self.count) * kf(self.st) + fm(self.frames@)
    }

    /// No more work left than in `old`, no round taken, and no frame
    /// dropped.
    spec fn le(&self, old: &Self) -> bool {
        &&& self.le_by(old, 0)
    }

    /// [`MinLength::le`], with at most `n` steps of a round's own loops
    /// taken.
    spec fn le_by(&self, old: &Self, n: int) -> bool {
        &&& self.st == old.st
        &&& self.work == old.work
        &&& self.pot() <= old.pot()
        &&& self.frames@.len() >= old.frames@.len()
        &&& old.steps@ <= self.steps@ <= old.steps@ + n
    }
}

/// The groups the first `j` nodes' back references name, in all
/// ([`crate::compile::work::bref`]).
spec fn refs(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if 0 < j <= nodes.len() {
        refs(nodes, j - 1) + crate::compile::work::bref(nodes, j - 1)
    } else {
        0
    }
}

/// One back reference names at most [`refs`]'s groups.
proof fn lemma_refs(nodes: Seq<Node>, i: int, j: int)
    requires
        0 <= i < j <= nodes.len(),
    ensures
        crate::compile::work::bref(nodes, i) <= refs(nodes, j),
    decreases j,
{
    if i < j - 1 {
        lemma_refs(nodes, i, j - 1);
    }
}

/// The most steps of one round's own loops: a walk over a reference's
/// groups, at most [`refs`], each one step, at most one search of the
/// recursion chain (at most `CALL_LIMIT + 2` entries) and at most one
/// `store_cache` of fewer than `MAX_CACHE_BACKREF` steps, and the
/// `store_cache` `resume` makes before it; or one search of the chain
/// for a recursion (PW5).
#[verifier::opaque]
spec fn kr(st: &Study) -> int {
    // (`MAX_CACHE_BACKREF + CALL_LIMIT + 2` written out, so the products
    // stay linear.)
    1130 * (refs(st.ir.nodes@, st.ir.nodes@.len() as int) + 1) as int
}

/// The most rounds one `MinLength::run` takes on `st`:
/// `(CALL_LIMIT + 2) (B (I + 1) + 1)`, for `B` branches and `I` items in
/// the bodies pool.
spec fn minlength_rounds(st: &Study) -> int {
    (CALL_LIMIT + 2) * kf(st)
}

/// What one call can bring: a frame's work left is at most its branches
/// and their items, so at most the pool's branches times one more than
/// its items, and one.
spec fn kf(st: &Study) -> int {
    (st.bodies.branches@.len() * (st.bodies.items@.len() + 1) + 1) as int
}

/// PW5: the most steps one `MinLength::run` takes on `st`, its rounds
/// and their own loops: `(CALL_LIMIT + 2) (B (I + 1) + 1) (1130 (R +
/// 1) + 1)`, for `B` branches and `I` items in the bodies pool and `R` the
/// groups the back references name ([`kr`]).
spec fn minlength_bound(st: &Study) -> int {
    mul(minlength_rounds(st), kr(st) + 1)
}

// ---- The pool in the arena's length (PW5, #1168) ----
//
// In an arena where no node has two parents (`tree`, which lowering
// ensures and the passes after it keep), the nodes below a node are fewer
// than its index ([`lemma_dsz_tree`], `ir::forest`'s argument with weight
// zero), and a branch's items are among them and itself
// ([`lemma_flat_len`]). So each body [`Bodies::build`] lists adds at most
// `2 N + 2` items and `N + 2` branches, and the pool behind
// [`minlength_rounds`] is within [`pool_in`].

/// The nodes below node `k` of `nodes`: its children's, each plus one.
spec fn dsz(nodes: Seq<Node>, k: int) -> int
    decreases k, 1int,
{
    if 0 <= k < nodes.len() {
        dlist(nodes, k, kids(&nodes[k].kind), kids(&nodes[k].kind).len() as int)
    } else {
        0
    }
}

/// [`dsz`] of the children `s[..j]` below `k`, each plus one.
spec fn dlist(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int) -> int
    decreases k, 0int, j,
{
    if 0 < j <= s.len() {
        dlist(nodes, k, s, j - 1) + if s[j - 1].spec_index() < k {
            dsz(nodes, s[j - 1].spec_index() as int) + 1
        } else {
            0
        }
    } else {
        0
    }
}

/// [`dsz`] as a size over the arena (`cg_pcre2_syntax::ir::forest`).
spec fn dsz_f(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| dsz(nodes, k)
}

/// Every node's own weight in [`dsz`]: none.
spec fn zero_w() -> spec_fn(int) -> int {
    |k: int| 0int
}

/// The pool's sizes in the arena's length `n` (PW5, #1168): at most
/// `(n + 1) (2 n + 2)` items and `(n + 1) (n + 2)` branches.
spec fn pool_in(b: Bodies, n: int) -> bool {
    &&& b.items@.len() <= (n + 1) * (2 * n + 2)
    &&& b.branches@.len() <= (n + 1) * (n + 2)
}

/// PW5's rounds in the arena's length `n` (#1168): [`minlength_rounds`]
/// with the pool at [`pool_in`]'s sizes.
spec fn minlength_len_rounds(n: int) -> int {
    (CALL_LIMIT + 2) * ((n + 1) * (n + 2) * ((n + 1) * (2 * n + 2) + 1) + 1)
}

/// [`dsz`] and [`dlist`] are not negative, and `dlist` of `j` children
/// all below `k` is at least `j`.
proof fn lemma_dsz_ge(nodes: Seq<Node>, k: int)
    ensures
        dsz(nodes, k) >= 0,
    decreases k, 1int,
{
    if 0 <= k < nodes.len() {
        lemma_dlist_ge(nodes, k, kids(&nodes[k].kind), kids(&nodes[k].kind).len() as int);
    }
}

proof fn lemma_dlist_ge(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int)
    ensures
        dlist(nodes, k, s, j) >= 0,
        0 <= j <= s.len() && (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k) ==> dlist(
            nodes,
            k,
            s,
            j,
        ) >= j,
    decreases k, 0int, j,
{
    if 0 < j <= s.len() {
        lemma_dlist_ge(nodes, k, s, j - 1);
        if s[j - 1].spec_index() < k {
            lemma_dsz_ge(nodes, s[j - 1].spec_index() as int);
        }
    }
}

/// [`dlist`] of children all below `k` is what `forest::ksum` adds.
proof fn lemma_dlist_ksum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int)
    requires
        0 <= j <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        dlist(nodes, k, s, j) == ksum(dsz_f(nodes), s, j),
    decreases j,
{
    if j > 0 {
        lemma_dlist_ksum(nodes, k, s, j - 1);
        assert(s[j - 1].spec_index() < k);
    }
}

/// The first `m` weights of [`zero_w`], each plus one, are `m`.
proof fn lemma_wsum_zero(m: int)
    requires
        m >= 0,
    ensures
        wsum(zero_w(), m) == m,
    decreases m,
{
    if m > 0 {
        lemma_wsum_zero(m - 1);
    }
}

/// In a forest, the nodes below node `k` are at most `k`.
proof fn lemma_dsz_tree(nodes: Seq<Node>, k: int)
    requires
        below_all(nodes),
        tree(nodes),
        0 <= k < nodes.len(),
    ensures
        dsz(nodes, k) <= k,
{
    let f = dsz_f(nodes);
    let w = zero_w();
    assert forall|q: int| 0 <= q < nodes.len() implies #[trigger] f(q) == w(q) + ksum(
        f,
        kids(&nodes[q].kind),
        kids(&nodes[q].kind).len() as int,
    ) by {
        let ks = kids(&nodes[q].kind);
        assert(children_below(&nodes[q].kind, q));
        lemma_kids_below(&nodes[q].kind, q);
        lemma_dlist_ksum(nodes, q, ks, ks.len() as int);
    }
    assert(sized(nodes, f, w));
    assert forall|c: int| 0 <= c < nodes.len() implies #[trigger] f(c) >= -1 by {
        lemma_dsz_ge(nodes, c);
    }
    assert(sizes_ge(nodes, f));
    lemma_forest_size(nodes, f, w, k);
    lemma_wsum_zero(k + 1);
}

/// A branch's items ([`flat`]) are among the nodes below it and itself.
proof fn lemma_flat_len(nodes: Seq<Node>, id: NodeId)
    requires
        below_all(nodes),
        id.spec_index() < nodes.len(),
    ensures
        flat(nodes, id).len() <= dsz(nodes, id.spec_index() as int) + 1,
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    lemma_dsz_ge(nodes, k);
    match nodes[k].kind {
        NodeKind::Concat(items) => {
            assert(children_below(&nodes[k].kind, k));
            lemma_flats_len(nodes, k, items@, items@.len() as int);
            assert(items@.subrange(0, items@.len() as int) =~= items@);
        },
        _ => {},
    }
}

/// [`flats`] of the children `s[..j]` of node `k` are within [`dlist`].
proof fn lemma_flats_len(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int)
    requires
        below_all(nodes),
        0 <= k < nodes.len(),
        0 <= j <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        flats(nodes, s.subrange(0, j), k).len() <= dlist(nodes, k, s, j),
    decreases k, 0int, j,
{
    let p = s.subrange(0, j);
    if j == 0 {
        assert(p.len() == 0);
    } else {
        assert(s[j - 1].spec_index() < k);
        assert(p.last() == s[j - 1]);
        assert(p.drop_last() =~= s.subrange(0, j - 1));
        lemma_flats_len(nodes, k, s, j - 1);
        lemma_flat_len(nodes, s[j - 1]);
    }
}

/// In a forest, a branch's items are at most the arena's nodes.
proof fn lemma_flat_arena(nodes: Seq<Node>, id: NodeId)
    requires
        below_all(nodes),
        tree(nodes),
        id.spec_index() < nodes.len(),
    ensures
        flat(nodes, id).len() <= nodes.len(),
{
    lemma_flat_len(nodes, id);
    lemma_dsz_tree(nodes, id.spec_index() as int);
}

/// PW5 in the arena's length (#1168): with the pool at [`pool_in`]'s
/// sizes, the rounds are within [`minlength_len_rounds`], and the steps
/// within it times `kr + 1`.
proof fn lemma_minlength_len(st: &Study, n: int)
    requires
        n >= 0,
        pool_in(st.bodies, n),
    ensures
        minlength_rounds(st) <= minlength_len_rounds(n),
        minlength_bound(st) <= minlength_len_rounds(n) * (kr(st) + 1),
{
    let b = st.bodies.branches@.len() as int;
    let i = st.bodies.items@.len() as int;
    let bm = (n + 1) * (n + 2);
    let im = (n + 1) * (2 * n + 2);
    assert(b * (i + 1) <= bm * (im + 1)) by (nonlinear_arith)
        requires
            0 <= b <= bm,
            0 <= i <= im,
    ;
    let c = (CALL_LIMIT + 2) as int;
    let kf0 = kf(st);
    let kfm = bm * (im + 1) + 1;
    assert(c * kf0 <= c * kfm) by (nonlinear_arith)
        requires
            c >= 0,
            kf0 <= kfm,
    ;
    lemma_kr(st);
    lemma_kf(st);
    let r = minlength_rounds(st);
    let rm = minlength_len_rounds(n);
    let k1 = kr(st) + 1;
    reveal(mul);
    assert(r * k1 <= rm * k1) by (nonlinear_arith)
        requires
            r <= rm,
            k1 >= 0,
    ;
}

/// `a b`, hidden from `run`'s solver, which reaches it only through
/// [`lemma_round`] (its products of two unknowns otherwise cost `run`
/// most of its rlimit).
#[verifier::opaque]
spec fn mul(a: int, b: int) -> int {
    a * b
}

/// One more round's `kr` steps fit: with `w` rounds (at most `r`), the
/// steps bound grows by `k`, and the rounds and steps together stay
/// within `r (k + 1)`.
proof fn lemma_round(w: int, k: int, r: int)
    requires
        0 <= w <= r,
        k >= 0,
    ensures
        w >= 1 ==> mul(w - 1, k) + k == mul(w, k),
        w + mul(w, k) <= mul(r, k + 1),
        mul(0, k) == 0,
        mul(r, k + 1) >= 0,
{
    reveal(mul);
    assert(w + w * k <= r * (k + 1)) by (nonlinear_arith)
        requires
            0 <= w <= r,
            k >= 0,
    ;
    assert(r * (k + 1) >= 0) by (nonlinear_arith)
        requires
            r >= 0,
            k >= 0,
    ;
    assert(w >= 1 ==> (w - 1) * k + k == w * k) by (nonlinear_arith);
}

// ---- The compile facts' work (PW11, #1168) ----
//
// `Study::compile_facts` and `Study::top_facts` count their steps on a
// `Meter`: one per call of `item_facts` and of `single_facts` (each a
// fixed number of steps apart from the calls it makes), one per call of
// `branch_facts` and of `regex_facts`, and one per node of
// `compile_facts`' pass and per entry of its table. A quantified item
// recurses at most `REPEAT_NEST` deep, so an item costs at most
// `item_work(0)`; a branch's items and a body's branches are ranges of
// the bodies pool, so a body costs at most `regex_work`.

/// PW11: the most steps `item_facts` takes on an item `depth`
/// quantifiers deep: one, and `single_facts`' at the same depth.
spec fn item_work(depth: int) -> int {
    2 * (REPEAT_NEST - depth) + 2
}

/// PW11: the most steps one branch of `regex_facts` takes: the call of
/// `branch_facts` and, for each of its items (at most the pool's `I`),
/// `item_work(0)`, 66.
spec fn branch_work(b: Bodies) -> int {
    66 * b.items@.len() as int + 1
}

/// PW11: the most steps one `regex_facts` takes: one, and for each of
/// its branches (at most the pool's `B`) [`branch_work`]:
/// `1 + B (66 I + 1)`. (The products here are opaque, reached only
/// through [`lemma_regex_step`], [`lemma_facts_step`] and
/// [`lemma_facts_len`], so the exec functions' queries stay linear.)
#[verifier::opaque]
spec fn regex_work(b: Bodies) -> int {
    1 + b.branches@.len() as int * branch_work(b)
}

/// PW11: `regex_facts`' steps after `i` branches: one, and `i`
/// [`branch_work`]s.
#[verifier::opaque]
spec fn regex_upto(b: Bodies, i: int) -> int {
    1 + i * branch_work(b)
}

/// PW11: the most steps one `compile_facts` takes on an arena of `n`
/// nodes: its table's `n` entries, and per node one and at most one
/// `regex_work`: `N (B (66 I + 1) + 3)`.
#[verifier::opaque]
spec fn facts_work(b: Bodies, n: int) -> int {
    n * (regex_work(b) + 2)
}

/// PW11: `compile_facts`' steps after `i` nodes: the table's `n`
/// entries, and `i` times one and a `regex_work`.
#[verifier::opaque]
spec fn facts_upto(b: Bodies, n: int, i: int) -> int {
    n + i * (regex_work(b) + 1)
}

/// PW11 in the arena's length `n` (#1168): [`facts_work`] with the pool
/// at [`pool_in`]'s sizes.
#[verifier::opaque]
spec fn facts_len_work(n: int) -> int {
    n * (regex_len_work(n) + 2)
}

/// PW11 in the arena's length `n`: [`regex_work`] with the pool at
/// [`pool_in`]'s sizes.
#[verifier::opaque]
spec fn regex_len_work(n: int) -> int {
    1 + (n + 1) * (n + 2) * (66 * ((n + 1) * (2 * n + 2)) + 1)
}

/// One more branch's [`branch_work`] takes [`regex_upto`] from `i` to `i
/// + 1`, and `i` branches, at most the pool's, are within
/// [`regex_work`].
proof fn lemma_regex_step(b: Bodies, i: int)
    requires
        0 <= i,
    ensures
        regex_upto(b, 0) == 1,
        regex_upto(b, i) + branch_work(b) == regex_upto(b, i + 1),
        regex_upto(b, i) >= 1 + i,
        i <= b.branches@.len() ==> regex_upto(b, i) <= regex_work(b),
        regex_work(b) >= 1,
{
    reveal(regex_upto);
    reveal(regex_work);
    let w = branch_work(b);
    let nb = b.branches@.len() as int;
    assert(w >= 1);
    assert(i * w + w == (i + 1) * w) by (nonlinear_arith);
    assert(i * w >= i) by (nonlinear_arith)
        requires
            0 <= i,
            w >= 1,
    ;
    assert(nb * w >= 0) by (nonlinear_arith)
        requires
            nb >= 0,
            w >= 1,
    ;
    assert(i <= nb ==> i * w <= nb * w) by (nonlinear_arith)
        requires
            0 <= i,
            w >= 1,
    ;
}

/// One more node takes [`facts_upto`] from `i` to `i + 1`, and `i`
/// nodes, at most the arena's, are within [`facts_work`].
proof fn lemma_facts_step(b: Bodies, n: int, i: int)
    requires
        0 <= i,
    ensures
        facts_upto(b, n, 0) == n,
        facts_upto(b, n, i) + regex_work(b) + 1 == facts_upto(b, n, i + 1),
        facts_upto(b, n, i) >= n + i,
        i <= n ==> facts_upto(b, n, i) <= facts_work(b, n),
        regex_work(b) >= 1,
{
    reveal(facts_upto);
    reveal(facts_work);
    lemma_regex_step(b, 0);
    let r = regex_work(b) + 1;
    assert(i * r + r == (i + 1) * r) by (nonlinear_arith);
    assert(i * r >= i) by (nonlinear_arith)
        requires
            0 <= i,
            r >= 1,
    ;
    assert(i <= n ==> n + i * r <= n * (r + 1)) by (nonlinear_arith)
        requires
            0 <= i,
            r >= 1,
    ;
}

/// PW11 in the arena's length (#1168): with the pool at [`pool_in`]'s
/// sizes, one `regex_facts` is within [`regex_len_work`] and one
/// `compile_facts` within [`facts_len_work`].
proof fn lemma_facts_len(b: Bodies, n: int)
    requires
        n >= 0,
        pool_in(b, n),
    ensures
        regex_work(b) <= regex_len_work(n),
        facts_work(b, n) <= facts_len_work(n),
{
    reveal(regex_work);
    reveal(facts_work);
    reveal(regex_len_work);
    reveal(facts_len_work);
    let nb = b.branches@.len() as int;
    let ni = b.items@.len() as int;
    let bm = (n + 1) * (n + 2);
    let im = (n + 1) * (2 * n + 2);
    assert(nb * (66 * ni + 1) <= bm * (66 * im + 1)) by (nonlinear_arith)
        requires
            0 <= nb <= bm,
            0 <= ni <= im,
    ;
    let r = regex_work(b);
    let rm = regex_len_work(n);
    assert(n * (r + 2) <= n * (rm + 2)) by (nonlinear_arith)
        requires
            n >= 0,
            r <= rm,
    ;
}

// ---- The anchoring scans' work (PW11, #1168) ----
//
// `Study::line_top` and `Study::asserted_top` count their steps on a
// `Meter`: one per entry of their memo, one per node of their pass, one
// per call of `anchor_branches` and `asserted` and per round of their
// loops over a body's branches, one per round of `anchor_item`'s loop
// (at most two) and of `first_significant`'s. `first_significant` is
// paid from a potential, `level (I + 2)` and the items left in the
// branch it scans: a landing in a `{0}` group's second branch lowers the
// level and starts a branch of at most `I` items. The bounds are in
// the pool's items `I`, its branches `B` and the arena's nodes `N`, as
// ints, so the arena-length form is the same bound at [`pool_in`]'s
// sizes.

/// PW11: `i` rounds of `w` steps. Opaque, reached only through
/// [`lemma_per`] and [`lemma_per_mono`], so the exec functions' queries
/// stay linear.
#[verifier::opaque]
spec fn per(i: int, w: int) -> int {
    i * w
}

/// PW11: the most steps `first_significant` takes on a branch of at
/// most `ni` items, in an arena of `n` nodes: `(N + 2) (I + 2)`.
spec fn sig_work(ni: int, n: int) -> int {
    per(n + 2, ni + 2)
}

/// PW11: the most steps `anchor_item` takes: its two rounds and one
/// `first_significant`.
spec fn aitem_work(ni: int, n: int) -> int {
    sig_work(ni, n) + 2
}

/// PW11: the most steps one `anchor_branches` takes: one, and per
/// branch (at most `nb`) one round, a `first_significant` and an
/// `anchor_item`.
spec fn abr_work(ni: int, nb: int, n: int) -> int {
    1 + per(nb, sig_work(ni, n) + aitem_work(ni, n) + 1)
}

/// PW11: the most steps one `asserted` takes: one, and per branch one
/// round and a `first_significant`.
spec fn asr_work(ni: int, nb: int, n: int) -> int {
    1 + per(nb, sig_work(ni, n) + 1)
}

/// PW11: a memoized pass over `n` nodes whose body scan costs at most
/// `w`: the memo's `n` entries, per node one and two scans, then one
/// scan of the whole pattern.
spec fn scan_work(n: int, w: int) -> int {
    n + per(n, 2 * w + 1) + w
}

/// PW11: the most steps `line_top` takes, in the pool's sizes.
spec fn line_work(b: Bodies, n: int) -> int {
    scan_work(n, abr_work(b.items@.len() as int, b.branches@.len() as int, n))
}

/// PW11: the most steps `asserted_top` takes, in the pool's sizes.
spec fn asserted_work(b: Bodies, n: int) -> int {
    scan_work(n, asr_work(b.items@.len() as int, b.branches@.len() as int, n))
}

/// PW11: [`line_work`] in the arena's length, at [`pool_in`]'s sizes.
spec fn line_len_work(n: int) -> int {
    scan_work(n, abr_work((n + 1) * (2 * n + 2), (n + 1) * (n + 2), n))
}

/// PW11: [`asserted_work`] in the arena's length, at [`pool_in`]'s
/// sizes.
spec fn asserted_len_work(n: int) -> int {
    scan_work(n, asr_work((n + 1) * (2 * n + 2), (n + 1) * (n + 2), n))
}

/// One more round of `w` takes [`per`] from `i` to `i + 1`.
proof fn lemma_per(i: int, w: int)
    requires
        0 <= i,
        0 <= w,
    ensures
        per(0, w) == 0,
        per(i, w) + w == per(i + 1, w),
        per(i, w) >= 0,
        w >= 1 ==> per(i, w) >= i,
{
    reveal(per);
    assert(i * w + w == (i + 1) * w) by (nonlinear_arith);
    assert(i * w >= 0) by (nonlinear_arith)
        requires
            0 <= i,
            0 <= w,
    ;
    assert(w >= 1 ==> i * w >= i) by (nonlinear_arith)
        requires
            0 <= i,
    ;
}

/// [`per`] grows with its rounds and their cost.
proof fn lemma_per_mono(i: int, w: int, i2: int, w2: int)
    requires
        0 <= i <= i2,
        0 <= w <= w2,
    ensures
        per(i, w) <= per(i2, w2),
{
    reveal(per);
    assert(i * w <= i2 * w2) by (nonlinear_arith)
        requires
            0 <= i <= i2,
            0 <= w <= w2,
    ;
}

/// The scans' bounds are at least one per round, and grow with the
/// pool's sizes.
proof fn lemma_scan_mono(ni: int, nb: int, ni2: int, nb2: int, n: int)
    requires
        0 <= ni <= ni2,
        0 <= nb <= nb2,
        0 <= n,
    ensures
        sig_work(ni, n) <= sig_work(ni2, n),
        abr_work(ni, nb, n) <= abr_work(ni2, nb2, n),
        asr_work(ni, nb, n) <= asr_work(ni2, nb2, n),
        scan_work(n, abr_work(ni, nb, n)) <= scan_work(n, abr_work(ni2, nb2, n)),
        scan_work(n, asr_work(ni, nb, n)) <= scan_work(n, asr_work(ni2, nb2, n)),
{
    lemma_per_mono(n + 2, ni + 2, n + 2, ni2 + 2);
    lemma_per(n + 1, ni + 2);
    lemma_per(n + 1, ni2 + 2);
    let s = sig_work(ni, n);
    let s2 = sig_work(ni2, n);
    lemma_per_mono(nb, s + aitem_work(ni, n) + 1, nb2, s2 + aitem_work(ni2, n) + 1);
    lemma_per_mono(nb, s + 1, nb2, s2 + 1);
    lemma_per(nb, s + 1);
    lemma_per(nb2, s2 + 1);
    lemma_per(nb, s + aitem_work(ni, n) + 1);
    lemma_per(nb2, s2 + aitem_work(ni2, n) + 1);
    let a = abr_work(ni, nb, n);
    let a2 = abr_work(ni2, nb2, n);
    lemma_per_mono(n, 2 * a + 1, n, 2 * a2 + 1);
    let r = asr_work(ni, nb, n);
    let r2 = asr_work(ni2, nb2, n);
    lemma_per_mono(n, 2 * r + 1, n, 2 * r2 + 1);
}

/// One more node takes a scan pass from `i` nodes to `i + 1`, and `i`
/// nodes, at most the arena's, are within [`scan_work`].
proof fn lemma_scan_step(n: int, w: int, i: int)
    requires
        0 <= i,
        0 <= n,
        1 <= w,
    ensures
        per(0, 2 * w + 1) == 0,
        per(i, 2 * w + 1) + 2 * w + 1 == per(i + 1, 2 * w + 1),
        per(i, 2 * w + 1) >= i,
        i <= n ==> n + per(i, 2 * w + 1) + w <= scan_work(n, w),
{
    lemma_per(i, 2 * w + 1);
    if i <= n {
        lemma_per_mono(i, 2 * w + 1, n, 2 * w + 1);
    }
}

/// PW11 in the arena's length (#1168): with the pool at [`pool_in`]'s
/// sizes, `line_top` is within [`line_len_work`] and `asserted_top`
/// within [`asserted_len_work`].
proof fn lemma_scan_len(b: Bodies, n: int)
    requires
        n >= 0,
        pool_in(b, n),
    ensures
        line_work(b, n) <= line_len_work(n),
        asserted_work(b, n) <= asserted_len_work(n),
{
    assert(0 <= (n + 1) * (2 * n + 2)) by (nonlinear_arith)
        requires
            n >= 0,
    ;
    lemma_scan_mono(b.items@.len() as int, b.branches@.len() as int, (n + 1) * (2 * n + 2), (n + 1) * (n + 2), n);
}

// ---- The start bitmap's work (PW11, #1168) ----
//
// `Study::start_bits` counts its steps on a `Meter`: one per entry of its
// memo, one per node of its pass, one per call of `bits_branches` and per
// round of its loop over a body's branches and of its loop over a
// branch's items, one per call of `bits_item`, and in
// `next_significant` one per entry of its table and per round of its
// loop. The bounds are in the pool's items `I`, its branches `B` and the
// arena's nodes `N`, as ints, so the arena-length form is the same bound
// at [`pool_in`]'s sizes.

/// PW11: the most steps `next_significant` takes on a branch of at most
/// `ni` items: its table's `len + 1` entries and `len` rounds.
spec fn nsig_work(ni: int) -> int {
    2 * ni + 1
}

/// PW11: the most steps one `bits_item` takes: one, at most one
/// `next_significant` (through `lookahead_jump`), and at most `c` for
/// its leaf's loops over a class's ranges or a case set's members
/// ([`leaves_cost`]).
spec fn bitem_work(ni: int, c: int) -> int {
    nsig_work(ni) + 1 + c
}

/// PW11: the most steps one round of `bits_branches`' loop over a
/// branch's items takes: one, and a `bits_item`.
spec fn bround_work(ni: int, c: int) -> int {
    bitem_work(ni, c) + 1
}

/// PW11: the most steps `bits_branches` takes on one branch: one, and at
/// most `ni + 1` rounds over its items (a round moves on by at least
/// one item; the last finds none).
spec fn bbranch_work(ni: int, c: int) -> int {
    1 + per(ni + 1, bround_work(ni, c))
}

/// PW11: the most steps one `bits_branches` takes: one, and per branch
/// (at most `nb`) [`bbranch_work`].
spec fn brs_work(ni: int, nb: int, c: int) -> int {
    1 + per(nb, bbranch_work(ni, c))
}

/// PW11: the most rounds a class leaf's bits take over its ranges `r`
/// and property items `p` ([`Study::class_leaf_bits`]): `all_above_255`,
/// `matches_above_255` and `class_bits`' three passes, at most one each
/// (`5 r`), and at most one `ClassSet::bitmap_below_256`
/// ([`cg_pcre2_syntax::ir::bitmap_bound`]).
spec fn cls_work(set: ClassSet) -> nat {
    (5 * set.ranges@.len() + cg_pcre2_syntax::ir::bitmap_bound(set.ranges@.len() as int, set.props@.len() as int)) as nat
}

/// PW11: the most rounds a leaf's bits take in its own size: a case
/// set's members, or a class's [`cls_work`].
spec fn leaf_cost(l: Option<Leaf<'_>>) -> nat {
    match l {
        Some(Leaf::CaseSet(ms)) => ms@.len(),
        Some(Leaf::Class(s, _)) => cls_work(*s),
        _ => 0,
    }
}

/// PW11: the leaves' [`leaf_cost`]s, summed. One `bits_item` takes at
/// most one leaf's (`lemma_leaf_le`).
spec fn leaves_cost(s: Seq<Option<Leaf<'_>>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        leaves_cost(s.drop_last()) + leaf_cost(s.last())
    }
}

/// One leaf's cost is within the leaves'.
proof fn lemma_leaf_le(s: Seq<Option<Leaf<'_>>>, t: int)
    requires
        0 <= t < s.len(),
    ensures
        leaf_cost(s[t]) <= leaves_cost(s),
    decreases s.len(),
{
    if t < s.len() - 1 {
        lemma_leaf_le(s.drop_last(), t);
        assert(s.drop_last()[t] == s[t]);
    }
}

/// PW11: the class size of a node, as the IR says it: a class's
/// [`cls_work`], and a literal's caseless set's at most four members.
spec fn node_cls(node: Node) -> nat {
    match node.kind {
        NodeKind::Class(set) => cls_work(*set),
        NodeKind::Literal(_) | NodeKind::CaselessLiteral(_) => 4,
        _ => 0,
    }
}

/// PW11: the first `i` nodes' [`node_cls`], summed: the class-size term
/// of the start bitmap's bound, `R = cls_size(nodes, N)`, which
/// [`Study::all_leaves`]' leaves are within.
spec fn cls_size(nodes: Seq<Node>, i: int) -> nat
    decreases i,
{
    if i <= 0 || i > nodes.len() {
        0
    } else {
        cls_size(nodes, i - 1) + node_cls(nodes[i - 1])
    }
}

/// PW11: a memoized pass over `n` nodes whose body scan costs at most
/// `w`: the memo's `n` entries, per node one and one scan, then one scan
/// of the whole pattern.
spec fn sbits_work(n: int, w: int) -> int {
    n + per(n, w + 1) + w
}

/// PW11: the most steps `start_bits` takes, in the pool's sizes and the
/// leaves' class sizes `c`.
spec fn bits_work(b: Bodies, n: int, c: int) -> int {
    sbits_work(n, brs_work(b.items@.len() as int, b.branches@.len() as int, c))
}

/// PW11: [`bits_work`] in the arena's length, at [`pool_in`]'s sizes.
spec fn bits_len_work(n: int, c: int) -> int {
    sbits_work(n, brs_work((n + 1) * (2 * n + 2), (n + 1) * (n + 2), c))
}

/// The start bitmap's bounds are at least one per round, and grow with
/// the pool's sizes and the class sizes.
proof fn lemma_bits_mono(ni: int, nb: int, ni2: int, nb2: int, n: int, c: int, c2: int)
    requires
        0 <= ni <= ni2,
        0 <= nb <= nb2,
        0 <= n,
        0 <= c <= c2,
    ensures
        1 <= bbranch_work(ni, c) <= bbranch_work(ni2, c2),
        1 <= brs_work(ni, nb, c) <= brs_work(ni2, nb2, c2),
        sbits_work(n, brs_work(ni, nb, c)) <= sbits_work(n, brs_work(ni2, nb2, c2)),
{
    lemma_per(ni + 1, bround_work(ni, c));
    lemma_per(ni2 + 1, bround_work(ni2, c2));
    lemma_per_mono(ni + 1, bround_work(ni, c), ni2 + 1, bround_work(ni2, c2));
    lemma_per(nb, bbranch_work(ni, c));
    lemma_per(nb2, bbranch_work(ni2, c2));
    lemma_per_mono(nb, bbranch_work(ni, c), nb2, bbranch_work(ni2, c2));
    let w = brs_work(ni, nb, c);
    let w2 = brs_work(ni2, nb2, c2);
    lemma_per_mono(n, w + 1, n, w2 + 1);
}

/// One more node takes the start bitmap's pass from `i` nodes to `i +
/// 1`, and `i` nodes, at most the arena's, are within [`sbits_work`].
proof fn lemma_sbits_step(n: int, w: int, i: int)
    requires
        0 <= i,
        0 <= n,
        1 <= w,
    ensures
        per(0, w + 1) == 0,
        per(i, w + 1) + w + 1 == per(i + 1, w + 1),
        per(i, w + 1) >= i,
        i <= n ==> n + per(i, w + 1) + w <= sbits_work(n, w),
{
    lemma_per(i, w + 1);
    if i <= n {
        lemma_per_mono(i, w + 1, n, w + 1);
    }
}

/// PW11 in the arena's length (#1168): with the pool at [`pool_in`]'s
/// sizes and the leaves' class sizes `c` within `c2`, `start_bits` is
/// within [`bits_len_work`] at `c2`.
proof fn lemma_bits_len(b: Bodies, n: int, c: int, c2: int)
    requires
        n >= 0,
        pool_in(b, n),
        0 <= c <= c2,
    ensures
        bits_work(b, n, c) <= bits_len_work(n, c2),
{
    assert(0 <= (n + 1) * (2 * n + 2)) by (nonlinear_arith)
        requires
            n >= 0,
    ;
    lemma_bits_mono(b.items@.len() as int, b.branches@.len() as int, (n + 1) * (2 * n + 2), (n + 1) * (n + 2), n, c, c2);
}

/// [`bits_len_work`] grows with the class sizes.
proof fn lemma_bits_len_cls(n: int, c: int, c2: int)
    requires
        n >= 0,
        0 <= c <= c2,
    ensures
        bits_len_work(n, c) <= bits_len_work(n, c2),
{
    let ni = (n + 1) * (2 * n + 2);
    let nb = (n + 1) * (n + 2);
    assert(0 <= ni && 0 <= nb) by (nonlinear_arith)
        requires
            n >= 0,
            ni == (n + 1) * (2 * n + 2),
            nb == (n + 1) * (n + 2),
    ;
    lemma_bits_mono(ni, nb, ni, nb, n, c, c2);
}

// ---- The bodies' work (PW11, #1168) ----
//
// `Bodies::build` counts its steps on a `Meter`: one per entry of its two
// per-node tables, one per node of its pass, one per call of `add_plain`
// and `add_cond`, one per round of `add_plain`'s loop over an
// alternation's alternatives, and one per round of `push_items`' walk,
// which pops each node of a branch's unfolded sequence once
// ([`walk`]). A walk is within the nodes below its branch and itself
// ([`lemma_walk_len`], as [`lemma_flat_len`] for the items), so in an
// arena in which no node has two parents each body costs at most
// `2 N + 2` ([`lemma_dsz_tree`]).

/// PW11: the rounds [`Bodies::push_items`] takes on the branch `id`: one
/// for `id`, and for a sequence its items' walks.
spec fn walk(nodes: Seq<Node>, id: NodeId) -> int
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    if k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Concat(items) => 1 + walks(nodes, items@, k),
            _ => 1,
        }
    } else {
        1
    }
}

/// [`walk`] of each of `ids` below `k`, summed.
spec fn walks(nodes: Seq<Node>, ids: Seq<NodeId>, k: int) -> int
    decreases k, 0int, ids.len(),
{
    if ids.len() == 0 {
        0
    } else if ids.last().spec_index() < k {
        walks(nodes, ids.drop_last(), k) + walk(nodes, ids.last())
    } else {
        walks(nodes, ids.drop_last(), k)
    }
}

/// The rounds [`Bodies::push_items`]' stack has left: its entries'
/// [`walk`]s.
spec fn wk_stack(nodes: Seq<Node>, st: Seq<NodeId>) -> int
    decreases st.len(),
{
    if st.len() == 0 {
        0
    } else {
        walk(nodes, st.last()) + wk_stack(nodes, st.drop_last())
    }
}

/// A walk is at least its own round, and the sums are not negative.
proof fn lemma_walk_ge(nodes: Seq<Node>, id: NodeId)
    ensures
        walk(nodes, id) >= 1,
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    if k < nodes.len() {
        if let NodeKind::Concat(items) = nodes[k].kind {
            lemma_walks_ge(nodes, items@, k);
        }
    }
}

proof fn lemma_walks_ge(nodes: Seq<Node>, ids: Seq<NodeId>, k: int)
    ensures
        walks(nodes, ids, k) >= 0,
    decreases k, 0int, ids.len(),
{
    if ids.len() > 0 {
        lemma_walks_ge(nodes, ids.drop_last(), k);
        if ids.last().spec_index() < k {
            lemma_walk_ge(nodes, ids.last());
        }
    }
}

proof fn lemma_wk_stack_ge(nodes: Seq<Node>, st: Seq<NodeId>)
    ensures
        wk_stack(nodes, st) >= 0,
    decreases st.len(),
{
    if st.len() > 0 {
        lemma_wk_stack_ge(nodes, st.drop_last());
        lemma_walk_ge(nodes, st.last());
    }
}

/// [`walks`] of ids below `k` is the first one's and the rest's.
proof fn lemma_walks_cons(nodes: Seq<Node>, ids: Seq<NodeId>, k: int)
    requires
        ids.len() > 0,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < k,
    ensures
        walks(nodes, ids, k) == walk(nodes, ids[0]) + walks(nodes, ids.subrange(1, ids.len() as int), k),
    decreases ids.len(),
{
    let t = ids.subrange(1, ids.len() as int);
    if ids.len() == 1 {
        assert(ids.drop_last() =~= Seq::<NodeId>::empty());
        assert(t =~= Seq::<NodeId>::empty());
        assert(ids.last() == ids[0]);
    } else {
        let d = ids.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).spec_index() < k by {
            assert(d[j] == ids[j]);
        }
        lemma_walks_cons(nodes, d, k);
        assert(d.subrange(1, d.len() as int) =~= t.drop_last());
        assert(t.last() == ids.last());
        assert(d[0] == ids[0]);
        assert(ids.last() == ids[ids.len() - 1]);
        assert(ids.last().spec_index() < k);
    }
}

/// A walk is within the nodes below its branch and itself.
proof fn lemma_walk_len(nodes: Seq<Node>, id: NodeId)
    requires
        below_all(nodes),
        id.spec_index() < nodes.len(),
    ensures
        walk(nodes, id) <= dsz(nodes, id.spec_index() as int) + 1,
    decreases id.spec_index(), 1int,
{
    let k = id.spec_index() as int;
    lemma_dsz_ge(nodes, k);
    match nodes[k].kind {
        NodeKind::Concat(items) => {
            assert(children_below(&nodes[k].kind, k));
            lemma_walks_len(nodes, k, items@, items@.len() as int);
            assert(items@.subrange(0, items@.len() as int) =~= items@);
        },
        _ => {},
    }
}

/// [`walks`] of the children `s[..j]` of node `k` are within [`dlist`].
proof fn lemma_walks_len(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int)
    requires
        below_all(nodes),
        0 <= k < nodes.len(),
        0 <= j <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        walks(nodes, s.subrange(0, j), k) <= dlist(nodes, k, s, j),
    decreases k, 0int, j,
{
    let p = s.subrange(0, j);
    if j == 0 {
        assert(p.len() == 0);
    } else {
        assert(s[j - 1].spec_index() < k);
        assert(p.last() == s[j - 1]);
        assert(p.drop_last() =~= s.subrange(0, j - 1));
        lemma_walks_len(nodes, k, s, j - 1);
        lemma_walk_len(nodes, s[j - 1]);
    }
}

/// [`dlist`] grows with the children it takes.
proof fn lemma_dlist_mono(nodes: Seq<Node>, k: int, s: Seq<NodeId>, j: int, j2: int)
    requires
        0 <= j <= j2 <= s.len(),
    ensures
        dlist(nodes, k, s, j) <= dlist(nodes, k, s, j2),
    decreases j2 - j,
{
    if j < j2 {
        lemma_dlist_mono(nodes, k, s, j, j2 - 1);
        if s[j2 - 1].spec_index() < k {
            lemma_dsz_ge(nodes, s[j2 - 1].spec_index() as int);
        }
    }
}

/// PW11: the most steps one `add_plain` or `add_cond` takes in an arena
/// of `n` nodes in which no node has two parents, on a body at or below
/// the last node.
spec fn body_work(n: int) -> int {
    2 * n
}

/// PW11: the most steps `Bodies::build` takes in an arena of `n` nodes
/// in which no node has two parents: its tables' `2 N` entries, per node
/// one and a body, then the whole pattern's body.
spec fn build_work(n: int) -> int {
    2 * n + per(n, body_work(n) + 1) + body_work(n)
}

/// One more node takes `build`'s pass from `i` nodes to `i + 1`, and `i`
/// nodes, at most the arena's, are within [`build_work`].
proof fn lemma_build_step(n: int, i: int)
    requires
        0 <= i,
        0 <= n,
    ensures
        per(0, body_work(n) + 1) == 0,
        per(i, body_work(n) + 1) + body_work(n) + 1 == per(i + 1, body_work(n) + 1),
        per(i, body_work(n) + 1) >= i,
        i <= n ==> 2 * n + per(i, body_work(n) + 1) + body_work(n) <= build_work(n),
{
    lemma_per(i, body_work(n) + 1);
    if i <= n {
        lemma_per_mono(i, body_work(n) + 1, n, body_work(n) + 1);
    }
}

/// PW11: the groups [`Study::scan`] reads at node `k`: a back reference's,
/// or a condition's on groups or recursions (all of them, though `scan`
/// reads only a list of more than one).
spec fn sref(nodes: Seq<Node>, k: int) -> nat {
    if 0 <= k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Backref(g) => g@.len(),
            NodeKind::Conditional(c) => match c.cond {
                Condition::Group(g) => g@.len(),
                Condition::Recursion(g) => g@.len(),
                _ => 0,
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// PW11: [`sref`] of the first `j` nodes, summed: `G` for `j = N`.
spec fn srefs(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if 0 < j <= nodes.len() {
        srefs(nodes, j - 1) + sref(nodes, j - 1)
    } else {
        0
    }
}

/// PW11: the most steps the study up to its compile facts takes
/// ([`study_of`]) in an arena of `n` nodes in which no node has two
/// parents, whose nodes name `g` groups ([`srefs`]): the bodies, the
/// leaves (`n`), the scan (`n + g`) and the compile facts.
spec fn of_len_work(n: int, g: int) -> int {
    build_work(n) + n + (n + g) + facts_len_work(n)
}

/// PW11: the most steps `bitmap_pair_in` takes: a round per character
/// below 256 at most.
spec fn pair_work() -> int {
    256
}

/// PW11: the most steps [`code_units`] takes, in the arena's length: an
/// asserted code unit scan and a start-of-line scan.
spec fn units_len_work(n: int) -> int {
    asserted_len_work(n) + line_len_work(n)
}

/// PW11: the most steps [`study_bitmap`] takes, in the arena's length:
/// the start bitmap and `bitmap_pair`.
spec fn sbitmap_len_work(n: int, c: int) -> int {
    bits_len_work(n, c) + pair_work()
}

/// PW11: the most steps [`run_parts`] takes in an arena of `n` nodes in
/// which no node has two parents, naming `g` groups, whose classes have
/// the size `c` ([`cls_size`]), with `p` capture groups: [`study_of`],
/// the whole pattern's facts, the anchoring scan, [`code_units`],
/// [`study_bitmap`] and the minimum length ([`mlen_len_work`]).
spec fn run_len_work(n: int, g: int, c: int, p: int) -> int {
    of_len_work(n, g) + regex_len_work(n) + line_len_work(n) + units_len_work(n) + sbitmap_len_work(n, c)
        + mlen_len_work(n, g, p)
}

/// PW11: the most steps the minimum length takes in an arena of `n`
/// nodes in which no node has two parents, whose nodes name `g` groups
/// ([`srefs`]), with `p` capture groups: [`MinLength::new`]
/// ([`minlength_new_work`], its children fewer than `n`) and one
/// [`MinLength::run`], its rounds and their own loops (PW5's
/// [`minlength_bound`] at [`pool_in`]'s sizes, its references' groups
/// within `g`).
#[verifier::opaque]
spec fn mlen_len_work(n: int, g: int, p: int) -> int {
    2 * (p + 1) + 6 * n + MAX_CACHE_BACKREF + 1 + minlength_len_rounds(n) * (1130 * (g + 1) + 1)
}

/// [`mlen_len_work`] is not negative, so a study that stops before the
/// minimum length is within it.
proof fn lemma_mlen_ge(n: int, g: int, p: int)
    requires
        n >= 0,
        g >= 0,
        p >= 0,
    ensures
        mlen_len_work(n, g, p) >= 0,
{
    reveal(mlen_len_work);
    let rm = minlength_len_rounds(n);
    let c = (CALL_LIMIT + 2) as int;
    assert(rm * (1130 * (g + 1) + 1) >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            g >= 0,
            c >= 0,
            rm == c * ((n + 1) * (n + 2) * ((n + 1) * (2 * n + 2) + 1) + 1),
    ;
}

/// A back reference's groups are among [`sref`]'s, so [`refs`] is within
/// [`srefs`].
proof fn lemma_refs_srefs(nodes: Seq<Node>, j: int)
    ensures
        refs(nodes, j) <= srefs(nodes, j),
    decreases j,
{
    if 0 < j <= nodes.len() {
        lemma_refs_srefs(nodes, j - 1);
    }
}

/// PW11: the minimum length in the arena's length: [`MinLength::new`]'s
/// steps and one [`MinLength::run`]'s are within [`mlen_len_work`].
proof fn lemma_mlen_len(st: &Study, n: int, g: int)
    requires
        st.wf(),
        tree(st.ir.nodes@),
        n == st.ir.nodes@.len(),
        g == srefs(st.ir.nodes@, n),
        pool_in(st.bodies, n),
    ensures
        minlength_bound(st) >= 0,
        minlength_new_work(st.ir) + minlength_bound(st) <= mlen_len_work(n, g, st.ir.captures as int),
{
    let ir = st.ir;
    crate::compile::work::lemma_usz_tree(ir, 0);
    lemma_minlength_len(st, n);
    lemma_kf(st);
    lemma_kr(st);
    lemma_round(0, kr(st), minlength_rounds(st));
    lemma_refs_srefs(ir.nodes@, n);
    reveal(kr);
    reveal(mlen_len_work);
    let rm = minlength_len_rounds(n);
    let k1 = kr(st) + 1;
    let kg = 1130 * (g + 1) + 1;
    let c = (CALL_LIMIT + 2) as int;
    assert(rm >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            c >= 0,
            rm == c * ((n + 1) * (n + 2) * ((n + 1) * (2 * n + 2) + 1) + 1),
    ;
    assert(rm * k1 <= rm * kg) by (nonlinear_arith)
        requires
            rm >= 0,
            k1 <= kg,
    ;
}

/// The arena-length bounds are not negative, so a part that does not run
/// is within its bound.
proof fn lemma_len_ge(n: int)
    requires
        n >= 0,
    ensures
        build_work(n) >= 0,
        regex_len_work(n) >= 0,
        facts_len_work(n) >= 0,
        line_len_work(n) >= 0,
        asserted_len_work(n) >= 0,
        forall|c: int| c >= 0 ==> #[trigger] bits_len_work(n, c) >= 0,
{
    let ni = (n + 1) * (2 * n + 2);
    let nb = (n + 1) * (n + 2);
    assert(ni >= 0 && nb >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            ni == (n + 1) * (2 * n + 2),
            nb == (n + 1) * (n + 2),
    ;
    lemma_build_step(n, 0);
    lemma_build_step(n, n);
    reveal(regex_len_work);
    reveal(facts_len_work);
    assert(nb * (66 * ni + 1) >= 0) by (nonlinear_arith)
        requires
            ni >= 0,
            nb >= 0,
    ;
    assert(n * (regex_len_work(n) + 2) >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            regex_len_work(n) >= 0,
    ;
    lemma_per(n + 2, ni + 2);
    let s = sig_work(ni, n);
    lemma_per(nb, s + aitem_work(ni, n) + 1);
    lemma_per(nb, s + 1);
    let a = abr_work(ni, nb, n);
    let r = asr_work(ni, nb, n);
    lemma_per(n, 2 * a + 1);
    lemma_per(n, 2 * r + 1);
    assert forall|c: int| c >= 0 implies #[trigger] bits_len_work(n, c) >= 0 by {
        lemma_bits_mono(ni, nb, ni, nb, n, c, c);
        let w = brs_work(ni, nb, c);
        lemma_per(n, w + 1);
    }
}

/// PW5: the most steps [`MinLength::new`] takes on `ir`: its two
/// per-group tables (`C + 1` entries each), its three passes over the
/// arena and the two per-node tables, the children the reverse pass
/// visits, and the backreference cache (`MAX_CACHE_BACKREF + 1`
/// entries).
spec fn minlength_new_work(ir: &Ir) -> nat {
    (2 * (ir.captures as nat + 1) + 5 * ir.nodes@.len() + crate::compile::work::kids_total(ir.nodes@, ir.nodes@.len() as int)
        + MAX_CACHE_BACKREF + 1) as nat
}

proof fn lemma_kr(st: &Study)
    ensures
        kr(st) >= MAX_CACHE_BACKREF + CALL_LIMIT + 2,
{
    reveal(kr);
}

proof fn lemma_kf(st: &Study)
    ensures
        kf(st) >= 1,
{
    let b = st.bodies.branches@.len() as int;
    let i = st.bodies.items@.len() as int;
    assert(b * (i + 1) >= 0) by (nonlinear_arith)
        requires
            b >= 0,
            i >= 0,
    ;
}

/// Branches of at most `m` items each, from `from` on, have at most `m`
/// items per branch in all.
proof fn lemma_lens_le(s: Seq<Seq<NodeId>>, from: int, m: int)
    requires
        0 <= from,
        m >= 0,
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).len() <= m,
    ensures
        lens(s, from) <= (if from < s.len() { s.len() - from } else { 0 }) * m,
    decreases s.len() - from,
{
    if from < s.len() {
        lemma_lens_le(s, from + 1, m);
        assert((s.len() - from) * m == (if from + 1 < s.len() { s.len() - (from + 1) } else { 0 }) * m + m) by (nonlinear_arith)
            requires
                from < s.len(),
        ;
    }
}

/// A frame just entered for a sound list has less work than [`kf`].
proof fn lemma_enter_rem(st: &Study, f: Frame)
    requires
        st.view_ok(f),
        f.bi == 0,
        f.ii == 0,
    ensures
        f.rem() + 1 <= kf(st),
{
    let b = st.bodies;
    let l = f.branches;
    let s = f.bview@;
    let n = s.len() as int;
    let bb = b.branches@.len() as int;
    let ii = b.items@.len() as int;
    assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k]).len() <= ii by {
        assert(branch_in(b.items@, b.branches@, l.start + k, l.bound@));
    }
    lemma_lens_le(s, 1, ii);
    lemma_lens_nonneg(s, 1);
    if n > 0 {
        assert(s[0].len() <= ii);
        assert(n <= bb);
        assert(f.rem() <= n + n * ii) by (nonlinear_arith)
            requires
                f.rem() == n + s[0].len() + lens(s, 1),
                s[0].len() <= ii,
                lens(s, 1) <= (n - 1) * ii,
                n >= 1,
        ;
        assert(n + n * ii <= bb * (ii + 1)) by (nonlinear_arith)
            requires
                1 <= n <= bb,
                ii >= 0,
        ;
    } else {
        assert(bb * (ii + 1) >= 0) by (nonlinear_arith)
            requires
                bb >= 0,
                ii >= 0,
        ;
    }
}

/// How upstream's compile_branch() lays out repeat `r` of a group: whether
/// the bytecode holds two or more copies of the group, and whether it holds
/// exactly one copy repeated without limit (which becomes an S bracket when
/// the group can match empty). A repeat `{1}`, or one of a DEFINE group
/// (or another always-false condition with one branch), is ignored; a
/// group with a minimum of 0 is one copy when the maximum is 1 or
/// unlimited and `max` nested copies otherwise; with a minimum of `n`, it
/// is `n` copies, then `max - n` more when the maximum is limited. An
/// assertion's unlimited maximum is one more than its minimum.
fn upstream_copies(ir: &Ir, r: &Repeat) -> (bool, bool) {
    let child = ir.get(r.child).map(|n: &Node| -> (k: &NodeKind) ensures *k == n.kind { &n.kind });
    let max = match child {
        Some(NodeKind::Conditional(c)) => {
            if c.no.is_none() && matches!(c.cond, Condition::Define | Condition::Version(false)) {
                return (false, false);
            }
            r.max
        },
        Some(NodeKind::Lookaround(_)) | Some(NodeKind::ScanSubstring { .. }) => match r.max {
            None => Some(r.min.saturating_add(1)),
            m => m,
        },
        _ => r.max,
    };
    match max {
        Some(m) => (m >= 2, false),
        None => (r.min >= 2, r.min <= 1),
    }
}

impl<'s, 'a> MinLength<'s, 'a> {
    /// Its steps (PW5, #1168): one per table entry, each table charged
    /// before its reservation, and one per node and child the passes
    /// visit ([`minlength_new_work`]).
    fn new(st: &'s Study<'a>, Tracked(mt): Tracked<&mut crate::compile::work::Meter>) -> (r: Result<Self, CompileError>)
        requires
            st.wf(),
        ensures
            r matches Ok(m) ==> m.inv() && m.st == st && m.count == 0 && m.frames@.len() == 0 && m.work@ == 0 && m.steps@
                == 0,
            final(mt).n <= old(mt).n + minlength_new_work(st.ir),
            // Its passes, at least (PW11).
            r is Ok ==> final(mt).n >= old(mt).n + 5 * st.ir.nodes@.len(),
    {
        let ir = st.ir;
        let ghost nn = ir.nodes@.len();
        let ghost g1: nat = ir.captures as nat + 1;
        let n = usize::try_from(ir.captures)
            .map_err(|_| internal())?
            .saturating_add(1);
        proof {
            mt.n = mt.n + n as nat;
        }
        // Upstream's find_bracket() finds the first capture in pattern
        // order; another one with the same number exists only with `(?|`.
        let mut first: Vec<Option<(NodeId, usize, usize)>> = filled(n, None)?;
        // (A `for (index, node) in ir.nodes.iter().enumerate()` loop.)
        let mut index = 0;
        while index < ir.nodes.len()
            invariant
                n <= g1,
                index <= nn,
                nn == ir.nodes@.len(),
                mt.n == old(mt).n + n + index,
            decreases ir.nodes@.len() - index,
        {
            proof {
                mt.n = mt.n + 1;
            }
            let node = &ir.nodes[index];
            // (A let chain.)
            if let NodeKind::Capture { group, .. } = node.kind {
                if let Some(slot) = first.get_mut(group as usize) {
                    match *slot {
                        Some((_, start, _)) if start <= node.span.start => {}
                        _ => *slot = Some((NodeId::new(index), node.span.start, node.span.end)),
                    }
                }
            }
            index += 1;
        }
        // Upstream's bytecode holds some repeated groups as several copies,
        // and an unlimited repeat of a group that can match empty as an S
        // bracket; find_minlength() sees both through find_bracket() (#1383).
        // `copied[i]`: node `i` is inside a group upstream copies, so a
        // capture there is followed by another copy with its number.
        // `only[i]`: node `i` is the one copy of an unlimited repeat.
        let len = ir.nodes.len();
        proof {
            mt.n = mt.n + 2 * len as nat;
        }
        // Each charge is pinned by an equality, so none can be dropped
        // without failing the proof (PW5).
        let ghost b2 = old(mt).n + n + 3 * nn;
        let mut copied: Vec<bool> = filled(len, false)?;
        let mut only: Vec<bool> = filled(len, false)?;
        // Children have smaller indices than their nodes, so a node's own
        // flag is final before its children are visited. (A `for` loop
        // over the arena in reverse.)
        let mut index = len;
        while index > 0
            invariant
                index <= ir.nodes@.len(),
                len == nn,
                nn == ir.nodes@.len(),
                mt.n == b2 + (nn - index) + crate::compile::work::kids_total(ir.nodes@, nn as int)
                    - crate::compile::work::kids_total(ir.nodes@, index as int),
            decreases index,
        {
            index -= 1;
            proof {
                mt.n = mt.n + 1;
            }
            let kind = &ir.nodes[index].kind;
            let (many, one) = match kind {
                NodeKind::Repeat(r) => upstream_copies(ir, r),
                _ => (false, false),
            };
            let inside = many || copied.get(index).copied().unwrap_or(false);
            let count = child_count(kind);
            let mut c = 0;
            while c < count
                invariant
                    c <= count,
                    count == crate::compile::measure::child_seq(&ir.nodes@[index as int].kind).len(),
                    mt.n == b2 + (nn - index) + crate::compile::work::kids_total(ir.nodes@, nn as int)
                        - crate::compile::work::kids_total(ir.nodes@, index as int + 1) + c,
                decreases count - c,
            {
                proof {
                    mt.n = mt.n + 1;
                }
                if let Some(child) = child_at(kind, c) {
                    if inside {
                        if let Some(s) = copied.get_mut(child.index()) {
                            *s = true;
                        }
                    }
                    if one {
                        if let Some(s) = only.get_mut(child.index()) {
                            *s = true;
                        }
                    }
                }
                c += 1;
            }
        }
        proof {
            mt.n = mt.n + n as nat;
        }
        let ghost b3 = old(mt).n + 2 * n + 4 * nn + crate::compile::work::kids_total(ir.nodes@, nn as int);
        let mut captures: Vec<Option<(NodeId, bool, bool)>> = filled(n, None)?;
        // (A `for node in &ir.nodes` loop.)
        let mut index = 0;
        while index < ir.nodes.len()
            invariant
                index <= nn,
                nn == ir.nodes@.len(),
                mt.n == b3 + index,
            decreases ir.nodes@.len() - index,
        {
            proof {
                mt.n = mt.n + 1;
            }
            let node = &ir.nodes[index];
            // (A let chain.)
            if let NodeKind::Capture { group, .. } = node.kind {
                if let Some(Some((id, _, end))) = first.get(group as usize) {
                    let id = *id;
                    let copies = copied.get(id.index()).copied().unwrap_or(false);
                    // An unlimited repeat's one copy is an S bracket when the
                    // group can match empty (as `MinLength::item`'s
                    // `s_last`).
                    let s = only.get(id.index()).copied().unwrap_or(false) && st.group_facts(id)?.ret < 0;
                    if let Some(slot) = captures.get_mut(group as usize) {
                        let later = slot.is_some_and(|p: (NodeId, bool, bool)| p.1) || node.span.start
                            >= *end || copies;
                        *slot = Some((id, later, s));
                    }
                }
            }
            index += 1;
        }
        // Only backreferences read the cache.
        let size = if ir.facts.max_backref > 0 {
            usize::try_from(MAX_CACHE_BACKREF).map_err(|_| internal())?.saturating_add(1)
        } else {
            0
        };
        proof {
            mt.n = mt.n + size as nat;
            assert(mt.n == old(mt).n + 2 * n + 5 * nn + crate::compile::work::kids_total(ir.nodes@, nn as int) + size);
            assert(mt.n <= old(mt).n + minlength_new_work(st.ir));
        }
        let mut cache = filled(size, -1)?;
        proof {
            reveal(chain_ok);
        }
        if let Some(c) = cache.first_mut() {
            *c = 0;
        }
        Ok(MinLength {
            st,
            unset_backref: ir.options.compile & MATCH_UNSET_BACKREF != 0,
            dupcap: ir.facts.has_branch_reset,
            count: 0,
            cache,
            stores: 0,
            chain: Vec::new(),
            captures,
            frames: Vec::new(),
            work: Ghost(0),
            steps: Ghost(0),
        })
    }

    /// find_minlength() on the whole pattern: the length, or `None` when
    /// upstream gives up. The loop's body is [`MinLength::round`], so
    /// `run` verifies at the default limit (#1562).
    fn run(&mut self) -> Result<Option<i32>, CompileError>
        requires
            old(self).inv(),
            old(self).count == 0,
            old(self).frames@.len() == 0,
            old(self).work@ == 0,
            old(self).steps@ == 0,
        ensures
            final(self).st == old(self).st,
            final(self).work@ <= minlength_rounds(old(self).st),
            final(self).work@ + final(self).steps@ <= minlength_bound(old(self).st),
            // Counts (PW11 adds them to the study's meter).
            final(self).work@ >= 0,
            final(self).steps@ >= 0,
    {
        proof {
            lemma_kf(self.st);
            lemma_kr(self.st);
            lemma_round(0, kr(self.st), minlength_rounds(self.st));
        }
        let root = self.st.branches(Body::Plain(self.st.ir.root))?;
        if !self.enter(root, false, None)? {
            return Ok(None);
        }
        let ghost st0 = self.st;
        // Each round ([`MinLength::round`]) reads an item, finishes a
        // branch or a frame, or calls a group (which spends one of the
        // limited calls). Each lowers the work left by at least one (PW5).
        loop
            invariant
                self.inv(),
                self.st == st0,
                self.frames@.len() > 0,
                kf(st0) >= 1,
                kr(st0) >= MAX_CACHE_BACKREF,
                self.work@ >= 0,
                self.work@ + self.pot() <= minlength_rounds(st0),
                0 <= self.steps@ <= mul(self.work@, kr(st0)),
            decreases self.pot(),
        {
            let ghost c0 = self.count;
            let ghost fs0 = self.frames@;
            proof {
                lemma_fm_nonneg(fs0);
                lemma_fm_nonneg(fs0.drop_last());
                lemma_rem_nonneg(fs0.last());
                super::possess::lemma_kp_mul(0, lim(c0), kf(st0));
                assert(self.pot() >= 1);
            }
            self.work = Ghost(self.work@ + 1);
            // This round's own loops take at most `kr` steps, which the
            // bound holds room for (PW5).
            proof {
                let w = self.work@;
                let k = kr(st0);
                let r = minlength_rounds(st0);
                assert(w <= r);
                lemma_round(w, k, r);
            }
            if let Round::Done(v) = self.round()? {
                return Ok(v);
            }
            proof {
                lemma_fm_nonneg(self.frames@);
                super::possess::lemma_kp_mul(0, lim(self.count), kf(st0));
            }
        }
    }

    /// One round of [`MinLength::run`]: reads an item, finishes a branch
    /// or a frame, or calls a group (which spends one of the limited
    /// calls). Each lowers the work left by at least one, in at most `kr`
    /// steps of its own loops (PW5).
    fn round(&mut self) -> (r: Result<Round, CompileError>)
        requires
            old(self).inv(),
            old(self).frames@.len() > 0,
        ensures
            final(self).st == old(self).st,
            final(self).work == old(self).work,
            old(self).steps@ <= final(self).steps@ <= old(self).steps@ + kr(old(self).st),
            r matches Ok(Round::Next) ==> {
                &&& final(self).inv()
                &&& final(self).frames@.len() > 0
                &&& final(self).pot() < old(self).pot()
            },
    {
        proof {
            lemma_kr(self.st);
        }
        let ghost c0 = self.count;
        let ghost fs0 = self.frames@;
        let st = self.st;
        let frame = self.top()?;
        if frame.branchlength >= MAX_MINLENGTH {
            frame.branchlength = MAX_MINLENGTH;
            frame.ii = usize::MAX;
        }
        let items = st.branch(frame.branches, frame.bi)?;
        if let Some(&id) = items.get(frame.ii) {
            let ghost ii0 = frame.ii;
            let ghost f1 = *frame;
            assert(vstd::slice::spec_slice_len(items) == items@.len());
            assert(st.view_ok(fs0.last()));
            assert(ii0 < f1.bview@[f1.bi as int].len());
            frame.ii = frame.ii.saturating_add(1);
            proof {
                let x = self.frames@.last();
                assert(x.ii == ii0 + 1);
                assert(x.branches == f1.branches && x.bi == f1.bi);
                assert(f1.rem() <= fs0.last().rem());
                assert(x.rem() < fs0.last().rem());
                lemma_rem_nonneg(x);
                lemma_fm_update_le(fs0, x);
                assert(self.frames@ == fs0.update(fs0.len() - 1, x));
            }
            if let Flow::Abort = self.item(id)? {
                return Ok(Round::Done(None));
            }
            return Ok(Round::Next);
        }
        // The end of a branch.
        if frame.length < 0 || (!frame.had_recurse && frame.branchlength < frame.length) {
            frame.length = frame.branchlength;
        }
        if frame.bi.saturating_add(1) < frame.branches.len() && frame.length != 0 {
            frame.bi += 1;
            frame.ii = 0;
            frame.branchlength = 0;
            frame.had_recurse = false;
            proof {
                let x = self.frames@.last();
                assert(x.rem() < fs0.last().rem());
                lemma_rem_nonneg(x);
                lemma_fm_update_le(fs0, x);
                assert(self.frames@ == fs0.update(fs0.len() - 1, x));
                assert(fm(self.frames@) < fm(fs0));
                assert(self.count == c0);
            }
            return Ok(Round::Next);
        }
        let v = frame.length;
        let chained = frame.chained;
        proof {
            let x = self.frames@.last();
            lemma_rem_nonneg(x);
            lemma_fm_update_le(fs0, x);
            lemma_rem_nonneg(fs0.last());
            assert(x.rem() <= fs0.last().rem());
        }
        self.finish(v, chained)
    }

    /// The end of [`MinLength::round`] when the top frame is done: pops
    /// it, and its group off the recursion chain when it was `chained`,
    /// then hands its length `v` to the frame below.
    fn finish(&mut self, v: i32, chained: bool) -> (r: Result<Round, CompileError>)
        requires
            old(self).inv(),
            old(self).frames@.len() > 0,
        ensures
            final(self).st == old(self).st,
            final(self).work == old(self).work,
            old(self).steps@ <= final(self).steps@ <= old(self).steps@ + kr(old(self).st),
            r matches Ok(Round::Next) ==> {
                &&& final(self).inv()
                &&& final(self).frames@.len() > 0
                &&& final(self).pot() < old(self).pot()
            },
    {
        proof {
            lemma_kr(self.st);
            let fs = self.frames@;
            lemma_rem_nonneg(fs.last());
            lemma_fm_push(fs.drop_last(), fs.last());
            assert(fs.drop_last().push(fs.last()) =~= fs);
        }
        self.frames.pop();
        if chained {
            self.unchain();
        }
        if self.frames.is_empty() {
            return Ok(Round::Done(Some(v)));
        }
        if let Flow::Abort = self.resume(v)? {
            return Ok(Round::Done(None));
        }
        Ok(Round::Next)
    }

    /// Takes the innermost group off the recursion chain, keeping it
    /// within the calls charged (PW5).
    fn unchain(&mut self)
        ensures
            final(self).frames == old(self).frames,
            final(self).st == old(self).st,
            final(self).count == old(self).count,
            final(self).work == old(self).work,
            final(self).steps == old(self).steps,
            chain_ok(old(self).chain@, old(self).count) ==> chain_ok(final(self).chain@, final(self).count),
    {
        let ghost ch0 = self.chain@;
        self.chain.pop();
        proof {
            if chain_ok(ch0, self.count) {
                lemma_chain_pop(ch0, self.chain@, self.count);
            }
        }
    }

    fn top(&mut self) -> (r: Result<&mut Frame, CompileError>)
        ensures
            r is Ok ==> {
                &&& old(self).frames@.len() > 0
                &&& *r.unwrap() == old(self).frames@.last()
                &&& final(self).frames@ == old(self).frames@.update(
                    old(self).frames@.len() - 1,
                    *final(r.unwrap()),
                )
            },
            r is Err ==> final(self).frames@ == old(self).frames@,
            final(self).st == old(self).st,
            final(self).count == old(self).count,
            final(self).work == old(self).work,
            final(self).steps == old(self).steps,
            final(self).chain == old(self).chain,
    {
        self.frames.last_mut().ok_or_else(internal)
    }

    /// The top frame's branch length has reached the 16-bit limit:
    /// find_minlength() tests it before each item, so it measures no later
    /// copy of a repeat once a copy has filled the branch (#2126).
    fn full(&self) -> (r: Result<bool, CompileError>)
        ensures
            r is Ok ==> self.frames@.len() > 0 && r->Ok_0 == (self.frames@.last().branchlength
                >= MAX_MINLENGTH),
    {
        Ok(self.branch_length()? >= MAX_MINLENGTH)
    }

    /// The top frame's branch length.
    fn branch_length(&self) -> (r: Result<i32, CompileError>)
        ensures
            r is Ok ==> self.frames@.len() > 0 && r->Ok_0 == self.frames@.last().branchlength,
    {
        let n = self.frames.len();
        if n == 0 {
            return Err(internal());
        }
        Ok(self.frames[n - 1].branchlength)
    }

    /// Adds `times` repeats of `d` to the branch length, saturating at the
    /// 16-bit limit as upstream does.
    fn add(&mut self, d: i32, times: i32) -> (r: Result<(), CompileError>)
        requires
            old(self).inv(),
            d >= 0,
            times >= 0,
        ensures
            final(self).inv(),
            final(self).le(old(self)),
    {
        let ghost fs0 = self.frames@;
        let f = self.top()?;
        let total = if d > 0 && i32::MAX / d < times {
            MAX_MINLENGTH
        } else {
            d.saturating_mul(times)
        };
        f.branchlength = if MAX_MINLENGTH - f.branchlength < total {
            MAX_MINLENGTH
        } else {
            f.branchlength + total
        };
        proof {
            lemma_fm_update(fs0, self.frames@.last());
        }
        Ok(())
    }

    /// Counts one call against the limit; false when it is exceeded.
    fn charge(&mut self) -> (r: bool)
        ensures
            final(self).frames == old(self).frames,
            final(self).st == old(self).st,
            lim(final(self).count) <= lim(old(self).count),
            r ==> lim(final(self).count) < lim(old(self).count),
            final(self).work == old(self).work,
            final(self).steps == old(self).steps,
            final(self).chain == old(self).chain,
            lim(final(self).count) * kf(old(self).st) <= lim(old(self).count) * kf(old(self).st),
            r ==> lim(final(self).count) * kf(old(self).st) + kf(old(self).st) <= lim(old(self).count) * kf(
                old(self).st,
            ),
    {
        let before = self.count;
        self.count = self.count.saturating_add(1);
        proof {
            lemma_kf(self.st);
            super::possess::lemma_kp_mul(lim(self.count), lim(before), kf(self.st));
        }
        before <= CALL_LIMIT
    }

    /// Starts find_minlength() on a bracket. False when the call limit is
    /// exceeded.
    fn enter(&mut self, branches: List, chained: bool, later: Option<NodeId>) -> (r: Result<bool, CompileError>)
        requires
            old(self).inv(),
            branches.spec_len() == bview_of(old(self).st.bodies, branches).len(),
            old(self).st.bodies.list_ok(branches),
        ensures
            final(self).inv(),
            final(self).le(old(self)),
            final(self).chain == old(self).chain,
            r matches Ok(true) ==> final(self).frames@.len() > 0 && lim(final(self).count) < lim(old(self).count),
    {
        let ghost c0 = self.count;
        if !self.charge() {
            proof {
                lemma_chain_count(self.chain@, c0, self.count);
            }
            return Ok(false);
        }
        proof {
            lemma_chain_count(self.chain@, c0, self.count);
        }
        let f = Frame {
            branches,
            bview: Ghost(bview_of(self.st.bodies, branches)),
            bi: 0,
            ii: 0,
            length: -1,
            branchlength: 0,
            had_recurse: false,
            prev_cap: None,
            prev_rec: None,
            chained,
            later,
            wait: Wait::None,
        };
        proof {
            lemma_enter_rem(self.st, f);
            lemma_fm_push(self.frames@, f);
        }
        try_push(&mut self.frames, f)?;
        Ok(true)
    }

    /// Calls find_minlength() on group node `id` for the current frame,
    /// which resumes with `wait`. With `copy`, the call measures a later
    /// copy of `id`, a repeated bracket.
    fn call(&mut self, id: NodeId, chained: bool, copy: bool, wait: Wait) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
            wait_ok(wait),
        ensures
            final(self).inv(),
            final(self).le(old(self)),
    {
        let body = self.st.body(id)?.ok_or_else(internal)?;
        let branches = self.st.branches(body)?;
        let ghost fs0 = self.frames@;
        let f = self.top()?;
        f.wait = wait;
        // A reference's call measures the group's first copy; a bracket's
        // items are in the copy its caller's are in, or a later copy of it.
        let later = if chained {
            None
        } else if f.later.is_some() {
            f.later
        } else if copy {
            Some(id)
        } else {
            None
        };
        proof {
            lemma_fm_update(fs0, self.frames@.last());
        }
        // The group goes on the chain once its call is charged, so the
        // chain holds at most one group per call charged (PW5).
        let ghost c0 = self.count;
        let ghost ch0 = self.chain@;
        if self.enter(branches, chained, later)? {
            if chained {
                try_push(&mut self.chain, id)?;
                proof {
                    lemma_chain_push(ch0, c0, self.count, id);
                }
            }
            Ok(Flow::Called)
        } else {
            Ok(Flow::Abort)
        }
    }

    /// Delivers a call's result to the frame that made it.
    fn resume(&mut self, d: i32) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).le_by(old(self), kr(old(self).st)),
    {
        proof {
            lemma_kr(self.st);
        }
        if d < 0 {
            return Ok(Flow::Abort);
        }
        let ghost fs0 = self.frames@;
        let wait = core::mem::replace(&mut self.top()?.wait, Wait::None);
        proof {
            lemma_fm_update(fs0, self.frames@.last());
            assert(fs0.last().ok());
        }
        match wait {
            Wait::None => Err(internal()),
            Wait::Group { copies, node } => {
                if copies > 1 {
                    // Upstream's bytecode holds each copy, and
                    // find_minlength() (pcre2_study.c) measures each one:
                    // a later copy's references are not inside the first
                    // copy, and it reads the backreference cache the first
                    // filled (#1384). Each later copy reads the cache
                    // the copy before it left, so each is measured too
                    // (#2076), and each is a call. A copy that fills the
                    // branch is the last measured (#2126).
                    self.add(d, 1)?;
                    if self.full()? {
                        return Ok(Flow::Next);
                    }
                    let wait = Wait::Later { node, left: copies - 2, stores: self.stores, count_before: self.count };
                    return self.call(node, false, true, wait);
                }
                self.add(d, copies)?;
                Ok(Flow::Next)
            },
            Wait::Capture { group, copies, node } => {
                // (A let chain.)
                if let Some(node) = node {
                    if copies > 1 {
                        // Under `(?|`, upstream measures each copy, as
                        // above.
                        self.add(d, 1)?;
                        if self.full()? {
                            return Ok(Flow::Next);
                        }
                        let wait = Wait::Later {
                            node,
                            left: copies - 2,
                            stores: self.stores,
                            count_before: self.count,
                        };
                        return self.call(node, false, true, wait);
                    }
                }
                let ghost fs1 = self.frames@;
                self.top()?.prev_cap = Some((group, d));
                proof {
                    lemma_fm_update(fs1, self.frames@.last());
                }
                self.add(d, copies)?;
                Ok(Flow::Next)
            },
            Wait::Later { node, left, stores, count_before } => {
                // (A capture's `prev_cap` is not read under `(?|`.)
                self.add(d, 1)?;
                if left <= 0 || self.full()? {
                    return Ok(Flow::Next);
                }
                if stores != self.stores || stores == u64::MAX {
                    // The copy wrote the cache, so the next one reads it
                    // as upstream's does: it is measured, with its own
                    // calls charged (#2076).
                    let wait = Wait::Later { node, left: left - 1, stores: self.stores, count_before: self.count };
                    return self.call(node, false, true, wait);
                }
                // The copy left the cache as it found it, so each copy
                // after it reads the same cache, and measures and calls
                // as it did; one of them goes over the limit if the total
                // does. Only the copies up to the one that fills the
                // branch are measured, so only their calls are charged
                // (#2126): `(?:a{100}){1100}` is 65535 in 656 calls.
                let per = self.count.saturating_sub(count_before);
                let mut extra = u32::try_from(left).unwrap_or(u32::MAX);
                if d > 0 {
                    let room = MAX_MINLENGTH - self.branch_length()?;
                    let fill = room / d + if room % d == 0 {
                        0
                    } else {
                        1
                    };
                    if let Ok(f) = u32::try_from(fill) {
                        if f < extra {
                            extra = f;
                        }
                    }
                }
                let ghost c1 = self.count;
                self.count = self.count.saturating_add(per.saturating_mul(extra));
                proof {
                    lemma_kf(self.st);
                    super::possess::lemma_kp_mul(lim(self.count), lim(c1), kf(self.st));
                    lemma_chain_count(self.chain@, c1, self.count);
                }
                if self.count > CALL_LIMIT + 1 {
                    return Ok(Flow::Abort);
                }
                self.add(d, left)?;
                Ok(Flow::Next)
            },
            Wait::Recurse { group, copies } => {
                let ghost fs1 = self.frames@;
                self.top()?.prev_rec = Some((group, d));
                proof {
                    lemma_fm_update(fs1, self.frames@.last());
                }
                self.add(d, copies)?;
                Ok(Flow::Next)
            },
            Wait::Once { copies } => {
                self.add(d, copies)?;
                Ok(Flow::Next)
            },
            Wait::Backref { node, k, d: best, min } => {
                let groups = match self.st.kind(node)? {
                    NodeKind::Backref(groups) => groups,
                    _ => return Err(internal()),
                };
                proof {
                    lemma_refs(self.st.ir.nodes@, node.spec_index() as int, self.st.ir.nodes@.len() as int);
                    reveal(kr);
                }
                let ghost s0 = self.steps@;
                if let Some(&recno) = groups.get(k) {
                    self.store_cache(recno, d);
                }
                proof {
                    assert(self.steps@ <= s0 + MAX_CACHE_BACKREF - 1);
                }
                self.backref_from(groups, node, k.saturating_add(1), best.min(d), min)
            },
        }
    }

    /// Records group `recno`'s length in the cache, as upstream does
    /// (including lowering `[0]` to `recno`). Its steps (PW5): one per
    /// entry it clears, fewer than `MAX_CACHE_BACKREF`.
    fn store_cache(&mut self, recno: u32, d: i32)
        ensures
            final(self).frames == old(self).frames,
            final(self).st == old(self).st,
            final(self).count == old(self).count,
            final(self).work == old(self).work,
            final(self).chain == old(self).chain,
            old(self).steps@ <= final(self).steps@ <= old(self).steps@ + MAX_CACHE_BACKREF - 1,
    {
        if recno > MAX_CACHE_BACKREF {
            return;
        }
        self.stores = self.stores.saturating_add(1);
        let r = recno as usize;
        let top = self.cache.first().copied().unwrap_or(0);
        if let Some(slot) = self.cache.get_mut(r) {
            *slot = d;
        }
        let from = usize::try_from(top.max(0)).unwrap_or(0).saturating_add(1);
        // (A `for i in from..r` loop.)
        let mut i = from;
        while i < r
            invariant
                self.frames == old(self).frames,
                self.st == old(self).st,
                self.count == old(self).count,
                self.work == old(self).work,
                self.chain == old(self).chain,
                1 <= from <= i,
                r <= MAX_CACHE_BACKREF,
                i == from || i <= r,
                self.steps@ == old(self).steps@ + (i - from),
            decreases r - i,
        {
            self.steps = Ghost(self.steps@ + 1);
            if let Some(slot) = self.cache.get_mut(i) {
                *slot = -1;
            }
            i += 1;
        }
        if let Some(c) = self.cache.first_mut() {
            *c = i32::try_from(recno).unwrap_or(0);
        }
    }

    /// Whether group node `cs` is on the recursion chain. Its steps
    /// (PW5): the chain's length, the most entries the search reads,
    /// counted exactly so that the charge cannot be dropped.
    fn on_chain(&mut self, cs: NodeId) -> (r: bool)
        ensures
            final(self).frames == old(self).frames,
            final(self).st == old(self).st,
            final(self).count == old(self).count,
            final(self).work == old(self).work,
            final(self).chain == old(self).chain,
            final(self).steps@ == old(self).steps@ + old(self).chain@.len(),
    {
        self.steps = Ghost(self.steps@ + self.chain@.len());
        self.chain.contains(&cs)
    }

    fn cached(&self, recno: u32) -> (r: Option<i32>)
        ensures
            r matches Some(d) ==> d >= 0,
    {
        let top = self.cache.first().copied().unwrap_or(0);
        let r = i32::try_from(recno).ok()?;
        if r <= top {
            self.cache.get(recno as usize).copied().filter(
                |&d: &i32| -> (b: bool)
                    ensures
                        b == (d >= 0),
                    { d >= 0 },
            )
        } else {
            None
        }
    }

    /// Whether `inner`, an item of the current frame, is inside the first
    /// copy of group node `outer` in upstream's bytecode.
    fn inside(&self, inner: NodeId, outer: NodeId) -> Result<bool, CompileError> {
        let i = self.st.ir.get(inner).ok_or_else(internal)?.span;
        let o = self.st.ir.get(outer).ok_or_else(internal)?.span;
        if !(i.start >= o.start && i.end <= o.end) {
            return Ok(false);
        }
        // In a later copy of a repeated bracket, a group inside the bracket
        // is another copy: `(?1)` in the second copy of `((?1)b){2}` under
        // `(?|` calls the first, and is not a recursion (#1384).
        match self.frames.last() {
            Some(Frame { later: Some(r), .. }) => {
                let r = self.st.ir.get(*r).ok_or_else(internal)?.span;
                Ok(!(o.start >= r.start && o.end <= r.end))
            },
            _ => Ok(true),
        }
    }

    /// The first capture node with number `group`, with its `captures`
    /// flags.
    fn capture(&self, group: u32) -> Result<(NodeId, bool, bool), CompileError> {
        self.captures.get(group as usize).copied().flatten().ok_or_else(internal)
    }

    /// One item of find_minlength(). Each kind of bracket and reference is
    /// a helper of its own, on its own prover, for the rlimit share.
    #[verifier::spinoff_prover]
    fn item(&mut self, id: NodeId) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).le_by(old(self), kr(old(self).st)),
    {
        proof {
            lemma_kr(self.st);
        }
        let st = self.st;
        let node = st.ir.get(id).ok_or_else(internal)?;
        let (target, min, max, possessive) = match &node.kind {
            NodeKind::Repeat(r) => (r.child, r.min, r.max, r.greed == Greed::Possessive),
            _ => (id, 1, Some(1), false),
        };
        let repeated = !(min == 1 && max == Some(1));
        let min_i = i32::try_from(min).unwrap_or(MAX_MINLENGTH);
        if let Some(leaf) = st.leaf(target)? {
            if matches!(leaf, Leaf::AnyByte) && !repeated {
                // \C in UTF mode: the length in characters is unknown.
                return Ok(Flow::Abort);
            }
            let n = if max == Some(0) {
                0
            } else {
                min_i
            };
            self.add(1, n)?;
            return Ok(Flow::Next);
        }
        let kind = st.kind(target)?;
        // `(?:(?R))` or `(?:(?n))` (#2434): upstream's find_minlength()
        // measures each copy of the group that ends in `OP_KET` as the
        // recursion itself, at this branch's level (its `once_fudge`), so
        // the recursion can mark this branch. A possessive repeat wraps
        // the copies in `OP_ONCE`, and an unlimited one's last copy ends
        // in `OP_KETRMAX`; that copy is an S bracket (length 0) when the
        // group can match empty, as a lone recursion can.
        let (target, kind, min_i) = match st.lone_recurse(target)? {
            Some(rec) if min > 0 && max != Some(0) && !possessive => {
                if max.is_some() {
                    (rec, st.kind(rec)?, min_i)
                } else if min > 1 && st.group_facts(target)?.ret < 0 {
                    (rec, st.kind(rec)?, min_i.saturating_sub(1))
                } else {
                    (target, kind, min_i)
                }
            },
            _ => (target, kind, min_i),
        };
        match kind {
            NodeKind::Verb(v) if v.kind == VerbKind::Accept => Ok(Flow::Abort),
            NodeKind::Group(_)
            | NodeKind::Atomic(_)
            | NodeKind::ScriptRun { .. }
            | NodeKind::Alternation(_)
            | NodeKind::Concat(_)
            | NodeKind::Conditional(_) => self.group_item(target, kind, min, max, possessive, repeated, min_i),
            NodeKind::Capture { group, .. } => self.capture_item(target, *group, min, max, repeated, min_i),
            NodeKind::Backref(groups) => {
                // `\1{0}` is omitted; `\1*` is measured, then counts 0.
                if max == Some(0) || self.unset_backref || (groups.len() > 1 && self.dupcap) {
                    return Ok(Flow::Next);
                }
                proof {
                    lemma_refs(st.ir.nodes@, target.spec_index() as int, st.ir.nodes@.len() as int);
                    reveal(kr);
                }
                self.backref_from(groups, target, 0, i32::MAX, min_i)
            },
            NodeKind::Recurse(r) => self.recurse_item(target, r.group, min, max, possessive, repeated, min_i),
            _ => Ok(Flow::Next),
        }
    }

    /// [`MinLength::item`] on a bracket (a group, an atomic group, a script
    /// run, an alternation, a concatenation or a conditional) `target`,
    /// repeated `min` to `max` times; split out of it for its rlimit share.
    #[verifier::spinoff_prover]
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn group_item(
        &mut self,
        target: NodeId,
        kind: &NodeKind,
        min: u32,
        max: Option<u32>,
        possessive: bool,
        repeated: bool,
        min_i: i32,
    ) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
            min_i >= 0,
        ensures
            final(self).inv(),
            final(self).le(old(self)),
    {
        let st = self.st;
        if min == 0 || max == Some(0) {
            // OP_BRAZERO or OP_SKIPZERO: skipped.
            return Ok(Flow::Next);
        }
        // (A let chain.)
        if let NodeKind::Conditional(c) = kind {
            if c.no.is_none() {
                // One branch: the implied empty branch has length 0.
                return Ok(Flow::Next);
            }
        }
        // An unlimited repeat's last copy is an S bracket (length
        // 0) when the group can match empty. compile_branch()
        // (pcre2_compile.c) first turns a possessively repeated
        // OP_ONCE into OP_BRA ("Convert possessive ONCE brackets to
        // non-capturing"), so `(?>X)++` can be one too (#1384).
        let s_kind = match kind {
            NodeKind::Atomic(_) => possessive,
            NodeKind::ScriptRun { .. } => false,
            _ => true,
        };
        let s_last = max.is_none() && s_kind && st.group_facts(target)?.ret < 0;
        let copies = if repeated {
            min_i
        } else {
            1
        } - i32::from(s_last);
        let ghost c0 = self.count;
        if possessive && min > 1 && !self.charge() {
            // The copies are wrapped in OP_ONCE: one more call.
            proof {
                lemma_chain_count(self.chain@, c0, self.count);
            }
            return Ok(Flow::Abort);
        }
        proof {
            lemma_chain_count(self.chain@, c0, self.count);
        }
        if copies <= 0 {
            return Ok(Flow::Next);
        }
        self.call(target, false, false, Wait::Group { copies, node: target })
    }

    /// [`MinLength::item`] on capture `target` of group number `group`,
    /// repeated `min` to `max` times; split out of it for its rlimit share.
    #[verifier::spinoff_prover]
    #[inline(always)]
    fn capture_item(
        &mut self,
        target: NodeId,
        group: u32,
        min: u32,
        max: Option<u32>,
        repeated: bool,
        min_i: i32,
    ) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
            min_i >= 0,
            min > 0 ==> min_i > 0,
        ensures
            final(self).inv(),
            final(self).le(old(self)),
    {
        let st = self.st;
        if min == 0 || max == Some(0) {
            return Ok(Flow::Next);
        }
        let s_last = max.is_none() && st.group_facts(target)?.ret < 0;
        let copies = if repeated {
            min_i
        } else {
            1
        };
        let dupcap = self.dupcap;
        let ghost fs0 = self.frames@;
        let f = self.top()?;
        let fresh = dupcap || f.prev_cap.is_none_or(|p: (u32, i32)| p.0 != group);
        if copies == 1 && s_last {
            // OP_SCBRA: zero, without a call.
            if fresh {
                f.prev_cap = Some((group, 0));
            }
            let d = f.prev_cap.map_or(
                0,
                |p: (u32, i32)| -> (x: i32)
                    ensures
                        x == p.1,
                    { p.1 },
            );
            proof {
                lemma_fm_update(fs0, self.frames@.last());
            }
            self.add(d, 1)?;
            return Ok(Flow::Next);
        }
        if !fresh {
            let d = f.prev_cap.map_or(
                0,
                |p: (u32, i32)| -> (x: i32)
                    ensures
                        x == p.1,
                    { p.1 },
            );
            proof {
                lemma_fm_update(fs0, self.frames@.last());
            }
            self.add(d, copies)?;
            return Ok(Flow::Next);
        }
        proof {
            lemma_fm_update(fs0, self.frames@.last());
        }
        let (copies, node) = if dupcap {
            (copies - i32::from(s_last), Some(target))
        } else {
            (copies, None)
        };
        self.call(target, false, false, Wait::Capture { group, copies, node })
    }

    /// [`MinLength::item`] on recursion `target` into group number `group`,
    /// repeated `min` to `max` times; split out of it for its rlimit share.
    /// Its steps (PW5): at most one search of the recursion chain.
    #[verifier::spinoff_prover]
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn recurse_item(
        &mut self,
        target: NodeId,
        group: u32,
        min: u32,
        max: Option<u32>,
        possessive: bool,
        repeated: bool,
        min_i: i32,
    ) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
            min_i >= 0,
        ensures
            final(self).inv(),
            final(self).le_by(old(self), CALL_LIMIT + 2),
    {
        // `(?1)*` is skipped, `(?1)+` is an S bracket: 0.
        if min == 0 || max == Some(0) || (max.is_none() && min == 1 && repeated) {
            return Ok(Flow::Next);
        }
        if possessive && max.is_some() {
            return self.recurse_once(target, group, min_i);
        }
        let ghost fs0 = self.frames@;
        // (A let chain.)
        if let Some((g, d)) = self.top()?.prev_rec {
            proof {
                lemma_fm_update(fs0, self.frames@.last());
            }
            if g == group {
                self.add(d, min_i)?;
                return Ok(Flow::Next);
            }
        } else {
            proof {
                lemma_fm_update(fs0, self.frames@.last());
            }
        }
        if group == 0 {
            // (?R) is always inside the whole pattern.
            let ghost fs1 = self.frames@;
            self.top()?.had_recurse = true;
            proof {
                lemma_fm_update(fs1, self.frames@.last());
            }
            return Ok(Flow::Next);
        }
        let (cs, _, s) = self.capture(group)?;
        proof {
            lemma_chain_len(self.chain@, self.count);
        }
        let inner = self.inside(target, cs)?;
        let ghost s0 = self.steps@;
        let recursive = inner || self.on_chain(cs);
        proof {
            // The chain's search is counted (PW5).
            assert(inner || self.steps@ == s0 + self.chain@.len());
        }
        if recursive {
            let ghost fs1 = self.frames@;
            self.top()?.had_recurse = true;
            proof {
                lemma_fm_update(fs1, self.frames@.last());
            }
            return Ok(Flow::Next);
        }
        if s {
            // find_minlength() on an OP_SCBRA returns 0 at once,
            // without counting a call (pcre2_study.c), so upstream
            // measures a call of the first copy of `(b|\1)*` as 0.
            let ghost fs1 = self.frames@;
            self.top()?.prev_rec = Some((group, 0));
            proof {
                lemma_fm_update(fs1, self.frames@.last());
            }
            return Ok(Flow::Next);
        }
        self.call(cs, true, false, Wait::Recurse { group, copies: min_i })
    }

    /// [`MinLength::recurse_item`] on a bounded possessive repeat of
    /// recursion `target` into group number `group`. Its steps (PW5): at
    /// most one search of the recursion chain.
    #[verifier::spinoff_prover]
    #[inline(always)]
    fn recurse_once(&mut self, target: NodeId, group: u32, min_i: i32) -> (r: Result<Flow, CompileError>)
        requires
            old(self).inv(),
            min_i >= 0,
        ensures
            final(self).inv(),
            final(self).le_by(old(self), CALL_LIMIT + 2),
    {
        // `(?R){2}+`, `(?1){1,3}+` (#2441): compile_branch()
        // wraps a recursion in brackets to repeat it, and a
        // bounded possessive repeat wraps the copies in
        // `OP_ONCE`, which find_minlength() measures in a call
        // of its own. There the recursion marks only that
        // call's one branch, so a simple or mutual recursion
        // adds 0 and leaves this branch unmarked; and the call
        // remembers its recursion for itself, not this frame.
        let ghost c0 = self.count;
        if !self.charge() {
            proof {
                lemma_chain_count(self.chain@, c0, self.count);
            }
            return Ok(Flow::Abort);
        }
        proof {
            lemma_chain_count(self.chain@, c0, self.count);
        }
        if group == 0 {
            return Ok(Flow::Next);
        }
        let (cs, _, s) = self.capture(group)?;
        proof {
            lemma_chain_len(self.chain@, self.count);
        }
        let inner = self.inside(target, cs)?;
        let ghost s0 = self.steps@;
        let recursive = inner || self.on_chain(cs);
        proof {
            // The chain's search is counted (PW5).
            assert(inner || self.steps@ == s0 + self.chain@.len());
        }
        if recursive || s {
            return Ok(Flow::Next);
        }
        self.call(cs, true, false, Wait::Once { copies: min_i })
    }

    /// The backreference loop of find_minlength() from `groups[k]`: each
    /// group's length from the cache or a call; the shortest, repeated
    /// `min` times, is added. `groups` are back reference `node`'s. Its
    /// steps (PW5): one per group it reads, each with at most one search
    /// of the recursion chain (at most `CALL_LIMIT + 2` entries) and one
    /// `store_cache`, so at most `MAX_CACHE_BACKREF + CALL_LIMIT + 2`
    /// (1130) per group.
    fn backref_from(&mut self, groups: &[u32], node: NodeId, k: usize, d: i32, min: i32) -> (r: Result<
        Flow,
        CompileError,
    >)
        requires
            old(self).inv(),
            d >= 0,
            min >= 0,
        ensures
            final(self).inv(),
            final(self).le_by(old(self), 1130 * groups@.len() as int),
    {
        let ghost k0 = k;
        let mut k = k;
        let mut d = d;
        let reference = self.current_item()?;
        // (A `while d > 0 && let Some(..)` loop.)
        while d > 0
            invariant
                self.inv(),
                self.le_by(old(self), 1130 * (k - k0)),
                old(self).steps@ + (k - k0) <= self.steps@,
                k0 <= k,
                k > k0 ==> k <= groups@.len(),
                d >= 0,
                groups@.len() == groups.len(),
            decreases groups@.len() - k,
        {
            let Some(&recno) = groups.get(k) else {
                break;
            };
            self.steps = Ghost(self.steps@ + 1);
            let dd = match self.cached(recno) {
                Some(dd) => dd,
                None => {
                    // Under `(?|`, a group that find_bracket() finds again
                    // after its first copy (another group with its number,
                    // or a copy of a repeat: `(ab){2}\1`) is counted 0.
                    let (cs, later, s) = self.capture(recno)?;
                    let measured = !self.dupcap || !later;
                    let inner = self.inside(reference, cs)?;
                    proof {
                        lemma_chain_len(self.chain@, self.count);
                    }
                    let ghost s1 = self.steps@;
                    let recursive = inner || self.on_chain(cs);
                    proof {
                        // The chain's search is counted (PW5).
                        assert(inner || self.steps@ == s1 + self.chain@.len());
                    }
                    if measured && !recursive && !s {
                        let wait = Wait::Backref { node, k, d, min };
                        return self.call(cs, true, false, wait);
                    }
                    // With `s`, the group is an S bracket, which
                    // find_minlength() measures as 0 without a call:
                    // `(b|\1)*e\1` is 1, as upstream.
                    if measured && recursive && min > 0 {
                        // Simple or mutual recursion. Upstream marks the
                        // branch for an optional reference (`\1?`) too, and
                        // then a branch that matches without it does not
                        // lower the length (ABI-043, #560). The mark for
                        // a required reference is upstream's on purpose,
                        // although in copies of a repeat it can give a bound
                        // above a match: `sysysys` against
                        // `(?J)()(?<n>s)(?<n>(?:xxxx|y\k<n>\1){3})`, bound
                        // 10 in both libraries. TODO(#2125): keep it, or
                        // widen ABI-043 to it.
                        let ghost fs1 = self.frames@;
                        self.top()?.had_recurse = true;
                        proof {
                            lemma_fm_update(fs1, self.frames@.last());
                        }
                    }
                    self.store_cache(recno, 0);
                    0
                },
            };
            d = d.min(dd);
            k += 1;
        }
        let d = if d == i32::MAX {
            0
        } else {
            d
        };
        self.add(d, min)?;
        Ok(Flow::Next)
    }

    /// The item the current frame is processing, unquantified.
    fn current_item(&mut self) -> (r: Result<NodeId, CompileError>)
        requires
            old(self).inv(),
        ensures
            final(self).frames@ == old(self).frames@,
            final(self).st == old(self).st,
            final(self).count == old(self).count,
            final(self).work == old(self).work,
            final(self).steps == old(self).steps,
            final(self).chain == old(self).chain,
    {
        let ghost fs0 = self.frames@;
        let f = self.top()?;
        let (list, bi, ii) = (f.branches, f.bi, f.ii);
        let items = self.st.branch(list, bi)?;
        let id = *items.get(ii.wrapping_sub(1)).ok_or_else(internal)?;
        proof {
            assert(self.frames@ =~= fs0);
        }
        Ok(
            match self.st.kind(id)? {
                NodeKind::Repeat(r) => r.child,
                _ => id,
            },
        )
    }
}

} // verus!
