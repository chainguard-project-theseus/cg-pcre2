//! The DFA program: the IR laid out as upstream's bracket code (design 4.5).
//!
//! `pcre2_dfa_match` walks upstream's compiled code, and its results (which
//! matches it finds, in which order its callouts run, when its workspace
//! runs out) follow that code's shape. So the IR is compiled here into the
//! same shape, one [`Op`] per upstream opcode that matters to the DFA:
//!
//! - A group is `Bra`, its alternatives separated by `Alt`, then `Ket`.
//!   The whole pattern is one such group, starting at index 0. `Bra`
//!   records where each alternative starts and where its `Ket` is; `Alt`
//!   and `Ket` record where to go next.
//! - A repeated group is copied, as upstream copies it: `x{2,3}` is
//!   `x x BraZero x`, `x{2,}` is `x x'` with a repeating `Ket` on the last
//!   copy, `x{0}` is `SkipZero x` (still compiled, for subroutine calls).
//!   A repeated call is `min` bare calls and the rest as a group, as
//!   upstream replicates `OP_RECURSE` (#2466).
//!   Possessive repeats are `Pos` brackets or `x{n,m}` inside a `Once`
//!   bracket, as upstream compiles them. The copies are bounded by
//!   [`MAX_OPS`].
//! - One character (a literal, class, type, property, `.`, `\R`, `\X`),
//!   repeated or not, is one `Item` with its counts, which the state's
//!   count field tracks.
//! - `(?!)` not repeated is `Fail`, as upstream compiles it to `OP_FAIL`.
//! - Atomic groups, assertions and possessive group repeats are brackets
//!   that the matcher runs as a nested match (upstream's recursive call of
//!   `internal_dfa_match`, an explicit frame here).
//! - What upstream's DFA cannot do (backreferences, `\K`, verbs other than
//!   `(*FAIL)`, script runs, scan substrings, non-atomic assertions,
//!   a variable-length lookbehind's branches that upstream starts with
//!   `OP_VREVERSE`, `\C` in UTF mode, group conditions)
//!   compiles to an op that fails the match with upstream's
//!   `PCRE2_ERROR_DFA_U*` code when a state reaches it, as upstream fails
//!   when it reaches such an opcode. A bracket keeps its body, so a
//!   subroutine call can still enter the groups inside it.
//!
//! The compiler is one pass with an explicit task stack; nothing recurses
//! on the pattern's nesting (design 6).

#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
// Verus takes neither `vec!`, let chains nor `while let`.
#![allow(
    clippy::vec_init_then_push,
    clippy::collapsible_if,
    clippy::while_let_loop
)]

use cg_pcre2_syntax::ir::{
    self, Anchor, CalloutKind, Condition, Ir, LookDirection, NodeId, NodeKind, PropItem, VerbKind,
};

#[cfg(verus_keep_ghost)]
use super::work::*;
#[cfg(verus_keep_ghost)]
use crate::analysis::measure::*;
use crate::codes;
use crate::compile::work::Meter;
use crate::options::{DOLLAR_ENDONLY, EXTRA_ASCII_BSW, UCP, UTF};
use crate::vm::CodeUnit;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::children_below;
use vstd::prelude::*;

verus! {

/// The most ops a program may have. Upstream refuses to compile a pattern
/// whose code passes 64 KiB (`LINK_SIZE` 2), and every op here stands for
/// at least one unit of upstream code, so a pattern upstream compiles stays
/// far below this. Above it the match fails with `PCRE2_ERROR_NOMEMORY`
/// (ABI-011).
pub(crate) const MAX_OPS: usize = 1 << 20;

/// An unbounded repeat count.
pub(crate) const UNBOUNDED: u32 = u32::MAX;

/// The step back of a lookbehind branch that upstream starts with
/// `OP_VREVERSE` (in a variable-length lookbehind, a branch whose length
/// is not the body's shortest). Upstream's DFA starts such a branch where
/// the lookbehind is, without stepping back, and fails with
/// `PCRE2_ERROR_DFA_UITEM` when its state is reached: the branch starts
/// with an `Unsupported` op, and the matcher schedules it with no step
/// back (#2452).
pub(crate) const VARIABLE_BACK: u32 = u32::MAX;

/// What one character must be to match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Item {
    /// This character.
    Char(u32),
    /// The character or one of its other cases: a `CaselessLiteral` node.
    Caseless(NodeId),
    /// A character in a set: a `Class` node.
    Class(NodeId),
    /// `\p{..}`, `\P{..}`.
    Prop(PropItem),
    /// `.` without DOTALL: any character that does not start a newline.
    Any,
    /// `.` with DOTALL, or `\C` outside UTF mode.
    AllAny,
    /// `\R`.
    AnyNewline,
    /// `\X`.
    ExtUni,
}

/// The zero-width assertions that look at the subject directly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Assert {
    /// `^` (`OP_CIRC`).
    Circ,
    /// `^` in multiline mode (`OP_CIRCM`).
    CircM { alt_circumflex: bool },
    /// `\A` (`OP_SOD`).
    Sod,
    /// `\G` (`OP_SOM`).
    Som,
    /// `\z` (`OP_EOD`).
    Eod,
    /// `\Z` (`OP_EODN`).
    Eodn,
    /// `$` (`OP_DOLL`).
    Doll,
    /// `$` in multiline mode (`OP_DOLLM`).
    DollM,
    /// `\b`, `\B`, and their UCP forms.
    WordBoundary { negated: bool, ucp: bool },
}

/// What kind of group a [`Op::Bra`] opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BraKind {
    /// A plain or capturing group: its alternatives run in this match.
    Plain,
    /// An atomic group (`OP_ONCE`), run as a nested match.
    Once,
    /// A lookaround assertion, run as a nested match. A lookbehind's
    /// alternatives carry the characters to step back.
    Assert { behind: bool, negated: bool },
    /// A possessively repeated group (`OP_BRAPOS`); `zero` allows no
    /// iteration (`OP_BRAPOSZERO`).
    Pos { zero: bool },
    /// A construct the DFA cannot run: reaching it fails the match with
    /// this code.
    Unsupported(i32),
}

/// The condition of a [`Op::Cond`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CondKind {
    /// Always true (`OP_TRUE`, a version test that holds).
    True,
    /// Always false (`OP_FALSE`: `DEFINE`, a version test that fails).
    False,
    /// `(?(R)`: inside any recursion.
    RecursionAny,
    /// An assertion: the [`BraKind::Assert`] bracket right after the
    /// `Cond`. The condition holds when the nested match's success equals
    /// `success`.
    Assert { success: bool },
    /// Fails the match with this code (`PCRE2_ERROR_DFA_UCOND`, ...).
    Unsupported(i32),
}

/// One op. Indices are positions in [`Prog::ops`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    /// A group. Its alternatives start at `alts[first..first + count]` of
    /// [`Prog::alts`]; `ket` is its `Ket`.
    Bra {
        kind: BraKind,
        first: u32,
        count: u32,
        ket: u32,
    },
    /// The end of an alternative: go to the group's `Ket`.
    Alt { ket: u32 },
    /// The end of a group. `repeat`: go back to `bra` as well (upstream's
    /// `OP_KETRMAX`/`OP_KETRMIN`).
    Ket { repeat: bool, bra: u32 },
    /// Run the group that follows, or skip to `skip` (`OP_BRAZERO`).
    BraZero { skip: u32 },
    /// Skip to `skip` (`OP_SKIPZERO`, a group repeated `{0}`).
    SkipZero { skip: u32 },
    /// One character, `min` to `max` times ([`UNBOUNDED`]).
    Item {
        item: Item,
        min: u32,
        max: u32,
        possessive: bool,
    },
    /// A zero-width assertion.
    Assert(Assert),
    /// A conditional group: `yes` or `no` (the start of the "no" branch,
    /// or after the `Ket` without one). `callout` runs first
    /// ([`Prog::callouts`] index).
    Cond {
        cond: CondKind,
        callout: Option<u32>,
        yes: u32,
        no: u32,
    },
    /// A subroutine call or recursion into group `group` (0: the whole
    /// pattern).
    Recurse { group: u32 },
    /// A callout ([`Prog::callouts`] index).
    Callout(u32),
    /// `(*FAIL)`.
    Fail,
    /// Reaching this op fails the match with this code.
    Unsupported(i32),
}

/// One alternative of a group: where it starts, and for a lookbehind how
/// many characters to step back before it ([`VARIABLE_BACK`]: none, and
/// the alternative starts with an `Unsupported` op).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AltStart {
    pub(crate) pc: u32,
    pub(crate) back: u32,
}

/// A callout point, as the callout block reports it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct CalloutPoint<U> {
    /// The callout number (0 for a string callout, 255 for an automatic
    /// one).
    pub(crate) number: u32,
    /// The string argument, if any, in the pattern's code units.
    pub(crate) string: Option<Box<[U]>>,
    /// The offset of the string's first character in the pattern.
    pub(crate) string_offset: usize,
    /// The offset just after the callout item.
    pub(crate) pattern_position: usize,
    /// The length of the next pattern item.
    pub(crate) next_item_length: usize,
}

/// A compiled DFA program.
#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct Prog<U> {
    pub(crate) ops: Vec<Op>,
    pub(crate) alts: Vec<AltStart>,
    pub(crate) callouts: Vec<CalloutPoint<U>>,
    /// `groups[n]`: the first `Bra` of capture group `n` (index 0 is the
    /// whole pattern, at 0).
    pub(crate) groups: Vec<u32>,
    /// The `Ket` of the whole pattern.
    pub(crate) end: u32,
}

impl<U> Default for Prog<U> {
    fn default() -> Prog<U> {
        Prog {
            ops: Vec::new(),
            alts: Vec::new(),
            callouts: Vec::new(),
            groups: Vec::new(),
            end: 0,
        }
    }
}

impl<U> Prog<U> {
    /// The op at `pc`.
    pub(crate) fn op(&self, pc: u32) -> (r: Result<Op, i32>)
        ensures
            r is Ok <==> pc < self.ops@.len(),
            r matches Ok(op) ==> op == self.ops@[pc as int],
            r matches Err(e) ==> e == codes::ERROR_INTERNAL,
    {
        usize::try_from(pc)
            .ok()
            .and_then(
                |i: usize| -> (r: Option<&Op>)
                    ensures
                        r is Some <==> i < self.ops@.len(),
                        r matches Some(o) ==> *o == self.ops@[i as int],
                    { self.ops.get(i) },
            )
            .copied()
            .ok_or(codes::ERROR_INTERNAL)
    }

    /// The alternatives of the `Bra` at `pc`, and its `Ket`.
    // The `verus!` macro spells the `let-else` pattern's fields out in full.
    #[allow(non_shorthand_field_patterns)]
    pub(crate) fn bra(&self, pc: u32) -> (r: Result<(BraKind, &[AltStart], u32), i32>)
        ensures
            r matches Ok((kind, alts, ket)) ==> pc < self.ops@.len() && (self.ops@[pc as int] matches Op::Bra { kind: k, first, count, ket: t } && k == kind && t == ket && first + count <= self.alts@.len() && alts@ == self.alts@.subrange(first as int, first + count)),
            r matches Err(e) ==> e == codes::ERROR_INTERNAL,
    {
        let Op::Bra {
            kind,
            first,
            count,
            ket,
        } = self.op(pc)?
        else {
            return Err(codes::ERROR_INTERNAL);
        };
        let first = usize::try_from(first).map_err(|_| codes::ERROR_INTERNAL)?;
        let count = usize::try_from(count).map_err(|_| codes::ERROR_INTERNAL)?;
        let end = first.checked_add(count).ok_or(codes::ERROR_INTERNAL)?;
        let alts = self.alts.get(first..end).ok_or(codes::ERROR_INTERNAL)?;
        Ok((kind, alts, ket))
    }
}

/// Pattern-level facts the matcher needs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Facts {
    /// `PCRE2_INFO_MAXLOOKBEHIND` as upstream computes it.
    pub(crate) max_lookbehind: u32,
    /// The pattern can match the empty string (upstream's
    /// `PCRE2_MATCH_EMPTY`, from the study).
    pub(crate) match_empty: bool,
    /// Every match must start at the start offset (upstream's
    /// `is_anchored`, from the study).
    pub(crate) anchored: bool,
}

/// Why compiling failed: allocation failure or too many ops
/// (`PCRE2_ERROR_NOMEMORY`), or an IR that breaks its invariants
/// (`PCRE2_ERROR_INTERNAL`).
pub(crate) type BuildError = i32;

} // verus!

verus! {

fn internal() -> (r: BuildError)
    ensures
        r == codes::ERROR_INTERNAL,
{
    codes::ERROR_INTERNAL
}

fn push<T>(v: &mut Vec<T>, value: T) -> (r: Result<(), BuildError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(value),
        r is Err ==> final(v)@ == old(v)@,
{
    // Into room `reserve_one` made, so the push cannot abort on an
    // allocation failure (verus/theorems/HL5.md).
    crate::budget::reserve_one(v)?;
    crate::budget::push_within(v, value);
    Ok(())
}

/// `len` copies of `value`, or `PCRE2_ERROR_NOMEMORY`.
fn filled(len: usize, value: u32) -> Result<Vec<u32>, BuildError> {
    let mut v = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut v, len).map_err(|_| codes::ERROR_NOMEMORY)?;
    crate::budget::resize_within(&mut v, len, value);
    Ok(v)
}

/// How a group's body is repeated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KetKind {
    Plain,
    Repeat,
}

/// What a group's alternatives are: the children of an alternation, or
/// one node.
#[derive(Clone, Copy, Debug)]
enum Body {
    Node(NodeId),
    /// No body: an empty group.
    Empty,
}

/// One unit of compile work, run last in, first out.
#[derive(Clone, Copy, Debug)]
enum Task {
    /// Compile a node.
    Node(NodeId),
    /// Compile a node as one copy of a group: a bracket of `kind` whose
    /// alternatives come from `body`, recording capture `group`'s start.
    Group {
        kind: BraKind,
        body: Body,
        group: Option<u32>,
        ket: KetKind,
        /// For a lookbehind: the `Lookaround` node, whose branch lengths
        /// give each alternative's step back.
        look: Option<NodeId>,
        /// For a copy of a repeat upstream copies, the repeat's height
        /// ([`Copies::height`]; 0 otherwise), and whether it is a copy
        /// other than the last (#2469).
        height: u32,
        nonlast: bool,
    },
    /// Start alternative `index` of the innermost open bracket.
    AltStart { index: usize },
    /// End an alternative that is not the last: emit `Alt`.
    AltEnd,
    /// Close the innermost open bracket.
    Close,
    /// Emit `BraZero`/`SkipZero` before the group that follows; it is
    /// patched to skip past that group once it is closed.
    Zero { skip_zero: bool },
    /// The start of a conditional's "yes" branch.
    CondYes,
    /// The start of a conditional's "no" branch (after its `Alt`).
    CondNo,
    /// Compile a conditional group whose `Ket` is `ket`.
    Cond { id: NodeId, ket: KetKind },
    /// Open a plain group with one alternative made of what follows until
    /// its `Close` (the nesting of upstream's optional copies).
    OpenWrap,
}

/// An open bracket.
#[derive(Debug)]
struct Open {
    /// Its `Bra` or `Cond`.
    at: u32,
    /// The `BraZero`/`SkipZero` before it, patched at its close.
    zero: Option<u32>,
    ket: KetKind,
    alts: Vec<AltStart>,
    /// The `Alt` ops, patched at the close.
    alt_ops: Vec<u32>,
    /// The step back of each alternative, for a lookbehind.
    backs: Vec<u32>,
    /// For a conditional: the start of the "no" branch.
    no: Option<u32>,
    /// For a conditional: the start of the "yes" branch.
    yes: Option<u32>,
    /// How far up the cut groups go for an item in this bracket (#2469):
    /// from the innermost copy open here (of a repeat with a height,
    /// [`Task::Group`]) out to the first that is not its repeat's last,
    /// the height of the outermost of those last copies; 0 for none
    /// ([`Compiler::upto_in`]).
    upto: u32,
}

struct Compiler<'a, U> {
    ir: &'a Ir,
    prog: Prog<U>,
    tasks: Vec<Task>,
    open: Vec<Open>,
    /// A `BraZero`/`SkipZero` waiting for the next bracket.
    zero: Option<u32>,
    utf: bool,
    /// The groups called, checked at the end.
    calls: Vec<u32>,
    /// The sequences' items that compile to something, and whether a
    /// class or property node is `.`.
    tab: Tables,
    /// The last copies' auto-possessification ([`Copies`], #2469).
    copies: &'a Copies,
}

/// The last copies' auto-possessification (`dfa::copy_levels`, #2469),
/// by node; none past a vector's length.
#[derive(Debug, Default)]
pub(crate) struct Copies {
    /// For a repeat: the least height of the cut groups at which it is
    /// possessive (0 for none).
    pub(crate) level: Vec<u32>,
    /// For the child of a repeat upstream copies: the repeat's height (0
    /// for another node).
    pub(crate) height: Vec<u32>,
}

/// What the build reads of each node, made once before it (#1419), so
/// that a copy of a repeated group does not walk what compiles to
/// nothing, or a class's ranges, again. [`tables_ok`] gives its shape.
struct Tables {
    /// `live[seg[k].0..seg[k].1]`: the positions, rising, of the items of
    /// sequence `k` that compile to something (every item when the
    /// tables are made for [`build_all`]); none for another node.
    seg: Vec<(usize, usize)>,
    live: Vec<usize>,
    /// Whether node `k` is a class or property that upstream compiles to
    /// `OP_ALLANY` in UTF mode (#375): `compile::utf_allany`, asked once.
    allany: Vec<bool>,
}

/// Node `k`'s segment `live[s..e]`: within `live`, below the sequence's
/// items ([`cat_len`], none for another node), and rising. Opaque, so
/// that the tables' loop carries one atom per node.
#[verifier::opaque]
spec fn seg_ok(nodes: Seq<ir::Node>, s: usize, e: usize, live: Seq<usize>, k: int) -> bool {
    &&& s <= e <= live.len()
    &&& forall|j: int| s <= j < e ==> (#[trigger] live[j]) < cat_len(nodes, k)
    &&& forall|j: int| s <= j && j + 1 < e ==> #[trigger] live[j] < live[j + 1]
}

/// The tables' shape: one segment and one answer per node, each segment
/// [`seg_ok`]. Opaque: read where a table is (`concat`, `allany_of`).
#[verifier::opaque]
spec fn tables_ok(nodes: Seq<ir::Node>, t: Tables) -> bool {
    &&& t.seg@.len() == nodes.len()
    &&& t.allany@.len() == nodes.len()
    &&& forall|k: int| 0 <= k < nodes.len() ==> seg_ok(nodes, (#[trigger] t.seg@[k]).0, t.seg@[k].1, t.live@, k)
}

/// Growing `live` keeps the segments made before it.
proof fn lemma_segs_extend(nodes: Seq<ir::Node>, seg: Seq<(usize, usize)>, a: Seq<usize>, b: Seq<usize>)
    requires
        a.len() <= b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j],
        forall|k: int| 0 <= k < seg.len() ==> seg_ok(nodes, (#[trigger] seg[k]).0, seg[k].1, a, k),
    ensures
        forall|k: int| 0 <= k < seg.len() ==> seg_ok(nodes, (#[trigger] seg[k]).0, seg[k].1, b, k),
{
    assert forall|k: int| 0 <= k < seg.len() implies seg_ok(nodes, (#[trigger] seg[k]).0, seg[k].1, b, k) by {
        reveal(seg_ok);
        assert(seg_ok(nodes, seg[k].0, seg[k].1, a, k));
    }
}

/// Pushes onto `live` the positions, rising, of the items of a sequence
/// that are not quiet (every item unless `skip`); whether every item is
/// quiet. An item not below the sequence, which a well-formed arena has
/// none of, is not quiet.
fn live_items(quiet: &[bool], items: &[NodeId], skip: bool, live: &mut Vec<usize>, Tracked(m): Tracked<
    &mut Meter,
>) -> (r: Result<bool, BuildError>)
    ensures
        final(live)@.len() >= old(live)@.len(),
        forall|j: int| 0 <= j < old(live)@.len() ==> #[trigger] final(live)@[j] == old(live)@[j],
        forall|j: int| old(live)@.len() <= j < final(live)@.len() ==> (#[trigger] final(live)@[j]) < items@.len(),
        forall|j: int|
            old(live)@.len() <= j && j + 1 < final(live)@.len() ==> #[trigger] final(live)@[j] < final(live)@[j + 1],
        // PW9: one step per item.
        final(m).n <= old(m).n + items@.len(),
{
    let ghost n0 = m.n;
    let ghost start = live@.len();
    let mut all = true;
    let mut k: usize = 0;
    while k < items.len()
        invariant
            k <= items@.len(),
            m.n == n0 + k,
            start == old(live)@.len(),
            start <= live@.len(),
            forall|j: int| 0 <= j < start ==> #[trigger] live@[j] == old(live)@[j],
            forall|j: int| start <= j < live@.len() ==> (#[trigger] live@[j]) < k,
            forall|j: int| start <= j && j + 1 < live@.len() ==> #[trigger] live@[j] < live@[j + 1],
        decreases items.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let item = match quiet.get(items[k].index()) {
            Some(&q) => q,
            None => false,
        };
        if !item {
            all = false;
        }
        if !skip || !item {
            let ghost l0 = live@;
            push(live, k)?;
            assert forall|j: int| 0 <= j < l0.len() implies live@[j] == l0[j] by {}
        }
        k += 1;
    }
    Ok(all)
}

/// Whether a repeat compiles to nothing: an item repeated `{0}`, which
/// `Compiler::repeat` drops (a backreference, `\C`, or an item
/// `simple_peek` makes one op of).
fn quiet_repeat(ir: &Ir, r: &ir::Repeat) -> bool {
    r.max == Some(0) && match ir.get(r.child) {
        Some(c) => matches!(
            c.kind,
            NodeKind::Backref(_)
                | NodeKind::AnyCodeUnit
                | NodeKind::Literal(_)
                | NodeKind::CaselessLiteral(_)
                | NodeKind::Class(_)
                | NodeKind::Property(_)
                | NodeKind::AnyChar
                | NodeKind::AnyNotNewline
                | NodeKind::AnyNewline
                | NodeKind::ExtendedGrapheme
        ),
        None => false,
    }
}

/// Makes the [`Tables`] in one pass over the arena: a node compiles to
/// nothing ("quiet") when it is empty, an item repeated `{0}`, or a
/// sequence of such nodes (its items are below it); `skip` leaves the
/// quiet items out of each sequence's live ones.
fn tables(ir: &Ir, utf: bool, skip: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Result<Tables, BuildError>)
    ensures
        r matches Ok(t) ==> tables_ok(ir.nodes@, t),
        // PW9: one step per node and per sequence item.
        final(m).n <= old(m).n + pre_work(ir.nodes@, ir.nodes@.len() as int),
{
    let ghost n0 = m.n;
    let ghost nodes = ir.nodes@;
    let mut quiet: Vec<bool> = Vec::new();
    let mut t = Tables { seg: Vec::new(), live: Vec::new(), allany: Vec::new() };
    let mut i: usize = 0;
    while i < ir.nodes.len()
        invariant
            i <= nodes.len(),
            nodes == ir.nodes@,
            m.n <= n0 + pre_work(nodes, i as int),
            t.seg@.len() == i,
            t.allany@.len() == i,
            forall|k: int| 0 <= k < i ==> seg_ok(nodes, (#[trigger] t.seg@[k]).0, t.seg@[k].1, t.live@, k),
        decreases ir.nodes.len() - i,
    {
        proof {
            m.n = m.n + 1;
            lemma_pre_work_mono(nodes, i + 1, nodes.len() as int);
        }
        let ghost n2 = m.n;
        let node = &ir.nodes[i];
        assert(pre_work(nodes, i + 1) == pre_work(nodes, i as int) + 1 + cat_len(nodes, i as int) + allany_of_work(
            nodes,
            i as int,
        ));
        let start = t.live.len();
        let q = match &node.kind {
            NodeKind::Empty => true,
            NodeKind::Concat(items) => {
                let ghost l0 = t.live@;
                let all = live_items(quiet.as_slice(), items.as_slice(), skip, &mut t.live, Tracked(m))?;
                proof {
                    lemma_segs_extend(nodes, t.seg@, l0, t.live@);
                }
                all
            },
            NodeKind::Repeat(r) => quiet_repeat(ir, r),
            _ => false,
        };
        let end = t.live.len();
        assert(seg_ok(nodes, start, end, t.live@, i as int)) by {
            reveal(seg_ok);
        }
        let ghost s0 = t.seg@;
        push(&mut t.seg, (start, end))?;
        assert(t.seg@[i as int] == (start, end));
        assert forall|k: int| 0 <= k < i implies t.seg@[k] == s0[k] by {}
        push(&mut quiet, q)?;
        let a = match &node.kind {
            NodeKind::Class(_) | NodeKind::Property(_) => utf && crate::compile::utf_allany_counted(
                ir,
                NodeId::new(i),
                &node.kind,
                Tracked(m),
            ),
            _ => false,
        };
        push(&mut t.allany, a)?;
        i += 1;
    }
    proof {
        reveal(tables_ok);
    }
    Ok(t)
}

/// A task's weight in the compile loop's measure: twice the node's
/// weight (`analysis::measure`) for a node, one for a task that neither
/// emits an op nor schedules more, none for a task that emits an op
/// before it schedules anything.
spec fn task_weight(ir: &Ir, t: Task) -> nat {
    match t {
        Task::Node(id) => 2 * weight(ir, id),
        Task::AltStart { .. } => 1,
        Task::CondYes => 1,
        Task::CondNo => 1,
        _ => 0,
    }
}

/// The weight of a task stack.
spec fn tasks_weight(ir: &Ir, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tasks_weight(ir, s.drop_last()) + task_weight(ir, s.last())
    }
}

proof fn lemma_tasks_push(ir: &Ir, s: Seq<Task>, t: Task)
    ensures
        tasks_weight(ir, s.push(t)) == tasks_weight(ir, s) + task_weight(ir, t),
{
    assert(s.push(t).drop_last() =~= s);
}

/// The items from `a` weigh at least item `a` and the items from `b`.
proof fn lemma_wsum_skip(ir: &Ir, s: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a < b <= s.len(),
    ensures
        wsum(ir, s.subrange(a, s.len() as int)) >= weight(ir, s[a]) + wsum(ir, s.subrange(b, s.len() as int)),
    decreases b - a,
{
    let len = s.len() as int;
    assert(s.subrange(a, len).subrange(1, len - a) =~= s.subrange(a + 1, len));
    assert(s.subrange(a, len)[0] == s[a]);
    if a + 1 < b {
        lemma_wsum_skip(ir, s, a + 1, b);
    }
}

/// PW9: what a task may still cost before it emits an op: one for the
/// round that runs it, and what it will schedule. A node twice its size
/// ([`dsz`]); an alternative's start two (the round, and the entry it
/// leaves in its bracket, which the bracket's close reads); every other
/// task one, as each emits an op first and is paid from that op's
/// [`acost`] (a conditional's callout, before its op, too: see
/// `Compiler::paid`).
spec fn tcost(ir: &Ir, t: Task) -> nat {
    match t {
        Task::Node(id) => 2 * dsz(ir.nodes@, id.spec_index() as int),
        Task::AltStart { .. } => 2,
        _ => 1,
    }
}

/// The stack's share: its tasks' [`tcost`].
spec fn phi(ir: &Ir, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        phi(ir, s.drop_last()) + tcost(ir, s.last())
    }
}

proof fn lemma_phi_push(ir: &Ir, s: Seq<Task>, t: Task)
    ensures
        phi(ir, s.push(t)) == phi(ir, s) + tcost(ir, t),
{
    assert(s.push(t).drop_last() =~= s);
}

/// An open bracket's entries, which its close reads once each.
spec fn owt(o: Open) -> nat {
    o.alts@.len() + o.alt_ops@.len()
}

/// The open brackets' entries.
spec fn opot(s: Seq<Open>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        opot(s.drop_last()) + owt(s.last())
    }
}

proof fn lemma_opot_push(s: Seq<Open>, o: Open)
    ensures
        opot(s.push(o)) == opot(s) + owt(o),
{
    assert(s.push(o).drop_last() =~= s);
}

/// The innermost bracket replaced.
proof fn lemma_opot_last(s: Seq<Open>, o: Open)
    requires
        s.len() > 0,
    ensures
        opot(s.update(s.len() - 1, o)) == opot(s.drop_last()) + owt(o),
        opot(s) == opot(s.drop_last()) + owt(s.last()),
{
    assert(s.update(s.len() - 1, o).drop_last() =~= s.drop_last());
}

/// PW9: the potential. [`acost`] for every op the program may still take,
/// the tasks' shares ([`phi`]), the open brackets' entries ([`opot`]) and
/// the called groups (the last check reads each once). Opaque: read
/// through [`lemma_pot`] and [`lemma_pot_frame`] where a step changes it.
#[verifier::opaque]
spec fn cpot<'a, U>(c: Compiler<'a, U>) -> nat {
    ops_pot(acost(c.ir), c.prog.ops@.len()) + phi(c.ir, c.tasks@) + opot(c.open@) + c.calls@.len()
}

proof fn lemma_pot<'a, U>(c: Compiler<'a, U>)
    ensures
        cpot(c) == ops_pot(acost(c.ir), c.prog.ops@.len()) + phi(c.ir, c.tasks@) + opot(c.open@)
            + c.calls@.len(),
{
    reveal(cpot);
}

/// A step that changes none of what the potential reads keeps it.
proof fn lemma_pot_frame<'a, U>(a: Compiler<'a, U>, b: Compiler<'a, U>)
    requires
        a.ir == b.ir,
        a.prog.ops@.len() == b.prog.ops@.len(),
        a.tasks@ == b.tasks@,
        a.open@ == b.open@,
        a.calls@ == b.calls@,
    ensures
        cpot(a) == cpot(b),
{
    reveal(cpot);
}

impl<'a, U: CodeUnit> Compiler<'a, U> {
    /// The arena is well formed and the program within [`MAX_OPS`].
    spec fn inv(&self) -> bool {
        &&& self.ir.wf()
        &&& self.prog.ops@.len() <= MAX_OPS
        &&& tables_ok(self.ir.nodes@, self.tab)
    }

    /// The weight of the scheduled tasks.
    spec fn load(&self) -> nat {
        tasks_weight(self.ir, self.tasks@)
    }

    /// What every step keeps: the invariant and the arena, and no op is
    /// taken back.
    spec fn kept(&self, old: &Self) -> bool {
        &&& self.inv()
        &&& self.ir == old.ir
        &&& self.prog.ops@.len() >= old.prog.ops@.len()
    }

    /// A step that emitted an op.
    spec fn emitted(&self, old: &Self) -> bool {
        &&& self.kept(old)
        &&& self.prog.ops@.len() > old.prog.ops@.len()
    }

    /// A step that emitted an op, or scheduled only tasks that will
    /// (weight none).
    spec fn light(&self, old: &Self) -> bool {
        &&& self.kept(old)
        &&& (self.prog.ops@.len() > old.prog.ops@.len() || self.load() <= old.load())
    }

    /// PW9: the potential ([`cpot`]).
    spec fn pot(&self) -> nat {
        cpot(*self)
    }

    /// PW9: a step from `c0` (`n0` steps counted) to `self` (`n1`) within
    /// `b`: on success, the steps it counted and the potential it leaves
    /// are within the potential before it and `b`; on failure the steps
    /// alone are, with one [`acost`] more (a task that fails after its op
    /// would have paid it: the build ends there).
    spec fn paid(&self, c0: &Self, n0: nat, n1: nat, ok: bool, b: int) -> bool {
        if ok {
            n1 + self.pot() <= n0 + c0.pot() + b
        } else {
            n1 <= n0 + c0.pot() + b + acost(c0.ir)
        }
    }

    fn pc(&self) -> (r: Result<u32, BuildError>)
        ensures
            r matches Ok(pc) ==> pc == self.prog.ops@.len(),
    {
        u32::try_from(self.prog.ops.len()).map_err(|_| codes::ERROR_NOMEMORY)
    }

    fn emit(&mut self, op: Op) -> (r: Result<u32, BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)) && final(self).load() == old(self).load(),
            r is Err ==> final(self).kept(old(self)) && final(self).load() == old(self).load(),
            final(self).tasks == old(self).tasks,
            final(self).open == old(self).open,
            final(self).zero == old(self).zero,
            final(self).calls == old(self).calls,
            r is Ok ==> final(self).pot() + acost(old(self).ir) == old(self).pot(),
            r is Err ==> final(self).pot() == old(self).pot(),
    {
        if self.prog.ops.len() >= MAX_OPS {
            return Err(codes::ERROR_NOMEMORY);
        }
        let pc = self.pc()?;
        let ghost c0 = *self;
        proof {
            lemma_ops_pot_emit(acost(self.ir), self.prog.ops@.len() as nat);
        }
        let r = push(&mut self.prog.ops, op);
        proof {
            lemma_pot(c0);
            lemma_pot(*self);
        }
        r?;
        Ok(pc)
    }

    fn push_task(&mut self, t: Task) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            final(self).kept(old(self)),
            final(self).prog == old(self).prog,
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(t),
            r is Ok ==> final(self).load() == old(self).load() + task_weight(old(self).ir, t),
            r is Err ==> final(self).tasks@ == old(self).tasks@,
            final(self).open == old(self).open,
            final(self).zero == old(self).zero,
            final(self).calls == old(self).calls,
            final(self).tab == old(self).tab,
            r is Ok ==> final(self).pot() == old(self).pot() + tcost(old(self).ir, t),
            r is Err ==> final(self).pot() == old(self).pot(),
    {
        let r = push(&mut self.tasks, t);
        proof {
            lemma_tasks_push(self.ir, old(self).tasks@, t);
            lemma_phi_push(self.ir, old(self).tasks@, t);
            lemma_pot(*old(self));
            lemma_pot(*self);
        }
        r
    }

    fn node(&self, id: NodeId) -> (r: Result<&'a ir::Node, BuildError>)
        ensures
            r matches Ok(n) ==> id.spec_index() < self.ir.nodes@.len() && *n == self.ir.nodes@[id.spec_index() as int],
    {
        let ir: &'a Ir = self.ir;
        ir.get(id).ok_or_else(internal)
    }

    /// Whether node `id` is a class or property upstream compiles to
    /// `OP_ALLANY` ([`Tables`]).
    fn allany_of(&self, id: NodeId) -> bool
        requires
            self.inv(),
            id.spec_index() < self.ir.nodes@.len(),
    {
        proof {
            reveal(tables_ok);
        }
        self.tab.allany[id.index()]
    }

    /// The innermost open bracket's [`Open::upto`] (0 for none).
    fn upto(&self) -> u32 {
        match self.open.last() {
            Some(o) => o.upto,
            None => 0,
        }
    }

    /// [`Open::upto`] for a bracket opened inside the innermost one: a
    /// copy of a repeat of `height` (0 for another bracket, which changes
    /// nothing) that is its last copy unless `nonlast`.
    fn upto_in(&self, height: u32, nonlast: bool) -> u32 {
        let outer = self.upto();
        if height == 0 {
            outer
        } else if nonlast {
            0
        } else if outer > 0 {
            outer
        } else {
            height
        }
    }

    /// Whether repeat `id`, compiled in the innermost open bracket, is
    /// possessive in the copies open around it (`dfa::copy_levels`): its
    /// level is from 1 to the height the cut groups go up to there.
    fn last_copy(&self, id: NodeId) -> bool {
        let level = match self.copies.level.get(id.index()) {
            Some(l) => *l,
            None => 0,
        };
        level != 0 && level <= self.upto()
    }

    fn op_mut(&mut self, at: u32) -> (r: Result<&mut Op, BuildError>)
        ensures
            r is Ok ==> at < old(self).prog.ops@.len() && final(self).prog.ops@ == old(self).prog.ops@.update(at as int, *final(r.unwrap())),
            r is Err ==> final(self).prog.ops@ == old(self).prog.ops@,
            final(self).ir == old(self).ir,
            final(self).tasks == old(self).tasks,
            final(self).open == old(self).open,
            final(self).calls == old(self).calls,
            final(self).zero == old(self).zero,
            final(self).tab == old(self).tab,
            final(self).prog.ops@.len() == old(self).prog.ops@.len(),
    {
        let at = usize::try_from(at).map_err(|_| internal())?;
        self.prog.ops.get_mut(at).ok_or_else(internal)
    }

    /// The innermost open bracket.
    fn top(&mut self) -> (r: Result<&mut Open, BuildError>)
        ensures
            r is Ok ==> old(self).open@.len() > 0 && *r.unwrap() == old(self).open@.last()
                && final(self).open@ == old(self).open@.update(
                old(self).open@.len() - 1,
                *final(r.unwrap()),
            ),
            r is Err ==> final(self).open@ == old(self).open@,
            final(self).ir == old(self).ir,
            final(self).prog == old(self).prog,
            final(self).tasks == old(self).tasks,
            final(self).calls == old(self).calls,
            final(self).zero == old(self).zero,
            final(self).tab == old(self).tab,
    {
        self.open.last_mut().ok_or_else(internal)
    }

    /// Runs one task.
    fn task(&mut self, t: Task, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).kept(old(self)),
            r is Ok ==> final(self).prog.ops@.len() > old(self).prog.ops@.len() || final(self).load()
                < old(self).load() + task_weight(old(self).ir, t),
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, tcost(old(self).ir, t) - 1),
    {
        proof {
            lemma_dtop(self.ir, 0);
        }
        match t {
            Task::Node(id) => self.enter(id, Tracked(m)),
            Task::Group { kind, body, group, ket, look, height, nonlast } => self.open_group(
                kind,
                body,
                group,
                ket,
                look,
                height,
                nonlast,
                Tracked(m),
            ),
            Task::AltStart { index } => self.alt_start(index),
            Task::AltEnd => self.alt_end(),
            Task::Close => self.close(Tracked(m)),
            Task::Zero { skip_zero } => {
                let op = if skip_zero {
                    Op::SkipZero { skip: 0 }
                } else {
                    Op::BraZero { skip: 0 }
                };
                let at = self.emit(op)?;
                let ghost e = *self;
                if self.zero.replace(at).is_some() {
                    return Err(internal());
                }
                proof {
                    lemma_pot_frame(e, *self);
                }
                Ok(())
            },
            Task::CondYes => self.cond_branch(true),
            Task::CondNo => self.cond_branch(false),
            Task::Cond { id, ket } => self.conditional(id, ket, Tracked(m)),
            Task::OpenWrap => self.open_wrap(),
        }
    }

    /// Starts alternative `index` of the innermost open bracket.
    fn alt_start(&mut self, index: usize) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).kept(old(self)),
            final(self).tasks == old(self).tasks,
            // PW9: the entry its bracket's close reads (less its op's
            // share when it emits one).
            r is Ok ==> final(self).pot() <= old(self).pot() + 1,
    {
        let pc = self.pc()?;
        let ghost s0 = self.open@;
        let ghost c0 = *self;
        let open = self.top()?;
        let back = open.backs.get(index).copied().unwrap_or(0);
        let r = push(&mut open.alts, AltStart { pc, back });
        proof {
            lemma_opot_last(s0, self.open@.last());
            lemma_pot(c0);
            lemma_pot(*self);
            assert(self.open@.drop_last() =~= s0.drop_last());
        }
        r?;
        // Upstream's OP_VREVERSE, which its DFA fails at (#2452).
        if back == VARIABLE_BACK {
            self.emit(Op::Unsupported(codes::ERROR_DFA_UITEM))?;
        }
        Ok(())
    }

    /// Ends an alternative that is not the last: emits `Alt`.
    fn alt_end(&mut self) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)),
            final(self).tasks == old(self).tasks,
            // PW9: its op, and the entry its bracket's close reads.
            r is Ok ==> final(self).pot() + acost(old(self).ir) == old(self).pot() + 1,
    {
        let at = self.emit(Op::Alt { ket: 0 })?;
        let ghost s0 = self.open@;
        let ghost c0 = *self;
        let open = self.top()?;
        let r = push(&mut open.alt_ops, at);
        proof {
            lemma_opot_last(s0, self.open@.last());
            lemma_pot(c0);
            lemma_pot(*self);
            assert(self.open@.drop_last() =~= s0.drop_last());
        }
        r
    }

    /// Records the start of the innermost conditional's "yes" branch, or
    /// of its "no" branch.
    fn cond_branch(&mut self, yes: bool) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).kept(old(self)),
            final(self).tasks == old(self).tasks,
            r is Ok ==> final(self).pot() == old(self).pot(),
    {
        let pc = self.pc()?;
        let ghost s0 = self.open@;
        let ghost c0 = *self;
        let open = self.top()?;
        if yes {
            open.yes = Some(pc);
        } else {
            open.no = Some(pc);
        }
        proof {
            lemma_opot_last(s0, self.open@.last());
            lemma_pot(c0);
            lemma_pot(*self);
            assert(self.open@.drop_last() =~= s0.drop_last());
        }
        Ok(())
    }

    /// Opens a plain group with one alternative made of what follows until
    /// its `Close`.
    fn open_wrap(&mut self) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)),
            final(self).tasks == old(self).tasks,
            // PW9: its op, and its alternative's entry.
            r is Ok ==> final(self).pot() + acost(old(self).ir) == old(self).pot() + 1,
    {
        let at = self.emit(Op::Bra { kind: BraKind::Plain, first: 0, count: 0, ket: 0 })?;
        let pc = self.pc()?;
        let mut alts = Vec::new();
        push(&mut alts, AltStart { pc, back: 0 })?;
        let ghost e = *self;
        let open = Open {
            at,
            zero: self.zero.take(),
            ket: KetKind::Plain,
            alts,
            alt_ops: Vec::new(),
            backs: Vec::new(),
            no: None,
            yes: None,
            upto: self.upto(),
        };
        let ghost s0 = self.open@;
        let ghost o = open;
        let r = push(&mut self.open, open);
        proof {
            lemma_opot_push(s0, o);
            lemma_pot(e);
            lemma_pot(*self);
        }
        r
    }

    /// Emits a `Bra` and schedules its alternatives and its close.
    #[allow(clippy::too_many_arguments)]
    fn open_group(
        &mut self,
        kind: BraKind,
        body: Body,
        group: Option<u32>,
        ket: KetKind,
        look: Option<NodeId>,
        height: u32,
        nonlast: bool,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)),
            // PW9: paid from its `Bra`'s share.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, 0),
    {
        let ghost n0 = m.n;
        let ghost a = acost(self.ir);
        let at = self.emit(Op::Bra { kind, first: 0, count: 0, ket: 0 })?;
        let ghost mid = *self;
        if let Some(g) = group {
            let slot = match usize::try_from(g) {
                Ok(g) => self.prog.groups.get_mut(g),
                Err(_) => None,
            };
            let slot = slot.ok_or_else(internal)?;
            if *slot == u32::MAX {
                *slot = at;
            }
        }
        proof {
            lemma_dtop(self.ir, 0);
        }
        let alts = self.alts_of(body)?;
        let backs = self.backs_of(look, alts.len(), Tracked(m))?;
        let open = Open {
            at,
            zero: self.zero.take(),
            ket,
            alts: Vec::new(),
            alt_ops: Vec::new(),
            backs,
            no: None,
            yes: None,
            upto: self.upto_in(height, nonlast),
        };
        let ghost s0 = self.open@;
        let ghost o = open;
        push(&mut self.open, open)?;
        proof {
            lemma_opot_push(s0, o);
            lemma_pot(mid);
            lemma_pot(*self);
        }
        self.push_task(Task::Close)?;
        if alts.is_empty() {
            // An empty group has one empty alternative.
            return self.push_task(Task::AltStart { index: 0 });
        }
        self.schedule_alts(alts.as_slice(), Tracked(m))
    }

    /// Schedules a group's alternatives, each with its start and the `Alt`
    /// before it, in reverse (they run last in, first out).
    fn schedule_alts(&mut self, alts: &[NodeId], Tracked(m): Tracked<&mut Meter>) -> (r: Result<
        (),
        BuildError,
    >)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).kept(old(self)),
            r is Ok ==> final(self).prog.ops@.len() == old(self).prog.ops@.len(),
            // PW9: what [`asum`] counts.
            r is Ok ==> final(m).n + final(self).pot() <= old(m).n + old(self).pot() + asum(
                old(self).ir.nodes@,
                alts@,
                0,
            ),
            r is Err ==> final(m).n <= old(m).n + old(self).pot() + asum(old(self).ir.nodes@, alts@, 0),
    {
        let ghost n1 = m.n;
        let ghost p2 = self.pot();
        let mut index = alts.len();
        while index > 0
            invariant
                index <= alts@.len(),
                self.kept(old(self)),
                self.prog.ops@.len() == old(self).prog.ops@.len(),
                self.ir == old(self).ir,
                m.n + self.pot() <= n1 + p2 + asum(self.ir.nodes@, alts@, index as int),
            decreases index,
        {
            index -= 1;
            proof {
                m.n = m.n + 1;
                lemma_asum_mono(self.ir.nodes@, alts@, index as int, index + 1);
                lemma_asum_mono(self.ir.nodes@, alts@, 0, index as int);
            }
            let Some(&alt) = alts.get(index) else {
                break;
            };
            self.push_task(Task::Node(alt))?;
            self.push_task(Task::AltStart { index })?;
            if index > 0 {
                self.push_task(Task::AltEnd)?;
            }
        }
        proof {
            lemma_asum_mono(self.ir.nodes@, alts@, 0, index as int);
        }
        Ok(())
    }

    /// A group's alternatives: an alternation's children, or its one node.
    fn alts_of(&self, body: Body) -> (r: Result<Vec<NodeId>, BuildError>)
        requires
            self.inv(),
        ensures
            // PW9: what scheduling them costs.
            r is Ok ==> asum(self.ir.nodes@, r.unwrap()@, 0) <= 4 * dtop(self.ir) + 4,
    {
        proof {
            lemma_dtop(self.ir, 0);
        }
        match body {
            Body::Empty => Ok(Vec::new()),
            Body::Node(id) => match &self.node(id)?.kind {
                NodeKind::Alternation(items) => {
                    let mut v = Vec::new();
                    crate::vm::verify::vec_try_reserve_exact(&mut v, items.len()).map_err(
                        |_| codes::ERROR_NOMEMORY,
                    )?;
                    crate::budget::extend_within(&mut v, items.as_slice());
                    proof {
                        let x = id.spec_index() as int;
                        assert(v@ =~= items@);
                        crate::compile::work::lemma_kids_below(self.ir, x);
                        lemma_asum_le(self.ir.nodes@, x, items@, 0);
                        lemma_dsz(self.ir.nodes@, x);
                        lemma_own(self.ir.nodes@, x);
                        lemma_dtop(self.ir, x);
                    }
                    Ok(v)
                },
                _ => {
                    let mut v = Vec::new();
                    push(&mut v, id)?;
                    proof {
                        lemma_dtop(self.ir, id.spec_index() as int);
                        assert(asum(self.ir.nodes@, v@, 1) == 0);
                    }
                    Ok(v)
                },
            },
        }
    }

    /// A lookbehind's step back for each of its `count` alternatives (none
    /// for another group).
    fn backs_of(&self, look: Option<NodeId>, count: usize, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
        Vec<u32>,
        BuildError,
    >)
        requires
            self.inv(),
        ensures
            // PW9: one step per branch.
            final(m).n <= old(m).n + dtop(self.ir),
    {
        let ghost n0 = m.n;
        proof {
            lemma_dtop(self.ir, 0);
        }
        let mut backs = Vec::new();
        if let Some(look) = look {
            if let NodeKind::Lookaround(l) = &self.node(look)?.kind {
                if l.length.is_some() {
                    if l.branches.len() != count {
                        return Err(internal());
                    }
                    crate::vm::verify::vec_try_reserve_exact(&mut backs, count).map_err(
                        |_| codes::ERROR_NOMEMORY,
                    )?;
                    proof {
                        lemma_own_le(self.ir, look.spec_index() as int);
                        lemma_own(self.ir.nodes@, look.spec_index() as int);
                    }
                    let mut k: usize = 0;
                    while k < l.branches.len()
                        invariant
                            k <= l.branches@.len(),
                            backs@.len() == k,
                            l.branches@.len() == count,
                            crate::budget::spec_capacity(&backs) >= count,
                            m.n == n0 + k,
                            l.branches@.len() <= dtop(self.ir),
                        decreases l.branches.len() - k,
                    {
                        proof {
                            m.n = m.n + 1;
                        }
                        // `min` is the body's shortest in a variable-length
                        // lookbehind: a branch of another length starts
                        // with OP_VREVERSE in upstream's code.
                        let b = l.branches[k];
                        let back = if b.min != b.max {
                            VARIABLE_BACK
                        } else {
                            b.max
                        };
                        crate::budget::push_within(&mut backs, back);
                        k += 1;
                    }
                }
            }
        }
        Ok(backs)
    }

    /// Emits the `Ket` of the innermost open bracket and patches it.
    fn close(&mut self, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)),
            // PW9: its loops read the bracket's entries, which it pops.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, 0),
    {
        let ghost n0 = m.n;
        let ghost s0 = self.open@;
        let open = self.open.pop().ok_or_else(internal)?;
        proof {
            lemma_opot_last(s0, s0.last());
            assert(self.open@ =~= s0.drop_last());
            lemma_pot(*old(self));
            lemma_pot(*self);
        }
        let ket = self.emit(Op::Ket { repeat: open.ket == KetKind::Repeat, bra: open.at })?;
        let ghost mid = *self;
        let mut k: usize = 0;
        while k < open.alt_ops.len()
            invariant
                self.ir == mid.ir,
                self.prog.ops@.len() == mid.prog.ops@.len(),
                self.tasks@ == mid.tasks@,
                self.open@ == mid.open@,
                self.calls@ == mid.calls@,
                self.tab == mid.tab,
                k <= open.alt_ops@.len(),
                m.n == n0 + k,
            decreases open.alt_ops.len() - k,
        {
            proof {
                m.n = m.n + 1;
            }
            *self.op_mut(open.alt_ops[k])? = Op::Alt { ket };
            k += 1;
        }
        let after = ket.checked_add(1).ok_or_else(internal)?;
        if let Some(z) = open.zero {
            let op = self.op_mut(z)?;
            match *op {
                Op::BraZero { .. } => *op = Op::BraZero { skip: after },
                Op::SkipZero { .. } => *op = Op::SkipZero { skip: after },
                _ => return Err(internal()),
            }
        }
        let first = u32::try_from(self.prog.alts.len()).map_err(|_| internal())?;
        let count = u32::try_from(open.alts.len()).map_err(|_| internal())?;
        let cur = *self.op_mut(open.at)?;
        match cur {
            Op::Bra { kind, .. } => {
                let mut k: usize = 0;
                while k < open.alts.len()
                    invariant
                        self.ir == mid.ir,
                        self.prog.ops@.len() == mid.prog.ops@.len(),
                        self.tasks@ == mid.tasks@,
                        self.open@ == mid.open@,
                        self.calls@ == mid.calls@,
                        self.tab == mid.tab,
                        k <= open.alts@.len(),
                        m.n == n0 + open.alt_ops@.len() + k,
                    decreases open.alts.len() - k,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    push(&mut self.prog.alts, open.alts[k])?;
                    k += 1;
                }
                *self.op_mut(open.at)? = Op::Bra { kind, first, count, ket };
            },
            Op::Cond { cond, callout, .. } => {
                let yes = open.yes.ok_or_else(internal)?;
                let no = open.no.unwrap_or(after);
                *self.op_mut(open.at)? = Op::Cond { cond, callout, yes, no };
            },
            _ => return Err(internal()),
        }
        proof {
            lemma_pot_frame(mid, *self);
        }
        Ok(())
    }

    fn enter(&mut self, id: NodeId, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).kept(old(self)),
            r is Ok ==> final(self).prog.ops@.len() > old(self).prog.ops@.len() || final(self).load()
                < old(self).load() + 2 * weight(old(self).ir, id),
            // PW9: paid from the node's share.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                r is Ok,
                2 * dsz(old(self).ir.nodes@, id.spec_index() as int) - 1,
            ),
    {
        proof {
            lemma_weight_pos(self.ir, id);
            lemma_dsz(self.ir.nodes@, id.spec_index() as int);
            lemma_own(self.ir.nodes@, id.spec_index() as int);
        }
        let node = self.node(id)?;
        match &node.kind {
            NodeKind::Empty => {},
            NodeKind::Concat(items) => self.concat(id, items.as_slice(), Tracked(m))?,
            NodeKind::Alternation(_) | NodeKind::Group(_) => {
                let body = match node.kind {
                    NodeKind::Group(child) => child,
                    _ => id,
                };
                self.group(BraKind::Plain, Body::Node(body), None, KetKind::Plain, 0, false)?;
            },
            NodeKind::Capture { group, child } => {
                self.group(BraKind::Plain, Body::Node(*child), Some(*group), KetKind::Plain, 0, false)?;
            },
            NodeKind::Atomic(child) => {
                self.group(BraKind::Once, Body::Node(*child), None, KetKind::Plain, 0, false)?;
            },
            // `(?!)` not repeated is `OP_FAIL` in upstream's code (#339).
            NodeKind::Lookaround(_) => {
                if self.empty_negative_lookahead(id)? {
                    self.emit(Op::Fail)?;
                } else {
                    self.lookaround(id, KetKind::Plain, Tracked(m))?
                }
            },
            NodeKind::ScanSubstring { child, .. } | NodeKind::ScriptRun { child, .. } => {
                self.group(
                    BraKind::Unsupported(codes::ERROR_DFA_UITEM),
                    Body::Node(*child),
                    None,
                    KetKind::Plain,
                    0,
                    false,
                )?;
            },
            NodeKind::Conditional(_) => self.conditional(id, KetKind::Plain, Tracked(m))?,
            NodeKind::Repeat(r) => {
                proof {
                    let x = id.spec_index() as int;
                    assert(children_below(&self.ir.nodes@[x].kind, x));
                    lemma_weight_lt(self.ir, r.child, id);
                    lemma_one_child(self.ir, x, r.child);
                }
                self.repeat(id, *r, Tracked(m))?
            },
            _ => {
                let op = self.simple(id, Tracked(m))?.ok_or_else(internal)?;
                self.emit(op)?;
            },
        }
        Ok(())
    }

    /// Schedules a sequence's items that compile to something
    /// ([`Tables`]), in reverse (they run last in, first out).
    fn concat(&mut self, id: NodeId, items: &[NodeId], Tracked(m): Tracked<&mut Meter>) -> (r: Result<
        (),
        BuildError,
    >)
        requires
            old(self).inv(),
            id.spec_index() < old(self).ir.nodes@.len(),
            old(self).ir.nodes@[id.spec_index() as int].kind matches NodeKind::Concat(v) && v@ == items@,
        ensures
            r is Ok ==> final(self).kept(old(self)),
            r is Ok ==> final(self).load() < old(self).load() + 2 * weight(old(self).ir, id),
            // PW9: paid from the node's share.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                r is Ok,
                2 * dsz(old(self).ir.nodes@, id.spec_index() as int) - 1,
            ),
    {
        let ghost l0 = self.load();
        let ghost x = id.spec_index() as int;
        let ghost len = items@.len() as int;
        let ghost n0 = m.n;
        let ghost p0 = self.pot();
        let ghost nodes = self.ir.nodes@;
        proof {
            lemma_weight_pos(self.ir, id);
            lemma_dsz(nodes, x);
            assert(children_below(&self.ir.nodes@[x].kind, x));
            crate::compile::work::lemma_kids_below(self.ir, x);
            lemma_drsum(nodes, x, items@, len);
            assert(items@.subrange(len, len) =~= Seq::<NodeId>::empty());
        }
        // The segment's positions rise and are below the items
        // (`tables_ok`): scheduled last first, each is below the one
        // before.
        let ghost tab = self.tab;
        proof {
            reveal(tables_ok);
            assert(seg_ok(nodes, tab.seg@[x].0, tab.seg@[x].1, tab.live@, x));
            assert(cat_len(nodes, x) == len);
        }
        let ghost (s, e) = tab.seg@[x];
        assert(s <= e <= tab.live@.len() && (forall|j: int| s <= j < e ==> (#[trigger] tab.live@[j]) < len) && (forall|
            j: int,
        | s <= j && j + 1 < e ==> #[trigger] tab.live@[j] < tab.live@[j + 1])) by {
            reveal(seg_ok);
        }
        let (start, end) = self.tab.seg[id.index()];
        // `prev`: the last position scheduled.
        let ghost mut prev: int = len;
        let mut j = end;
        while j > start
            invariant
                start <= j <= end,
                0 <= prev <= len,
                j < end ==> prev == tab.live@[j as int],
                j == end ==> prev == len,
                self.tab == tab,
                self.kept(old(self)),
                self.load() <= l0 + 2 * wsum(self.ir, items@.subrange(prev as int, len)),
                nodes == self.ir.nodes@,
                m.n + self.pot() <= n0 + p0 + 2 * drsum(nodes, x, items@, prev as int),
            decreases j,
        {
            j -= 1;
            proof {
                m.n = m.n + 1;
                lemma_drsum_mono(nodes, x, items@, 0, prev as int);
            }
            let p = self.tab.live[j];
            proof {
                assert(tab.live@[j as int] < cat_len(nodes, x));
                if j + 1 < end {
                    assert(tab.live@[j as int] < tab.live@[j + 1]);
                }
            }
            let item = items[p];
            proof {
                lemma_drsum(nodes, x, items@, p as int);
                lemma_dcsz(nodes, x, item);
                lemma_drsum_mono(nodes, x, items@, p + 1, prev as int);
                lemma_drsum_mono(nodes, x, items@, 0, p as int);
                lemma_wsum_skip(self.ir, items@, p as int, prev as int);
            }
            self.push_task(Task::Node(item))?;
            proof {
                prev = p as int;
            }
        }
        proof {
            assert(items@.subrange(0, len) =~= items@);
            lemma_drsum_mono(nodes, x, items@, 0, prev as int);
            if prev > 0 {
                lemma_wsum_skip(self.ir, items@, 0, prev as int);
            }
            if len > 0 {
                assert(items@[0].spec_index() < x);
                lemma_wsum_below(self.ir, items@, x);
                lemma_children_lighter(self.ir, x, wsum(self.ir, items@));
            }
        }
        Ok(())
    }

    /// The op for a node that is not a group, or `None` for a node that
    /// is.
    fn simple(&mut self, id: NodeId, Tracked(m): Tracked<&mut Meter>) -> (r: Result<Option<Op>, BuildError>)
        requires
            old(self).inv(),
        ensures
            final(self).kept(old(self)),
            final(self).prog.ops == old(self).prog.ops,
            final(self).tasks == old(self).tasks,
            // PW9: a callout's text, a call's entry.
            final(m).n + final(self).pot() <= old(m).n + old(self).pot() + own(
                old(self).ir.nodes@,
                id.spec_index() as int,
            ),
    {
        proof {
            lemma_own(self.ir.nodes@, id.spec_index() as int);
        }
        let node = self.node(id)?;
        let allany = self.allany_of(id);
        let single = |item: Item| -> (r: Op)
            ensures
                r == (Op::Item { item, min: 1, max: 1, possessive: false }),
            { Op::Item { item, min: 1, max: 1, possessive: false } };
        let uitem = Op::Unsupported(codes::ERROR_DFA_UITEM);
        Ok(
            Some(
                match &node.kind {
                    NodeKind::Literal(c) => single(Item::Char(*c)),
                    NodeKind::CaselessLiteral(_) => single(Item::Caseless(id)),
                    // Upstream compiles these to OP_ALLANY in UTF mode (#375).
                    NodeKind::Class(_) if allany => single(Item::AllAny),
                    NodeKind::Property(_) if allany => single(Item::AllAny),
                    NodeKind::Class(_) => single(Item::Class(id)),
                    NodeKind::Property(p) => single(Item::Prop(*p)),
                    NodeKind::AnyChar => single(Item::AllAny),
                    NodeKind::AnyNotNewline => single(Item::Any),
                    // Upstream compiles `\C` as `.` with DOTALL outside UTF mode.
                    NodeKind::AnyCodeUnit if !self.utf => single(Item::AllAny),
                    NodeKind::AnyNewline => single(Item::AnyNewline),
                    NodeKind::ExtendedGrapheme => single(Item::ExtUni),
                    NodeKind::Assertion(a) => Op::Assert(self.anchor(*a, node.options)),
                    NodeKind::Recurse(r) => {
                        if r.returns.is_some() {
                            uitem
                        } else {
                            let pushed = push(&mut self.calls, r.group);
                            proof {
                                lemma_pot(*old(self));
                                lemma_pot(*self);
                            }
                            pushed?;
                            Op::Recurse { group: r.group }
                        }
                    },
                    // `(*FAIL:NAME)` sets a mark first, which the DFA cannot do.
                    NodeKind::Verb(v) if v.kind == VerbKind::Fail && v.name.is_none() => Op::Fail,
                    NodeKind::Callout(cb) => Op::Callout(self.callout(cb, Tracked(m))?),
                    NodeKind::AnyCodeUnit
                    | NodeKind::ResetMatchStart
                    | NodeKind::Backref(_)
                    | NodeKind::Verb(_) => uitem,
                    NodeKind::Empty
                    | NodeKind::Concat(_)
                    | NodeKind::Alternation(_)
                    | NodeKind::Group(_)
                    | NodeKind::Capture { .. }
                    | NodeKind::Atomic(_)
                    | NodeKind::Lookaround(_)
                    | NodeKind::ScanSubstring { .. }
                    | NodeKind::ScriptRun { .. }
                    | NodeKind::Conditional(_)
                    | NodeKind::Repeat(_) => return Ok(None),
                },
            ),
        )
    }

    fn anchor(&self, a: Anchor, options: ir::OptionBits) -> Assert {
        match a {
            Anchor::SubjectStart => Assert::Sod,
            Anchor::SubjectEnd => Assert::Eod,
            Anchor::SubjectEndOrNewline => Assert::Eodn,
            Anchor::Circ => Assert::Circ,
            Anchor::CircMultiline { alt_circumflex } => Assert::CircM { alt_circumflex },
            Anchor::Dollar { .. } => Assert::Doll,
            Anchor::DollarMultiline => Assert::DollM,
            Anchor::MatchStart => Assert::Som,
            Anchor::WordBoundary { negated } => Assert::WordBoundary {
                negated,
                ucp: options.compile & UCP != 0 && options.extra & EXTRA_ASCII_BSW == 0,
            },
        }
    }

    fn callout(&mut self, cb: &ir::Callout, Tracked(m): Tracked<&mut Meter>) -> (r: Result<u32, BuildError>)
        requires
            old(self).inv(),
        ensures
            final(self).kept(old(self)),
            final(self).prog.ops == old(self).prog.ops,
            final(self).tasks == old(self).tasks,
            final(self).open == old(self).open,
            final(self).calls == old(self).calls,
            final(self).zero == old(self).zero,
            final(self).pot() == old(self).pot(),
            // PW9: one step per unit of its text, copied for each op that
            // names it.
            final(m).n <= old(m).n + crate::compile::work::callout_text(*cb),
    {
        let ghost n0 = m.n;
        let (number, string, string_offset) = match &cb.kind {
            CalloutKind::Number(n) => (*n, None, 0),
            CalloutKind::Auto => (255, None, 0),
            CalloutKind::String { text, offset, .. } => {
                let mut v = Vec::new();
                crate::vm::verify::vec_try_reserve_exact(&mut v, text.len()).map_err(
                    |_| codes::ERROR_NOMEMORY,
                )?;
                // The text is widened code units (design 4.9).
                let mut k: usize = 0;
                while k < text.len()
                    invariant
                        k <= text@.len(),
                        v@.len() == k,
                        crate::budget::spec_capacity(&v) >= text@.len(),
                        m.n == n0 + k,
                    decreases text@.len() - k,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    let u = U::from_value(text[k]).ok_or_else(internal)?;
                    crate::budget::push_within(&mut v, u);
                    k += 1;
                }
                (0, Some(crate::vm::callout::boxed(v)), offset.checked_add(1).ok_or_else(internal)?)
            },
        };
        let i = u32::try_from(self.prog.callouts.len()).map_err(|_| internal())?;
        let r = push(
            &mut self.prog.callouts,
            CalloutPoint {
                number,
                string,
                string_offset,
                pattern_position: cb.pattern_position,
                next_item_length: cb.next_item_length,
            },
        );
        proof {
            lemma_pot_frame(*old(self), *self);
        }
        r?;
        Ok(i)
    }

    /// Schedules one copy of a group; for a copy of a repeat upstream
    /// copies, its `height` and whether it is `nonlast` ([`Task::Group`]).
    fn group(
        &mut self,
        kind: BraKind,
        body: Body,
        group: Option<u32>,
        ket: KetKind,
        height: u32,
        nonlast: bool,
    ) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            r is Ok ==> final(self).pot() == old(self).pot() + 1,
            r is Err ==> final(self).pot() == old(self).pot(),
    {
        self.push_task(Task::Group { kind, body, group, ket, look: None, height, nonlast })
    }

    /// Whether `id` is `(?!)`, a negative lookahead with nothing in it,
    /// which upstream compiles to `OP_FAIL` unless a quantifier follows
    /// it (or, with auto-callouts, a callout is in it). As an assertion it
    /// would differ under `PCRE2_NOTEMPTY`, which upstream's DFA applies
    /// to a nested match too: the empty body would not match, so the
    /// assertion would hold (#339).
    fn empty_negative_lookahead(&self, id: NodeId) -> (r: Result<bool, BuildError>)
        ensures
            r matches Ok(true) ==> id.spec_index() < self.ir.nodes@.len()
                && self.ir.nodes@[id.spec_index() as int].kind is Lookaround,
    {
        Ok(match &self.node(id)?.kind {
            NodeKind::Lookaround(l) => {
                l.direction == LookDirection::Ahead && l.negated && matches!(
                    self.node(l.child)?.kind,
                    NodeKind::Empty
                )
            },
            _ => false,
        })
    }

    fn lookaround(&mut self, id: NodeId, ket: KetKind, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: its branches, and the group it schedules.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                r is Ok,
                lbr(old(self).ir.nodes@, id.spec_index() as int) as int + 1,
            ),
    {
        let ghost n0 = m.n;
        let NodeKind::Lookaround(l) = &self.node(id)?.kind else {
            return Err(internal());
        };
        let behind = l.direction == LookDirection::Behind;
        // A variable-length lookbehind runs as upstream's does: the
        // branches upstream starts with OP_VREVERSE fail the match when
        // reached ([`VARIABLE_BACK`]), the others run before that.
        let kind = if !l.atomic {
            BraKind::Unsupported(codes::ERROR_DFA_UITEM)
        } else {
            BraKind::Assert { behind, negated: l.negated }
        };
        self.push_task(
            Task::Group {
                kind,
                body: Body::Node(l.child),
                group: None,
                ket,
                look: if behind {
                    Some(id)
                } else {
                    None
                },
                // Not counted: `dfa::copy_levels` leaves a repeated
                // assertion's copies alone.
                height: 0,
                nonlast: false,
            },
        )
    }

    fn conditional(&mut self, id: NodeId, ket: KetKind, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).emitted(old(self)),
            // PW9: paid from its `Cond`'s share (its callout's text,
            // copied before the op, too: on failure that is the one
            // `acost` more `paid` allows).
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, 0),
    {
        let NodeKind::Conditional(c) = &self.node(id)?.kind else {
            return Err(internal());
        };
        proof {
            lemma_own_le(self.ir, c.yes.spec_index() as int);
            match c.no {
                Some(no) => lemma_own_le(self.ir, no.spec_index() as int),
                None => {},
            }
        }
        let (cond, callout, assertion) = self.cond_of(c, Tracked(m))?;
        let at = self.emit(Op::Cond { cond, callout, yes: 0, no: 0 })?;
        let ghost mid = *self;
        let open = Open {
            at,
            zero: self.zero.take(),
            ket,
            alts: Vec::new(),
            alt_ops: Vec::new(),
            backs: Vec::new(),
            no: None,
            yes: None,
            upto: self.upto(),
        };
        let ghost s0 = self.open@;
        let ghost o = open;
        push(&mut self.open, open)?;
        proof {
            lemma_opot_push(s0, o);
            lemma_pot(mid);
            lemma_pot(*self);
        }
        self.push_task(Task::Close)?;
        if let Some(no) = c.no {
            self.push_task(Task::Node(no))?;
            self.push_task(Task::CondNo)?;
            self.push_task(Task::AltEnd)?;
        }
        self.push_task(Task::Node(c.yes))?;
        self.push_task(Task::CondYes)?;
        if let Some(a) = assertion {
            // The condition's assertion runs as its own bracket; a
            // non-atomic one as an assertion that succeeds when its body
            // matches.
            let NodeKind::Lookaround(l) = &self.node(a)?.kind else {
                return Err(internal());
            };
            if l.atomic {
                self.lookaround(a, KetKind::Plain, Tracked(m))?;
            } else {
                self.push_task(
                    Task::Group {
                        kind: BraKind::Assert { behind: false, negated: false },
                        body: Body::Node(l.child),
                        group: None,
                        ket: KetKind::Plain,
                        look: None,
                        height: 0,
                        nonlast: false,
                    },
                )?;
            }
        }
        Ok(())
    }

    /// A conditional's condition, its callout's index and the assertion
    /// it runs, if any.
    fn cond_of(&mut self, c: &ir::Conditional, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
        (CondKind, Option<u32>, Option<NodeId>),
        BuildError,
    >)
        requires
            old(self).inv(),
        ensures
            final(self).kept(old(self)),
            final(self).prog.ops == old(self).prog.ops,
            final(self).tasks == old(self).tasks,
            final(self).open == old(self).open,
            final(self).calls == old(self).calls,
            final(self).zero == old(self).zero,
            final(self).pot() == old(self).pot(),
            // PW9: its callout's text.
            final(m).n <= old(m).n + dtop(old(self).ir),
            r matches Ok((_, _, Some(a))) ==> lbr(old(self).ir.nodes@, a.spec_index() as int) + 1 <= dtop(
                old(self).ir,
            ),
    {
        proof {
            lemma_dtop(self.ir, 0);
            match c.cond {
                Condition::Assertion { callout: co, assertion: a } => {
                    lemma_own_le(self.ir, a.spec_index() as int);
                    match co {
                        Some(co) => {
                            lemma_own_le(self.ir, co.spec_index() as int);
                            lemma_own(self.ir.nodes@, co.spec_index() as int);
                        },
                        None => {},
                    }
                },
                _ => {},
            }
        }
        let mut callout = None;
        let mut assertion = None;
        let cond = match &c.cond {
            Condition::Group(_) | Condition::Recursion(_) => {
                CondKind::Unsupported(codes::ERROR_DFA_UCOND)
            },
            Condition::RecursionAny => CondKind::RecursionAny,
            Condition::Define => CondKind::False,
            Condition::Version(v) => {
                if *v {
                    CondKind::True
                } else {
                    CondKind::False
                }
            },
            Condition::Assertion { callout: co, assertion: a } => {
                if let Some(co) = co {
                    let NodeKind::Callout(cb) = &self.node(*co)?.kind else {
                        return Err(internal());
                    };
                    callout = Some(self.callout(cb, Tracked(m))?);
                }
                let negative_empty = self.empty_negative_lookahead(*a)?;
                match &self.node(*a)?.kind {
                    // `(?(?!)`: upstream's condition is `OP_FAIL`, always
                    // false (#339).
                    NodeKind::Lookaround(_) if negative_empty => CondKind::False,
                    NodeKind::Lookaround(l) if l.atomic => {
                        assertion = Some(*a);
                        CondKind::Assert { success: !l.negated }
                    },
                    // Upstream runs a non-atomic lookahead condition as a
                    // plain group, and takes the "no" branch when it
                    // matches.
                    NodeKind::Lookaround(l) if l.direction == LookDirection::Ahead => {
                        assertion = Some(*a);
                        CondKind::Assert { success: false }
                    },
                    _ => CondKind::Unsupported(codes::ERROR_DFA_UITEM),
                }
            },
        };
        Ok((cond, callout, assertion))
    }

    /// Schedules one copy of `id` as a group, repeating if `ket` says so;
    /// `nonlast` for a copy other than the repeat's last (#2469). A
    /// lookaround's or conditional's copies carry no height, as
    /// `dfa::copy_levels` leaves their repeats alone.
    fn copy(&mut self, id: NodeId, ket: KetKind, nonlast: bool, Tracked(m): Tracked<&mut Meter>) -> (r:
        Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: the task it schedules, and a lookaround's branches.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                r is Ok,
                lbr(old(self).ir.nodes@, id.spec_index() as int) as int + 1,
            ),
    {
        let h = match self.copies.height.get(id.index()) {
            Some(h) => *h,
            None => 0,
        };
        let node = self.node(id)?;
        match &node.kind {
            NodeKind::Group(child) => self.group(BraKind::Plain, Body::Node(*child), None, ket, h, nonlast),
            NodeKind::Alternation(_) => self.group(BraKind::Plain, Body::Node(id), None, ket, h, nonlast),
            NodeKind::Capture { group, child } => {
                self.group(BraKind::Plain, Body::Node(*child), Some(*group), ket, h, nonlast)
            },
            NodeKind::Atomic(child) => self.group(BraKind::Once, Body::Node(*child), None, ket, h, nonlast),
            NodeKind::Lookaround(_) => self.lookaround(id, ket, Tracked(m)),
            NodeKind::Conditional(_) => self.push_task(Task::Cond { id, ket }),
            NodeKind::ScanSubstring { child, .. } | NodeKind::ScriptRun { child, .. } => self.group(
                BraKind::Unsupported(codes::ERROR_DFA_UITEM),
                Body::Node(*child),
                None,
                ket,
                h,
                nonlast,
            ),
            NodeKind::Empty => self.group(BraKind::Plain, Body::Empty, None, ket, h, nonlast),
            // Anything else (a call, a backreference, ...) is wrapped in a
            // group, as upstream wraps a repeated recursion.
            _ => self.group(BraKind::Plain, Body::Node(id), None, ket, h, nonlast),
        }
    }

    /// Compiles repeat node `id`, which is `r`.
    fn repeat(&mut self, id: NodeId, r: ir::Repeat, Tracked(m): Tracked<&mut Meter>) -> (res: Result<
        (),
        BuildError,
    >)
        requires
            old(self).inv(),
        ensures
            res is Ok ==> final(self).kept(old(self)),
            res is Ok ==> final(self).prog.ops@.len() > old(self).prog.ops@.len() || final(self).load()
                <= old(self).load() + 2 * weight(old(self).ir, r.child),
            // PW9: its copy loops, or its child's share.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                res is Ok,
                rcost(old(self).ir.nodes@, r.min, r.max, r.child) as int + 2 * dsz(
                    old(self).ir.nodes@,
                    r.child.spec_index() as int,
                ) as int,
            ),
    {
        let child = self.node(r.child)?;
        let possessive = r.greed == ir::Greed::Possessive;
        if matches!(child.kind, NodeKind::Repeat(_)) {
            // A repeat of a repeat: the inner one is its own group.
            return self.repeat_group(r.child, r.min, r.max, possessive, Tracked(m));
        }
        // A repeated backreference, or `\C` in UTF mode, is one op with a
        // quantifier in upstream's code (`OP_REF` + `OP_CRSTAR`,
        // `OP_TYPESTAR` + `OP_ANYBYTE`), so its state fails the match as
        // soon as it is reached, before the states a group would add
        // (#283). `{0}` compiles to nothing.
        if matches!(child.kind, NodeKind::Backref(_))
            || (matches!(child.kind, NodeKind::AnyCodeUnit) && self.utf)
        {
            if r.max != Some(0) {
                self.emit(Op::Unsupported(codes::ERROR_DFA_UITEM))?;
            }
            return Ok(());
        }
        if let Some(Op::Item { item, .. }) = self.simple_peek(r.child)? {
            let max = r.max.unwrap_or(UNBOUNDED);
            if max == 0 {
                return Ok(());
            }
            // Upstream auto-possessifies each copy of a repeated group on
            // its own: in the last copies of the groups around it, the
            // item is possessive where the walk past them says so
            // (#2469).
            let possessive = possessive || self.last_copy(id);
            self.emit(Op::Item { item, min: r.min, max, possessive })?;
            return Ok(());
        }
        // Repeating a DEFINE group changes nothing (upstream ignores it).
        if let NodeKind::Conditional(c) = &child.kind {
            if matches!(c.cond, Condition::Define) && c.no.is_none() {
                return self.push_task(Task::Node(r.child));
            }
        }
        // A call repeated possessively without limit from two on is
        // upstream's `n` calls and a possessive group that may match
        // nothing (`OP_BRAPOSZERO`), not one atomic group (#2072). The
        // VM's program has the same shape (`Compiler::pos_calls`, #2124).
        if matches!(child.kind, NodeKind::Recurse(_)) && possessive && r.max.is_none() && r.min >= 2 {
            return self.pos_calls(r.child, r.min, Tracked(m));
        }
        // Any other call repeated with a minimum, except `{1,}`, is
        // upstream's `min` bare calls, then the rest as a repeated group
        // (#2466): bare calls order the DFA's states as upstream's do.
        if matches!(child.kind, NodeKind::Recurse(_)) && !possessive && r.min >= 1 && !(r.min == 1
            && r.max.is_none()) {
            return self.calls(r.child, r.min, r.max, Tracked(m));
        }
        let mut max = r.max;
        // An assertion repeated without limit is repeated once more than
        // its minimum.
        if matches!(child.kind, NodeKind::Lookaround(_)) && max.is_none() {
            max = Some(r.min.saturating_add(1));
        }
        proof {
            lemma_mul_le(
                reps(r.min, max) as int,
                reps(r.min, r.max) as int,
                6 + lbr(self.ir.nodes@, r.child.spec_index() as int) as int,
            );
        }
        self.repeat_group(r.child, r.min, max, possessive, Tracked(m))
    }

    /// The op of a single-character node, without side effects.
    fn simple_peek(&self, id: NodeId) -> Result<Option<Op>, BuildError>
        requires
            self.inv(),
    {
        let node = self.node(id)?;
        let allany = self.allany_of(id);
        let single = |item: Item| -> (r: Option<Op>)
            ensures
                r == Some(Op::Item { item, min: 1, max: 1, possessive: false }),
            { Some(Op::Item { item, min: 1, max: 1, possessive: false }) };
        Ok(
            match &node.kind {
                NodeKind::Literal(c) => single(Item::Char(*c)),
                NodeKind::CaselessLiteral(_) => single(Item::Caseless(id)),
                // Upstream compiles these to OP_ALLANY in UTF mode (#375).
                NodeKind::Class(_) if allany => single(Item::AllAny),
                NodeKind::Property(_) if allany => single(Item::AllAny),
                NodeKind::Class(_) => single(Item::Class(id)),
                NodeKind::Property(p) => single(Item::Prop(*p)),
                NodeKind::AnyChar => single(Item::AllAny),
                NodeKind::AnyNotNewline => single(Item::Any),
                NodeKind::AnyCodeUnit if !self.utf => single(Item::AllAny),
                NodeKind::AnyNewline => single(Item::AnyNewline),
                NodeKind::ExtendedGrapheme => single(Item::ExtUni),
                _ => None,
            },
        )
    }

    /// Upstream's group replication: `min` copies, then either a repeating
    /// last copy or `max - min` optional ones; possessive repeats as
    /// `Pos` brackets or wrapped in `Once`.
    fn repeat_group(
        &mut self,
        child: NodeId,
        min: u32,
        max: Option<u32>,
        possessive: bool,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: its copy loops.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, rcost(old(self).ir.nodes@, min, max, child) as int),
    {
        let ghost c: int = 6 + lbr(self.ir.nodes@, child.spec_index() as int) as int;
        let ghost n0 = m.n;
        let ghost p0 = self.pot();
        proof {
            lemma_mul_le(1, reps(min, max) as int, c);
            lemma_mul_le(min as int, reps(min, max) as int, c);
        }
        if max == Some(0) {
            // Still compiled, for subroutine calls into it.
            self.copy(child, KetKind::Plain, false, Tracked(m))?;
            return self.push_task(Task::Zero { skip_zero: true });
        }
        if possessive {
            if (min == 0 || min == 1) && max.is_none() {
                return self.pos_copy(child, min == 0);
            }
            return self.pos_group(child, min, max, Tracked(m));
        }
        match max {
            None => {
                // Tasks run last in, first out: the repeating copy,
                // scheduled first, is the last.
                if min == 0 {
                    self.copy(child, KetKind::Repeat, false, Tracked(m))?;
                    self.push_task(Task::Zero { skip_zero: false })?;
                } else {
                    self.copy(child, KetKind::Repeat, false, Tracked(m))?;
                    let mut k: u32 = 1;
                    while k < min
                        invariant
                            self.light(old(self)),
                            self.ir == old(self).ir,
                            1 <= k <= min,
                            m.n + self.pot() <= n0 + p0 + k * c,
                        decreases min - k,
                    {
                        proof {
                            m.n = m.n + 1;
                            lemma_mul_succ(k as int, c);
                            lemma_mul_le(k + 1, min as int, c);
                        }
                        self.copy(child, KetKind::Plain, true, Tracked(m))?;
                        k += 1;
                    }
                    proof {
                        lemma_mul_le(k as int, min as int, c);
                    }
                }
                Ok(())
            },
            Some(max) => {
                proof {
                    lemma_mul_le(2 * max, reps(min, Some(max)) as int, c);
                }
                self.greedy_copies(child, min, max, Tracked(m))
            },
        }
    }

    /// `(?n){min,}+` for `min >= 2`: `min` bare calls, then a possessive
    /// copy that may be empty, as upstream replicates a repeated call
    /// before it wraps the rest in a group (#2072). The calls are emitted
    /// now; the possessive copy is a task, so it comes after them.
    fn pos_calls(&mut self, child: NodeId, min: u32, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
        (),
        BuildError,
    >)
        requires
            old(self).inv(),
            child.spec_index() < old(self).ir.nodes@.len(),
            old(self).ir.nodes@[child.spec_index() as int].kind is Recurse,
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: its copy loop.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, rcost(old(self).ir.nodes@, min, None, child) as int),
    {
        let ghost c: int = 6 + lbr(self.ir.nodes@, child.spec_index() as int) as int;
        let ghost n0 = m.n;
        let ghost p0 = self.pot();
        proof {
            lemma_mul_le(min as int, reps(min, None) as int, c);
            lemma_own(self.ir.nodes@, child.spec_index() as int);
        }
        let mut k: u32 = 0;
        while k < min
            invariant
                self.light(old(self)),
                self.ir == old(self).ir,
                self.ir.nodes@[child.spec_index() as int].kind is Recurse,
                k <= min,
                m.n + self.pot() <= n0 + p0 + k * c,
            decreases min - k,
        {
            proof {
                m.n = m.n + 1;
                lemma_mul_succ(k as int, c);
                lemma_mul_le(k + 1, min as int, c);
            }
            let op = self.simple(child, Tracked(m))?.ok_or_else(internal)?;
            self.emit(op)?;
            k += 1;
        }
        self.pos_copy(child, true)?;
        proof {
            lemma_mul_le(k as int, min as int, c);
        }
        Ok(())
    }

    /// `(?n){min,max}` for `min >= 1`: `min` bare calls, as upstream
    /// replicates a repeated call (`OP_RECURSE`), then, unless `max` is
    /// `min`, the rest (`{0,max-min}` or `{0,}`) as a repeated group
    /// around the call (#2466). The calls are emitted now; the group is
    /// tasks, so it comes after them.
    fn calls(&mut self, child: NodeId, min: u32, max: Option<u32>, Tracked(m): Tracked<&mut Meter>) -> (r:
        Result<(), BuildError>)
        requires
            old(self).inv(),
            min >= 1,
            child.spec_index() < old(self).ir.nodes@.len(),
            old(self).ir.nodes@[child.spec_index() as int].kind is Recurse,
        ensures
            r is Ok ==> final(self).light(old(self)),
            r is Ok ==> final(self).prog.ops@.len() > old(self).prog.ops@.len(),
            // PW9: its copy loop, and the rest's.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, rcost(old(self).ir.nodes@, min, max, child) as int),
    {
        let ghost c: int = 6 + lbr(self.ir.nodes@, child.spec_index() as int) as int;
        let ghost n0 = m.n;
        let ghost p0 = self.pot();
        proof {
            lemma_own(self.ir.nodes@, child.spec_index() as int);
            lemma_mul_le(min as int, reps(min, max) as int, c);
        }
        let mut k: u32 = 0;
        while k < min
            invariant
                self.light(old(self)),
                self.ir == old(self).ir,
                self.ir.nodes@[child.spec_index() as int].kind is Recurse,
                k <= min,
                k > 0 ==> self.prog.ops@.len() > old(self).prog.ops@.len(),
                m.n + self.pot() <= n0 + p0 + k * c,
            decreases min - k,
        {
            proof {
                m.n = m.n + 1;
                lemma_mul_succ(k as int, c);
                lemma_mul_le(k + 1, min as int, c);
            }
            let op = self.simple(child, Tracked(m))?.ok_or_else(internal)?;
            self.emit(op)?;
            k += 1;
        }
        proof {
            lemma_mul_le(k as int, min as int, c);
        }
        let rest = match max {
            Some(x) => {
                if x == min {
                    return Ok(());
                }
                Some(x.checked_sub(min).ok_or_else(internal)?)
            },
            None => None,
        };
        proof {
            lemma_mul_le(min as int + reps(0, rest) as int, reps(min, max) as int, c);
            lemma_mul_le(min as int, min as int, c);
            assert(min as int * c + reps(0, rest) as int * c == (min as int + reps(0, rest) as int) * c)
                by (nonlinear_arith);
        }
        self.repeat_group(child, 0, rest, false, Tracked(m))
    }

    /// A possessive repeat other than `x*+` and `x++`: the whole repeat
    /// inside an atomic group.
    fn pos_group(&mut self, child: NodeId, min: u32, max: Option<u32>, Tracked(m): Tracked<&mut Meter>) -> (r:
        Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: its copy loops.
            final(self).paid(old(self), old(m).n, final(m).n, r is Ok, rcost(old(self).ir.nodes@, min, max, child) as int),
    {
        let ghost c: int = 6 + lbr(self.ir.nodes@, child.spec_index() as int) as int;
        proof {
            lemma_mul_le(min as int, reps(min, max) as int, c);
        }
        let at = self.emit(Op::Bra { kind: BraKind::Once, first: 0, count: 0, ket: 0 })?;
        let ghost mid = *self;
        let open = Open {
            at,
            zero: self.zero.take(),
            ket: KetKind::Plain,
            alts: Vec::new(),
            alt_ops: Vec::new(),
            backs: Vec::new(),
            no: None,
            yes: None,
            upto: self.upto(),
        };
        let ghost s0 = self.open@;
        let ghost o = open;
        push(&mut self.open, open)?;
        proof {
            lemma_opot_push(s0, o);
            lemma_pot(mid);
            lemma_pot(*self);
        }
        self.push_task(Task::Close)?;
        match max {
            None => {
                // x{n,}+: n - 1 copies and a possessive one.
                self.pos_copy(child, false)?;
                let ghost n1 = m.n;
                let ghost p1 = self.pot();
                let mut k: u32 = 1;
                while k < min
                    invariant
                        self.kept(&mid),
                        self.light(old(self)),
                        self.ir == old(self).ir,
                        1 <= k,
                        k <= min || k == 1,
                        m.n + self.pot() <= n1 + p1 + (k - 1) * c,
                    decreases min - k,
                {
                    proof {
                        m.n = m.n + 1;
                        lemma_mul_succ(k - 1, c);
                        lemma_mul_le(k as int, min as int, c);
                    }
                    // Before the possessive copy, which is the last.
                    self.copy(child, KetKind::Plain, true, Tracked(m))?;
                    k += 1;
                }
                proof {
                    lemma_mul_le((k - 1) as int, min as int, c);
                }
            },
            Some(max) => {
                proof {
                    lemma_mul_le(2 * max, reps(min, Some(max)) as int, c);
                }
                self.greedy_copies(child, min, max, Tracked(m))?
            },
        }
        assert(self.prog.ops@.len() >= mid.prog.ops@.len());
        assert(mid.prog.ops@.len() > old(self).prog.ops@.len());
        assert(self.ir == old(self).ir);
        self.push_task(Task::AltStart { index: 0 })
    }

    /// Schedules `min` copies then `max - min` optional ones, each optional
    /// copy nested in the one before as upstream nests them
    /// (`BraZero Bra( x BraZero Bra( x ... BraZero x ) )`), so skipping
    /// one skips the rest. Tasks run last in, first out: everything is
    /// pushed in reverse.
    fn greedy_copies(&mut self, child: NodeId, min: u32, max: u32, Tracked(m): Tracked<&mut Meter>) -> (r:
        Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            // PW9: at most `2 max` rounds, each within `c`.
            final(self).paid(
                old(self),
                old(m).n,
                final(m).n,
                r is Ok,
                2 * max * (6 + lbr(old(self).ir.nodes@, child.spec_index() as int)),
            ),
    {
        let ghost c: int = 6 + lbr(self.ir.nodes@, child.spec_index() as int) as int;
        let ghost n0 = m.n;
        let ghost p0 = self.pot();
        let optional = max.checked_sub(min).ok_or_else(internal)?;
        // PW9: `it` counts the rounds of the three loops, each within `c`.
        let ghost mut it: int = 0;
        let mut k: u32 = 1;
        while k < optional
            invariant
                self.light(old(self)),
                self.ir == old(self).ir,
                1 <= k,
                k <= optional || k == 1,
                it == k - 1,
                m.n + self.pot() <= n0 + p0 + it * c,
            decreases optional - k,
        {
            proof {
                m.n = m.n + 1;
                lemma_mul_succ(it, c);
                it = it + 1;
                lemma_mul_le(it, 2 * max, c);
            }
            self.push_task(Task::Close)?;
            k += 1;
        }
        // Run order for i = optional..1: Zero, OpenWrap (not for the
        // last), copy.
        let mut i: u32 = 0;
        while i < optional
            invariant
                self.light(old(self)),
                self.ir == old(self).ir,
                i <= optional,
                0 <= it <= optional + i,
                m.n + self.pot() <= n0 + p0 + it * c,
            decreases optional - i,
        {
            proof {
                m.n = m.n + 1;
                lemma_mul_succ(it, c);
                it = it + 1;
                lemma_mul_le(it, 2 * max, c);
            }
            i += 1;
            // The first copy scheduled runs last: the innermost optional
            // copy, the last one (#2469).
            self.copy(child, KetKind::Plain, i != 1, Tracked(m))?;
            if i != 1 {
                self.push_task(Task::OpenWrap)?;
            }
            self.push_task(Task::Zero { skip_zero: false })?;
        }
        let mut k: u32 = 0;
        while k < min
            invariant
                self.light(old(self)),
                self.ir == old(self).ir,
                k <= min,
                0 <= it <= 2 * optional + k,
                m.n + self.pot() <= n0 + p0 + it * c,
            decreases min - k,
        {
            proof {
                m.n = m.n + 1;
                lemma_mul_succ(it, c);
                it = it + 1;
                lemma_mul_le(it, 2 * max, c);
            }
            // Without optional copies, the first one scheduled is last.
            self.copy(child, KetKind::Plain, optional != 0 || k != 0, Tracked(m))?;
            k += 1;
        }
        proof {
            lemma_mul_le(it, 2 * max, c);
        }
        Ok(())
    }

    /// One possessively repeated copy (`OP_BRAPOS`), optional when `zero`.
    fn pos_copy(&mut self, child: NodeId, zero: bool) -> (r: Result<(), BuildError>)
        requires
            old(self).inv(),
        ensures
            r is Ok ==> final(self).light(old(self)),
            r is Ok ==> final(self).pot() == old(self).pot() + 1,
            r is Err ==> final(self).pot() == old(self).pot(),
    {
        let body = match &self.node(child)?.kind {
            NodeKind::Group(c) => (Body::Node(*c), None),
            NodeKind::Capture { group, child: c } => (Body::Node(*c), Some(*group)),
            // A possessive atomic group is a plain group (upstream).
            NodeKind::Atomic(c) => (Body::Node(*c), None),
            NodeKind::Empty => (Body::Empty, None),
            _ => (Body::Node(child), None),
        };
        self.group(BraKind::Pos { zero }, body.0, body.1, KetKind::Plain, 0, false)
    }
}

/// Compiles `ir` (design 4.5). The facts' `match_empty` and `anchored`
/// are left for the caller, which has the study's. Errors are
/// `PCRE2_ERROR_NOMEMORY` (memory, or more than [`MAX_OPS`] ops) and
/// `PCRE2_ERROR_INTERNAL`. `copies` gives the repeats that are
/// possessive in the last copies of repeated groups
/// (`dfa::copy_levels`, #2469).
pub(crate) fn build<U: CodeUnit>(ir: &Ir, copies: &Copies) -> Result<(Prog<U>, Facts), BuildError>
    requires
        ir.wf(),
{
    // PW9 (verus/theorems/PW9.md): the build's steps, ghost, within
    // `work::build_bound(ir)` at every exit.
    let tracked mut m = Meter { n: 0 };
    let r = build_counted(ir, copies, true, Tracked(&mut m));
    proof {
        assert(m.n <= build_bound(ir));
        // In the arena's length (#1168), for an arena in which no node
        // has two parents, as lowering's is.
        if cg_pcre2_syntax::ir::tree(ir.nodes@) {
            lemma_build_len(ir);
            assert(m.n <= build_len_bound(ir));
        }
    }
    r
}

/// [`build`] walking every item of a sequence, those that compile to
/// nothing too, as the builder did before #1419: the tests' oracle that
/// skipping them changes no program.
#[cfg(test)]
pub(crate) fn build_all<U: CodeUnit>(ir: &Ir, copies: &Copies) -> Result<(Prog<U>, Facts), BuildError>
    requires
        ir.wf(),
{
    let tracked mut m = Meter { n: 0 };
    build_counted(ir, copies, false, Tracked(&mut m))
}

/// [`build`], counting its steps on `m` (PW9); `skip` as [`tables`].
fn build_counted<U: CodeUnit>(ir: &Ir, copies: &Copies, skip: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    (Prog<U>, Facts),
    BuildError,
>)
    requires
        ir.wf(),
    ensures
        final(m).n <= old(m).n + build_bound(ir),
{
    let compile = ir.options.compile;
    let utf = compile & UTF != 0;
    let t = tables(ir, utf, skip, Tracked(m))?;
    let mut c = Compiler {
        ir,
        prog: Prog {
            ops: Vec::new(),
            alts: Vec::new(),
            callouts: Vec::new(),
            groups: Vec::new(),
            end: 0,
        },
        tasks: Vec::new(),
        open: Vec::new(),
        zero: None,
        utf,
        calls: Vec::new(),
        tab: t,
        copies,
    };
    let groups = match usize::try_from(ir.captures) {
        Ok(n) => n.checked_add(1),
        Err(_) => None,
    }.ok_or_else(internal)?;
    c.prog.groups = filled(groups, u32::MAX)?;
    // PW9: every op the program may take carries `a`; the potential
    // starts at `a MAX_OPS`, and `b` bounds the steps and the potential
    // together from here.
    let ghost a = acost(ir);
    let ghost b = m.n + 1 + a * (MAX_OPS as nat);
    proof {
        lemma_ops_pot_start(a);
        assert(opot(c.open@) == 0);
        assert(phi(ir, c.tasks@) == 0);
        lemma_pot(c);
        m.n = m.n + 1;
    }
    c.task(
        Task::Group {
            kind: BraKind::Plain,
            body: Body::Node(ir.root),
            group: Some(0),
            ket: KetKind::Plain,
            look: None,
            height: 0,
            nonlast: false,
        },
        Tracked(m),
    )?;
    // Each task emits an op (at most `MAX_OPS` of them), or lowers the
    // weight of the tasks left.
    loop
        invariant
            c.inv(),
            c.ir == ir,
            m.n + c.pot() <= b,
        decreases MAX_OPS - c.prog.ops@.len(), c.load(),
    {
        let ghost s0 = c.tasks@;
        let ghost n0 = c.prog.ops@.len();
        let ghost c0 = c;
        let popped = c.tasks.pop();
        proof {
            lemma_pot(c0);
            lemma_pot(c);
        }
        let Some(t) = popped else {
            break;
        };
        proof {
            assert(s0.drop_last() =~= c.tasks@);
            // PW9: the round, paid by the task's share.
            m.n = m.n + 1;
        }
        c.task(t, Tracked(m))?;
    }
    // PW9: the round that found the stack empty.
    proof {
        m.n = m.n + 1;
        lemma_pot(c);
    }
    if !c.open.is_empty() || c.zero.is_some() {
        return Err(internal());
    }
    let Some(Op::Ket { .. }) = c.prog.ops.last() else {
        return Err(internal());
    };
    c.prog.end = u32::try_from(c.prog.ops.len() - 1).map_err(|_| internal())?;
    // Every called group was compiled at least once.
    let ghost n1 = m.n;
    let mut k: usize = 0;
    while k < c.calls.len()
        invariant
            k <= c.calls@.len(),
            m.n == n1 + k,
            n1 + c.calls@.len() <= b + 1,
        decreases c.calls.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let group = c.calls[k];
        let g = usize::try_from(group).map_err(|_| internal())?;
        if c.prog.groups.get(g).is_none_or(|at: &u32| *at == u32::MAX) {
            return Err(internal());
        }
        k += 1;
    }
    let facts = Facts { max_lookbehind: max_lookbehind(ir, Tracked(m)), ..Facts::default() };
    Ok((c.prog, facts))
}

/// The longest lookbehind as upstream's `PCRE2_INFO_MAXLOOKBEHIND`
/// computes it: the longest lookbehind branch, and at least 1 if `\b`,
/// `\B` or `\A` appears.
fn max_lookbehind(ir: &Ir, Tracked(m): Tracked<&mut Meter>) -> (r: u32)
    ensures
        // PW9: one step per node and per lookbehind branch.
        final(m).n <= old(m).n + lb_work(ir.nodes@, ir.nodes@.len() as int),
{
    let ghost n0 = m.n;
    let mut max = 0u32;
    let mut has_b = false;
    let mut i: usize = 0;
    while i < ir.nodes.len()
        invariant
            i <= ir.nodes@.len(),
            m.n <= n0 + lb_work(ir.nodes@, i as int),
        decreases ir.nodes.len() - i,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost n2 = m.n;
        match &ir.nodes[i].kind {
            NodeKind::Lookaround(l) if l.direction == LookDirection::Behind => {
                let mut k: usize = 0;
                while k < l.branches.len()
                    invariant
                        k <= l.branches@.len(),
                        m.n == n2 + k,
                    decreases l.branches.len() - k,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    if l.branches[k].max > max {
                        max = l.branches[k].max;
                    }
                    k += 1;
                }
            },
            NodeKind::Assertion(Anchor::WordBoundary { .. }) => {
                has_b = true;
            },
            NodeKind::Assertion(Anchor::SubjectStart) => {
                has_b = true;
            },
            _ => {},
        }
        i += 1;
    }
    if has_b && max == 0 {
        1
    } else {
        max
    }
}

/// Whether the pattern-level options make `$` end-only, which upstream's
/// DFA applies to multiline `$` as well.
pub(crate) fn dollar_endonly(ir: &Ir) -> bool {
    ir.options.compile & DOLLAR_ENDONLY != 0
}

} // verus!
