//! `pcre2_dfa_match`: the alternative matcher that finds every match at
//! the first start position where there is one, longest first (design 4.5).
//!
//! It is an NFA simulation over the IR, as upstream's is over its compiled
//! code. [`DfaPattern::new`] parses and lowers the pattern again (with the
//! analysis passes that change matching, such as auto-possessification)
//! and compiles it to the bracket layout upstream's DFA walks
//! ([`prog`]); [`DfaPattern::dfa_match`] runs upstream's
//! `pcre2_dfa_match` over it: the argument checks, the UTF check, the
//! start-position loop and the ovector, with [`exec`] as
//! `internal_dfa_match`. [`dfa_match`] does both for a [`Regex`].
//!
//! The caller's workspace holds the matcher's states in upstream's layout,
//! so `PCRE2_DFA_RESTART` continues a partial match from it; a restart
//! with a workspace that does not hold valid states is
//! `PCRE2_ERROR_DFA_BADRESTART`, never undefined behaviour. Nested matches
//! (assertions, atomic groups, recursion) run on an explicit frame stack,
//! charged to the match, depth and heap limits as upstream charges them.
//!
//! Before each attempt the start-of-match optimizations run as upstream's
//! `pcre2_dfa_match` runs them, with the VM driver's code
//! ([`crate::driver::StartScan`]) over the study's facts: first code unit,
//! start bitmap, start of line, required code unit and minimum length.
//! They are off with `PCRE2_DFA_RESTART`, and the facts are empty under
//! `PCRE2_NO_START_OPTIMIZE` and `(*NO_START_OPT)`. Callout traces and
//! `match_limit` counts observe them.
//!
//! After them, [`dfa_match`] asks the code object's literal prefilter
//! ([`Prefilter`], #187, #347) under the VM driver's conditions (design 4.3
//! "Driver"): the 8-bit library, a pattern without callout points or
//! verbs, and (the DFA's own) without a recursion or an item the DFA
//! cannot run, whose errors an attempt raises, not partial, not anchored (`PCRE2_DFA_RESTART` included), no
//! `PCRE2_FIRSTLINE`, no match, depth or heap limit below the build's
//! default, and a workspace of at least [`PREFILTER_WORKSPACE`] `int`s, so
//! that a full workspace (`PCRE2_ERROR_DFA_WSSIZE`) at a position it skips
//! counts as a limit does (ABI-004). It moves the start position as the
//! driver does (`Search::restart`): past continuation units, and to the CR
//! of a CRLF whose LF it found, failing there without an attempt. Where a
//! first code unit, a start bitmap or the start of a line picks the
//! positions, it starts after the first failed attempt. So the attempts
//! made are those made without it, less the ones it proved fail.
//!
//! [`dfa_match`] builds the [`DfaPattern`] once per [`Regex`], on its first
//! DFA match, and keeps it (or the build error) in the `Regex`
//! ([`Regex::dfa_cache`]); later matches, from any thread, reuse it.
//!
//! Everything that reads the pattern or the subject is generic over the
//! code unit (design 4.9): `DfaPattern<U>` and `dfa_match` on a
//! `Regex<U>` serve the 8-, 16- and 32-bit libraries.

// Facts from before a loop hold inside it.
#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
// Verus does not take `if let` chains, so nested `if`s stand in for them.
#![allow(clippy::collapsible_if)]

mod chars;
mod exec;
mod prog;
#[cfg(test)]
mod tests;
mod work;

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ast::Ast;
use cg_pcre2_syntax::ir::{self, Ir, LowerOptions, NodeKind};
use cg_pcre2_syntax::parse::{self, ParseOptions};
use std::collections::TryReserveError;
use vstd::prelude::*;

use crate::budget;
use crate::codes;
use crate::driver::{PatternFacts, Start, StartOpt, StartScan};
use crate::options::{
    ANCHORED, CG_PCRE2_EXTRA_NO_LINEAR, COPY_MATCHED_SUBJECT, CompileOptions, ENDANCHORED,
    FIRSTLINE, Info, MATCH_INVALID_UTF, MatchOptions, NO_AUTO_POSSESS, NO_UTF_CHECK, NOTBOL,
    NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, OPTIM_AUTO_POSSESS, PARTIAL_HARD, PARTIAL_SOFT, UCP, UNSET,
    USE_OFFSET_LIMIT, UTF,
};
use crate::prefilter::{self, Prefilter};
use crate::regex::{CompileError, MatchError, MatchStatus, Regex};
use crate::tables::Tables;
use crate::vm::{CodeUnit, Newline};

use chars::{CR, LF, Text};
use exec::{Bufs, Ctx, Frame, NESTED_WS, Yield};
use prog::{BraKind, CondKind, Facts, Op, Prog};

verus! {

/// `PCRE2_DFA_RESTART`: continue a partial match from the workspace.
pub const DFA_RESTART: u32 = 0x0000_0040;
/// `PCRE2_DFA_SHORTEST`: stop at the first (shortest) match.
pub const DFA_SHORTEST: u32 = 0x0000_0080;

/// Upstream's `PUBLIC_DFA_MATCH_OPTIONS`: the options `pcre2_dfa_match`
/// accepts.
pub const PUBLIC_DFA_MATCH_OPTIONS: u32 = ANCHORED
    | ENDANCHORED
    | NOTBOL
    | NOTEOL
    | NOTEMPTY
    | NOTEMPTY_ATSTART
    | NO_UTF_CHECK
    | PARTIAL_HARD
    | PARTIAL_SOFT
    | DFA_SHORTEST
    | DFA_RESTART
    | COPY_MATCHED_SUBJECT;

/// The smallest workspace `pcre2_dfa_match` accepts, in `int`s.
pub const MIN_WORKSPACE: usize = 20;

/// The smallest workspace, in `int`s, with which the literal prefilter
/// skips start positions: pcre2test's (`DFA_WS_DIMENSION`), the size
/// upstream's tests and examples use. A smaller one is a limit the caller
/// chose, as a lowered match limit is.
pub const PREFILTER_WORKSPACE: usize = 1000;

/// What a DFA callout function sees (the fields upstream's DFA fills in a
/// `pcre2_callout_block`; it has no captures and no marks), for a pattern
/// in code units `U`.
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub struct DfaCalloutBlock<'a, U = u8> {
    /// The callout number: `(?Cn)`, 0 for a string callout, 255 for an
    /// automatic one.
    pub number: u32,
    /// The string of a string callout, in the pattern's code units.
    pub string: Option<&'a [U]>,
    /// The offset of the string's first character in the pattern.
    pub string_offset: usize,
    /// Where the current (nested) match started.
    pub start_match: usize,
    /// The current subject position.
    pub current_position: usize,
    /// The offset in the pattern just after the callout.
    pub pattern_position: usize,
    /// The length of the next pattern item.
    pub next_item_length: usize,
    /// The ovector of the current (nested) match, as upstream passes it.
    pub offsets: &'a [usize],
}

impl<U> Clone for DfaCalloutBlock<'_, U> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<U> Copy for DfaCalloutBlock<'_, U> {}

/// A callout function for DFA matching: 0 continues, above 0 fails this
/// path, below 0 ends the (nested) match with that code.
pub trait DfaCallout<U = u8> {
    /// Called at each callout point a state reaches.
    fn callout(&mut self, block: &DfaCalloutBlock<'_, U>) -> i32;
}

} // verus!

impl<U, F: FnMut(&DfaCalloutBlock<'_, U>) -> i32> DfaCallout<U> for F {
    fn callout(&mut self, block: &DfaCalloutBlock<'_, U>) -> i32 {
        self(block)
    }
}

verus! {

/// The result of a DFA match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DfaOutcome {
    /// How it ended. On [`MatchStatus::Partial`] ovector pair 0 holds the
    /// partial match's start and the subject's end.
    pub status: MatchStatus,
    /// On a match, the number of matches stored in the ovector, longest
    /// first, or 0 when there were more than fit (the longest that fit are
    /// stored): `pcre2_dfa_match`'s return value.
    pub count: u32,
    /// Where the matching attempt started (`pcre2_get_startchar`).
    pub startchar: usize,
    /// The leftmost code unit inspected.
    pub leftchar: usize,
    /// One past the rightmost code unit inspected.
    pub rightchar: usize,
}

/// A pattern compiled for DFA matching, for subjects in code units `U`
/// (design 4.9).
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub struct DfaPattern<U: CodeUnit = u8> {
    ir: Ir,
    prog: Prog<U>,
    facts: Facts,
    tables: Tables,
    /// The start-of-match optimizations' facts (empty when they are off).
    start_opt: StartOpt<U>,
    /// No attempt can fail with an error of its own ([`errs_in_attempt`]),
    /// so the literal prefilter may skip attempts.
    quiet: bool,
    /// The last copies' auto-possessification `prog` was built with
    /// ([`copy_levels`]), which the tests' rebuilds take too.
    #[cfg_attr(not(test), allow(dead_code))]
    copies: prog::Copies,
}

/// Whether an attempt of `prog` can end with an error other than a limit
/// or a full workspace: it has an item, group or condition the DFA cannot
/// run (`PCRE2_ERROR_DFA_UITEM`, `PCRE2_ERROR_DFA_UCOND`, raised when an
/// attempt reaches it), or a recursion (`PCRE2_ERROR_DFA_RECURSE`,
/// `PCRE2_ERROR_RECURSELOOP`). The literal facts treat these as any
/// string, so skipping an attempt with the prefilter could hide the error.
fn errs_in_attempt<U>(prog: &Prog<U>) -> bool {
    let mut k: usize = 0;
    while k < prog.ops.len()
        decreases prog.ops@.len() - k,
    {
        if matches!(
            prog.ops[k],
            Op::Unsupported(_) | Op::Recurse { .. } | Op::Bra { kind: BraKind::Unsupported(_), .. }
                | Op::Cond { cond: CondKind::Unsupported(_), .. }
        ) {
            return true;
        }
        k += 1;
    }
    false
}

/// A DFA build failure as a compile error: memory (or too many ops) is
/// `ERROR_HEAP_FAILED`, anything else an internal error.
fn compile_error(code: i32) -> (r: CompileError)
    ensures
        r.offset == 0,
{
    let code = if code == codes::ERROR_NOMEMORY {
        codes::ERROR_HEAP_FAILED
    } else {
        codes::ERROR_INTERNAL_BAD_CODE
    };
    CompileError { code, offset: 0 }
}

} // verus!

verus! {

/// Whether `r`, a repeat in `ir`, is a group repeated at most `max >= 2`
/// times, which the program writes out as copies (`prog::Compiler::repeat`):
/// its child is a group, an alternation, a capture, an atomic group, a
/// sequence or a repeat. A lookaround's and a conditional's copies are
/// left out, as the program does not mark them (`prog::Compiler::copy`).
fn copied(ir: &Ir, r: &ir::Repeat) -> bool {
    let bounded = match r.max {
        Some(x) => x >= 2,
        None => false,
    };
    bounded && match ir.get(r.child) {
        Some(n) => matches!(
            n.kind,
            NodeKind::Group(_) | NodeKind::Alternation(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_)
                | NodeKind::Concat(_) | NodeKind::Repeat(_)
        ),
        None => false,
    }
}

/// Whether `ir` has a repeat [`copied`] says is copied.
fn has_copies(ir: &Ir) -> bool {
    let mut k: usize = 0;
    while k < ir.nodes.len()
        decreases ir.nodes@.len() - k,
    {
        if let Some(ir::Node { kind: NodeKind::Repeat(r), .. }) = ir.nodes.get(k) {
            if copied(ir, r) {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// `b` is `a` but for a repeat's counts and greed (#2469).
spec fn shaped(a: ir::Node, b: ir::Node) -> bool {
    &&& b.options == a.options
    &&& (b.kind is Repeat) == (a.kind is Repeat)
    &&& a.kind is Repeat ==> b.kind->Repeat_0.child == a.kind->Repeat_0.child
    &&& !(a.kind is Repeat) ==> b == a
}

/// What [`last_copies`] keeps of node `a`: a repeat's span and fields.
spec fn kept(a: ir::Node) -> Option<(cg_pcre2_syntax::ast::Span, ir::Repeat)> {
    match a.kind {
        NodeKind::Repeat(r) => Some((a.span, r)),
        _ => None,
    }
}

/// The largest of `up` over `items`, each below `k`.
fn items_max(up: &[u32], items: &[ir::NodeId], Ghost(k): Ghost<int>) -> u32
    requires
        k <= up@.len(),
        forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
{
    let mut m: u32 = 0;
    let mut i: usize = 0;
    while i < items.len()
        invariant
            k <= up@.len(),
            forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
        decreases items@.len() - i,
    {
        let v = up[items[i].index()];
        if v > m {
            m = v;
        }
        i += 1;
    }
    m
}

/// The largest of `up` over the children `kind` names (`ir::kids`), each
/// below `k`.
fn kids_max(up: &[u32], kind: &NodeKind, Ghost(k): Ghost<int>) -> u32
    requires
        k <= up@.len(),
        cg_pcre2_syntax::ir::children_below(kind, k),
{
    match kind {
        NodeKind::Concat(items) => items_max(up, items.as_slice(), Ghost(k)),
        NodeKind::Alternation(items) => items_max(up, items.as_slice(), Ghost(k)),
        NodeKind::Group(child) => up[child.index()],
        NodeKind::Atomic(child) => up[child.index()],
        NodeKind::Capture { child, .. } => up[child.index()],
        NodeKind::ScanSubstring { child, .. } => up[child.index()],
        NodeKind::ScriptRun { child, .. } => up[child.index()],
        NodeKind::Lookaround(l) => up[l.child.index()],
        NodeKind::Repeat(r) => up[r.child.index()],
        NodeKind::Conditional(c) => {
            let mut m = up[c.yes.index()];
            if let Some(no) = c.no {
                if up[no.index()] > m {
                    m = up[no.index()];
                }
            }
            if let ir::Condition::Assertion { callout, assertion } = &c.cond {
                if up[assertion.index()] > m {
                    m = up[assertion.index()];
                }
                if let Some(id) = callout {
                    if up[id.index()] > m {
                        m = up[id.index()];
                    }
                }
            }
            m
        },
        _ => 0,
    }
}

/// What [`copy_levels`] needs of the arena's [`copied`] repeats: `up[k]`,
/// how many copied repeats are nested on the deepest path down from node
/// `k`, `k` included, so that a copied repeat's is above every copied
/// repeat's inside it; `height[c]`, the `up` of the copied repeat whose
/// child is `c` (0 for a node that is no copied repeat's child); and the
/// largest `up`.
fn heights(ir: &Ir) -> (r: Result<(Vec<u32>, Vec<u32>, u32), CompileError>)
    requires
        ir.wf(),
    ensures
        r matches Ok((up, height, _)) ==> up@.len() == ir.nodes@.len() && height@.len() == ir.nodes@.len(),
{
    let n = ir.nodes.len();
    let heap = CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 };
    let mut up: Vec<u32> = Vec::new();
    let mut height: Vec<u32> = Vec::new();
    if budget::try_reserve(&mut up, n).is_err() || budget::resize_with(&mut height, n, 0u32).is_err() {
        return Err(heap);
    }
    let mut top: u32 = 0;
    // Children come before their parents (`Ir::wf`).
    let mut k: usize = 0;
    while k < n
        invariant
            ir.wf(),
            n == ir.nodes@.len(),
            k <= n,
            up@.len() == k,
            budget::spec_capacity(&up) >= n,
            height@.len() == n,
        decreases n - k,
    {
        let node = &ir.nodes[k];
        assert(cg_pcre2_syntax::ir::children_below(&ir.nodes@[k as int].kind, k as int));
        let mut h = kids_max(up.as_slice(), &node.kind, Ghost(k as int));
        if let NodeKind::Repeat(r) = &node.kind {
            if copied(ir, r) {
                h = h.saturating_add(1);
                if let Some(slot) = height.get_mut(r.child.index()) {
                    *slot = h;
                }
                if h > top {
                    top = h;
                }
            }
        }
        budget::push_within(&mut up, h);
        k += 1;
    }
    Ok((up, height, top))
}

/// Each repeat's span and fields ([`kept`]).
fn save(ir: &Ir) -> (r: Result<Vec<Option<(cg_pcre2_syntax::ast::Span, ir::Repeat)>>, CompileError>)
    ensures
        r matches Ok(s) ==> s@.len() == ir.nodes@.len() && forall|j: int|
            0 <= j < ir.nodes@.len() ==> #[trigger] s@[j] == kept(ir.nodes@[j]),
{
    let n = ir.nodes.len();
    let mut saved: Vec<Option<(cg_pcre2_syntax::ast::Span, ir::Repeat)>> = Vec::new();
    if budget::try_reserve(&mut saved, n).is_err() {
        return Err(CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 });
    }
    let mut k: usize = 0;
    while k < n
        invariant
            n == ir.nodes@.len(),
            k <= n,
            saved@.len() == k,
            budget::spec_capacity(&saved) >= n,
            forall|j: int| 0 <= j < k ==> #[trigger] saved@[j] == kept(ir.nodes@[j]),
        decreases n - k,
    {
        let node = &ir.nodes[k];
        let s = match &node.kind {
            NodeKind::Repeat(r) => Some((node.span, *r)),
            _ => None,
        };
        budget::push_within(&mut saved, s);
        k += 1;
    }
    Ok(saved)
}

/// Cuts each [`copied`] repeat whose `up` is at most `d` to one copy
/// (`{min(n, 1),1}`).
fn cut(ir: &mut Ir, up: &[u32], d: u32)
    requires
        old(ir).wf(),
        up@.len() == old(ir).nodes@.len(),
    ensures
        final(ir).wf(),
        final(ir).nodes@.len() == old(ir).nodes@.len(),
        final(ir).root == old(ir).root,
        final(ir).options == old(ir).options,
        forall|j: int| 0 <= j < old(ir).nodes@.len() ==> shaped(old(ir).nodes@[j], #[trigger] final(ir).nodes@[j]),
{
    let n = ir.nodes.len();
    let ghost n0 = ir.nodes@;
    let ghost root0 = ir.root;
    let ghost opts0 = ir.options;
    let mut k: usize = 0;
    while k < n
        invariant
            ir.wf(),
            n == n0.len(),
            up@.len() == n,
            ir.nodes@.len() == n,
            ir.root == root0,
            ir.options == opts0,
            k <= n,
            forall|j: int| 0 <= j < n ==> shaped(n0[j], #[trigger] ir.nodes@[j]),
            forall|j: int| k <= j < n ==> #[trigger] ir.nodes@[j] == n0[j],
        decreases n - k,
    {
        let ghost b = ir.nodes@;
        let c = match ir.nodes.get(k) {
            Some(ir::Node { kind: NodeKind::Repeat(r), .. }) => up[k] <= d && copied(ir, r),
            _ => false,
        };
        if c {
            if let Some(node) = ir.nodes.get_mut(k) {
                if let NodeKind::Repeat(x) = &mut node.kind {
                    if x.min > 1 {
                        x.min = 1;
                    }
                    x.max = Some(1);
                }
            }
        }
        proof {
            assert forall|j: int| 0 <= j < n && j != k implies #[trigger] ir.nodes@[j] == b[j] by {}
        }
        k += 1;
    }
}

/// Puts back each repeat [`cut`] or auto-possessification changed, from
/// `saved`, and sets `level[k]` to `d` where it is 0 and repeat `k` is
/// possessive now but was not.
fn restore(
    ir: &mut Ir,
    saved: &[Option<(cg_pcre2_syntax::ast::Span, ir::Repeat)>],
    level: &mut [u32],
    d: u32,
    Ghost(n0): Ghost<Seq<ir::Node>>,
)
    requires
        old(ir).nodes@.len() == n0.len(),
        saved@.len() == n0.len(),
        old(level)@.len() == n0.len(),
        forall|j: int| 0 <= j < n0.len() ==> #[trigger] saved@[j] == kept(n0[j]),
        forall|j: int| 0 <= j < n0.len() ==> shaped(n0[j], #[trigger] old(ir).nodes@[j]),
    ensures
        final(ir).nodes@ == n0,
        final(ir).root == old(ir).root,
        final(ir).options == old(ir).options,
        final(level)@.len() == n0.len(),
{
    let n = ir.nodes.len();
    let ghost n1 = ir.nodes@;
    let ghost root0 = ir.root;
    let ghost opts0 = ir.options;
    let mut k: usize = 0;
    while k < n
        invariant
            n == n0.len(),
            n1.len() == n,
            ir.nodes@.len() == n,
            ir.root == root0,
            ir.options == opts0,
            k <= n,
            level@.len() == n,
            saved@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] saved@[j] == kept(n0[j]),
            forall|j: int| 0 <= j < n ==> shaped(n0[j], #[trigger] n1[j]),
            forall|j: int| 0 <= j < k ==> #[trigger] ir.nodes@[j] == n0[j],
            forall|j: int| k <= j < n ==> #[trigger] ir.nodes@[j] == n1[j],
        decreases n - k,
    {
        let ghost b = ir.nodes@;
        if let Some((span, r0)) = saved[k] {
            let now = match ir.nodes.get(k) {
                Some(ir::Node { kind: NodeKind::Repeat(r), .. }) => r.greed == ir::Greed::Possessive,
                _ => false,
            };
            if let Some(node) = ir.nodes.get_mut(k) {
                node.span = span;
                node.kind = NodeKind::Repeat(r0);
            }
            if now && r0.greed != ir::Greed::Possessive {
                if let Some(slot) = level.get_mut(k) {
                    if *slot == 0 {
                        *slot = d;
                    }
                }
            }
        }
        proof {
            assert(ir.nodes@[k as int] == n0[k as int]);
            assert forall|j: int| 0 <= j < n && j != k implies #[trigger] ir.nodes@[j] == b[j] by {}
        }
        k += 1;
    }
    proof {
        assert(ir.nodes@ =~= n0);
    }
}

/// The most heights [`copy_levels`] runs. Each copied repeat writes out
/// at least two copies of its child, so a nest of 21 copied repeats,
/// each compiled, writes out at least 2^21 copies of its deepest group,
/// each an op at least, beyond [`prog::MAX_OPS`] (2^20).
pub(crate) const LEVELS_MAX: u32 = 21;

/// Auto-possessification of the last copies of repeated groups (#2469).
///
/// Upstream copies a group repeated a bounded number of times before it
/// auto-possessifies (pcre2_compile.c), so each copy is judged on its
/// own, and in the last copy the walk past the copy's end goes only past
/// the repeat. The arena has one node for all copies, which
/// `analysis::possess` makes possessive only where every copy would be
/// (the walk goes to the next copy too). Cut to one copy, a repeat's
/// walk goes only past it (`close_next`), as from its last copy.
///
/// So for each `d` from 1 to the largest `up` ([`heights`]), the
/// [`copied`] repeats whose `up` is at most `d` are cut to one copy and
/// auto-possessification runs again: `level[k]` is the first `d` at which
/// repeat `k` becomes possessive (0 for none). An item in the last copies
/// of the innermost groups around it, up to a group of `up` `h` (and in
/// a copy other than the last of the next one out, whose `up` is above
/// `h`), is possessive where `level` is from 1 to `h`: the cut groups
/// around it are exactly those, and how far a cut group the walk only
/// enters from before it is repeated does not change what the walk
/// meets (`prog::Compiler::copy_level`). Empty when no repeat is copied
/// or auto-possessification is off; the arena is left as it was.
///
/// Each height costs two scans of the arena and a pass, so at most
/// [`LEVELS_MAX`] heights are run, whatever the nesting limit: the work
/// is at most that many passes over the arena, before `prog::build`
/// checks [`prog::MAX_OPS`]. A verdict that needs a higher cut is not
/// computed, and its item keeps the every-copy rule (ABI-029).
fn copy_levels(ir: &mut Ir, options: &CompileOptions, width: Width) -> (r: Result<prog::Copies, CompileError>)
    requires
        old(ir).wf(),
    ensures
        r is Ok ==> final(ir).nodes@ == old(ir).nodes@,
        r is Ok ==> final(ir).root == old(ir).root,
        r is Ok ==> final(ir).options == old(ir).options,
{
    // With auto-possessification off (as `possess::run_width` tests it)
    // no repeat becomes possessive at any height.
    let off = options.options & NO_AUTO_POSSESS != 0 || ir.options.compile & NO_AUTO_POSSESS != 0
        || options.optimization_flags & OPTIM_AUTO_POSSESS == 0;
    if off || !has_copies(ir) {
        return Ok(prog::Copies { level: Vec::new(), height: Vec::new() });
    }
    let n = ir.nodes.len();
    let ghost n0 = ir.nodes@;
    let ghost root0 = ir.root;
    let ghost opts0 = ir.options;
    let (up, height, top) = heights(ir)?;
    let top = if top > LEVELS_MAX {
        LEVELS_MAX
    } else {
        top
    };
    let saved = save(ir)?;
    let mut level: Vec<u32> = Vec::new();
    if budget::resize_with(&mut level, n, 0u32).is_err() {
        return Err(CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 });
    }
    let mut d: u32 = 0;
    while d < top
        invariant
            ir.wf(),
            ir.nodes@ == n0,
            ir.root == root0,
            ir.options == opts0,
            n == n0.len(),
            up@.len() == n,
            level@.len() == n,
            saved@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] saved@[j] == kept(n0[j]),
        decreases top - d,
    {
        d += 1;
        cut(ir, up.as_slice(), d);
        let ghost cut_ir = *ir;
        crate::analysis::possess::run_width(ir, options, width)?;
        proof {
            assert forall|j: int| 0 <= j < n implies shaped(n0[j], #[trigger] ir.nodes@[j]) by {
                assert(shaped(n0[j], cut_ir.nodes@[j]));
            }
        }
        restore(ir, saved.as_slice(), level.as_mut_slice(), d, Ghost(n0));
    }
    Ok(prog::Copies { level, height })
}

/// [`DfaPattern::new`]'s compile once the pattern is parsed: lowering
/// (which ensures the arena is well formed, as the passes and the
/// compiler require), the `\C` rule, the analysis passes and the
/// program, with the study's anchoring and empty-match facts. Lowering
/// reads `text` for error offsets.
fn lower_and_build<U: CodeUnit>(
    ast: Ast,
    text: &[u8],
    tables: Option<&[u8]>,
    options: &CompileOptions,
) -> Result<(Ir, Info, Prog<U>, Facts, prog::Copies), CompileError> {
    let lower_options = LowerOptions {
        pattern: text,
        newline: options.newline,
        bsr: options.bsr,
        max_varlookbehind: options.max_varlookbehind,
        width: U::WIDTH,
    };
    // The block drops `ast` once it is lowered, as `drop(ast)` did.
    let lowered = {
        #[allow(clippy::redundant_locals)]
        let ast = ast;
        ir::lower_with_tables(&ast, &lower_options, tables)
    };
    let mut ir = match lowered {
        Ok(ir) => ir,
        Err(e) => return Err(CompileError { code: e.code, offset: e.offset }),
    };
    // Outside UTF mode, and in the 32-bit library always, upstream
    // compiles `\C` to `OP_ALLANY`, as it compiles `.` with DOTALL, so
    // auto-possessification treats the two alike: `\C?` at the end is
    // `AllAny?+`, one match (#334). (A `for node in &mut ir.nodes` loop.)
    if ir.options.compile & UTF == 0 || U::WIDTH == Width::W32 {
        let mut k: usize = 0;
        while k < ir.nodes.len()
            invariant
                ir.wf(),
                // A leaf for a leaf: no link changes (#1168).
                cg_pcre2_syntax::ir::tree(ir.nodes@),
            decreases ir.nodes@.len() - k,
        {
            let ghost n0 = ir.nodes@;
            if let Some(node) = ir.nodes.get_mut(k) {
                if matches!(node.kind, NodeKind::AnyCodeUnit) {
                    node.kind = NodeKind::AnyChar;
                }
            }
            proof {
                assert forall|j: int| 0 <= j < ir.nodes@.len() implies #[trigger] cg_pcre2_syntax::ir::kids(
                    &ir.nodes@[j].kind,
                ) == cg_pcre2_syntax::ir::kids(&n0[j].kind) by {
                    if j != k {
                        assert(ir.nodes@[j] == n0[j]);
                    }
                }
                cg_pcre2_syntax::ir::lemma_tree_kids(n0, ir.nodes@);
            }
            k += 1;
        }
    }
    proof {
        assert(cg_pcre2_syntax::ir::tree(ir.nodes@));
    }
    // Upstream auto-possessifies each copy of a repeated group on its
    // own (#2469): the verdicts for the last copies, from the arena as
    // lowered, which is given back as it was.
    let copies = copy_levels(&mut ir, options, U::WIDTH)?;
    assert(ir.wf());
    assert(cg_pcre2_syntax::ir::tree(ir.nodes@));
    // The analysis passes: auto-possessification changes which matches
    // the DFA finds, and the study gives upstream's anchoring,
    // empty-match and start-of-match facts.
    let mut info = Info { all_options: ir.options.compile, ..Info::default() };
    crate::analysis::run_width(&mut ir, options, &mut info, U::WIDTH)?;
    // PW9's bound in the arena's length holds for this build (#1168).
    assert(cg_pcre2_syntax::ir::tree(ir.nodes@));
    let (prog, mut facts) = match prog::build::<U>(&ir, &copies) {
        Ok(built) => built,
        Err(code) => return Err(compile_error(code)),
    };
    facts.anchored = info.all_options & ANCHORED != 0;
    facts.match_empty = info.match_empty;
    Ok((ir, info, prog, facts, copies))
}

impl<U: CodeUnit> DfaPattern<U> {
    /// Compiles `pattern` (code units of `U`'s library) for DFA matching,
    /// as [`Regex::new`] would compile it (the options are taken as given:
    /// `PCRE2_MATCH_INVALID_UTF` implies `PCRE2_UTF` here too).
    pub fn new(pattern: &[U], options: &CompileOptions) -> Result<DfaPattern<U>, CompileError> {
        #[cfg(test)]
        cache_tests::BUILDS.set(cache_tests::BUILDS.get() + 1);
        options.check_bits()?;
        options.check_length(pattern.len())?;
        let mut options = options.clone();
        options.options = options.effective_options();
        // `CG_PCRE2_EXTRA_NO_LINEAR` only picks the matcher (`engine.rs`).
        let parse_options = ParseOptions {
            options: options.options,
            extra_options: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
            parens_nest_limit: options.parens_nest_limit,
            max_pattern_length: options.max_pattern_length,
            newline: options.newline,
            bsr: options.bsr,
        };
        // As the engine's compile: the context's tables reach parsing and
        // lowering too.
        let tables = crate::engine::tables_slice(&options);
        let ast = match parse::parse_with_tables(pattern, &parse_options, tables) {
            Ok(a) => a,
            Err(e) => return Err(CompileError { code: e.code, offset: e.offset }),
        };
        // Lowering reads the pattern for error offsets: its bytes in the
        // 8-bit library, else one byte per unit (`engine::widen_text`).
        let (ir, info, prog, facts, copies) = match crate::driver::as_bytes(pattern) {
            Some(bytes) => lower_and_build::<U>(ast, bytes, tables, &options)?,
            None => {
                let text = crate::engine::widen_text(pattern)?;
                lower_and_build::<U>(ast, &text, tables, &options)?
            },
        };
        let tables = crate::engine::tables_of(&options);
        let start_opt = StartOpt::from_facts(
            &PatternFacts::from_info(&info),
            &tables,
            info.all_options & UCP != 0,
            info.all_options & UTF != 0,
        );
        let quiet = !errs_in_attempt(&prog);
        Ok(DfaPattern {
            ir,
            prog,
            facts,
            tables,
            start_opt,
            quiet,
            copies,
        })
    }

    /// Runs `pcre2_dfa_match` on `subject` from `start`.
    ///
    /// `workspace` is the caller's `int` workspace (at least
    /// [`MIN_WORKSPACE`]); it holds the states, and with
    /// [`DFA_RESTART`] it must hold those a partial match left. Matches go
    /// into `ovector` as pairs, longest first. Errors are upstream's codes
    /// (`PCRE2_ERROR_DFA_UITEM` and friends for what the DFA cannot run,
    /// `PCRE2_ERROR_DFA_WSSIZE` when the workspace is full), with the
    /// offset of the bad character for UTF errors. An error's offset is at
    /// most the subject's length (EO1), and every offset a result reports
    /// is inside the subject (OV1).
    pub fn dfa_match(
        &self,
        subject: &[U],
        start: usize,
        options: &MatchOptions,
        workspace: &mut [i32],
        ovector: &mut [usize],
        callout: Option<&mut dyn DfaCallout<U>>,
    ) -> (r: Result<DfaOutcome, MatchError>)
        ensures
            r matches Err(e) ==> e.offset <= subject@.len(),
            r matches Err(e) ==> e.code < 0 && e.code != codes::ERROR_PARTIAL,
            r matches Ok(o) ==> forall|i: int|
                0 <= i < dfa_reported(final(ovector)@.len() as int, o.status, o.count) ==> #[trigger] final(ovector)@[i]
                    <= subject@.len(),
    {
        // Without a code object, no prefilter.
        match search(
            &self.ir,
            &self.prog,
            &self.facts,
            &self.tables,
            self.start_opt,
            None,
            subject,
            start,
            options,
            workspace,
            ovector,
            exec::hook(callout),
        ) {
            Ok(found) => Ok(outcome(found)),
            Err(e) => Err(e),
        }
    }
}

/// What a DFA search found: a [`DfaOutcome`]'s fields.
struct Found {
    status: MatchStatus,
    count: u32,
    startchar: usize,
    leftchar: usize,
    rightchar: usize,
}

/// The outcome of a search.
fn outcome(found: Found) -> (r: DfaOutcome)
    ensures
        r.status == found.status && r.count == found.count,
{
    DfaOutcome {
        status: found.status,
        count: found.count,
        startchar: found.startchar,
        leftchar: found.leftchar,
        rightchar: found.rightchar,
    }
}

/// The ovector entries a DFA result reports: on a match, `2 * count` of
/// them (all the whole pairs when `count` is 0, the ovector having been
/// too small, or above `i32::MAX`, which `pcre2_dfa_match` reports as 0),
/// on a partial match pair 0, and none otherwise (OV1).
pub open spec fn dfa_reported(len: int, status: MatchStatus, count: u32) -> int {
    let pairs = 2 * (len / 2);
    match status {
        MatchStatus::Matched => if count == 0 || count > i32::MAX || 2 * count >= pairs {
            pairs
        } else {
            2 * count
        },
        MatchStatus::Partial => if pairs >= 2 { 2 } else { 0 },
        MatchStatus::NoMatch => 0,
    }
}

/// The entries a non-negative return code `rc` of `pcre2_dfa_match` reports
/// (every whole pair for 0, else `2 * rc`, which fits) are inside a subject
/// of `len` units (OV1, DR1).
spec fn rc_within(rc: i32, ov: Seq<usize>, len: nat) -> bool {
    &&& (rc > 0 ==> 2 * rc <= 2 * (ov.len() / 2))
    &&& forall|i: int|
        0 <= i < (if rc == 0 {
            2 * (ov.len() as int / 2)
        } else {
            2 * rc as int
        }) ==> #[trigger] ov[i] <= len
}

/// [`search_in`], with an error's offset at most the subject's length
/// (EO1). Every offset a match reports is inside the subject (OV1, DR1),
/// as [`search_in`] ensures.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn search<'a, U: CodeUnit>(
    ir: &'a Ir,
    prog: &'a Prog<U>,
    facts: &Facts,
    tables: &'a Tables,
    start_opt: StartOpt<U>,
    prefilter: Option<&Prefilter>,
    subject: &'a [U],
    start: usize,
    options: &MatchOptions,
    workspace: &mut [i32],
    ovector: &mut [usize],
    hook: exec::Hook<'a, U>,
) -> (r: Result<Found, MatchError>)
    ensures
        r matches Err(e) ==> e.offset <= subject@.len(),
        r matches Err(e) ==> e.code < 0 && e.code != codes::ERROR_PARTIAL,
        r matches Ok(f) ==> forall|i: int|
            0 <= i < dfa_reported(final(ovector)@.len() as int, f.status, f.count) ==> #[trigger] final(ovector)@[i]
                <= subject@.len(),
{
    let found = match search_in(ir, prog, facts, tables, start_opt, prefilter, subject, start, options, workspace, ovector, hook) {
        Ok(f) => f,
        // An error is a negative code other than a partial match's, as the
        // C caller reads `pcre2_dfa_match`'s return code.
        Err(e) => return Err(if e.code < 0 && e.code != codes::ERROR_PARTIAL {
            crate::regex::match_error_within(e, subject.len())
        } else {
            MatchError { code: codes::ERROR_INTERNAL, offset: 0 }
        }),
    };
    Ok(found)
}

/// [`DfaPattern::dfa_match`] over the pattern's parts. The search ends:
/// each attempt starts further on in the subject.
#[allow(clippy::too_many_arguments)]
fn search_in<'a, U: CodeUnit>(
    ir: &'a Ir,
    prog: &'a Prog<U>,
    facts: &Facts,
    tables: &'a Tables,
    start_opt: StartOpt<U>,
    prefilter: Option<&Prefilter>,
    subject: &'a [U],
    start: usize,
    options: &MatchOptions,
    workspace: &mut [i32],
    ovector: &mut [usize],
    hook: exec::Hook<'a, U>,
) -> (r: Result<Found, MatchError>)
    ensures
        r matches Ok(f) ==> forall|i: int|
            0 <= i < dfa_reported(final(ovector)@.len() as int, f.status, f.count) ==> #[trigger] final(ovector)@[i]
                <= subject@.len(),
{
    let popts = ir.options.compile;
    check_args(popts, subject.len(), start, options.options, workspace.len())?;
    let mut opts = options.options;
    if ir.facts.not_empty {
        opts |= NOTEMPTY;
    }
    if ir.facts.not_empty_at_start {
        opts |= NOTEMPTY_ATSTART;
    }
    if opts & DFA_RESTART != 0 {
        check_restart(prog.ops.len(), workspace)?;
    }
    let limits = &options.limits;
    let mut bumpalong_limit = subject.len();
    if limits.offset_limit != UNSET {
        if popts & USE_OFFSET_LIMIT == 0 {
            return Err(MatchError { code: codes::ERROR_BADOFFSETLIMIT, offset: 0 });
        }
        bumpalong_limit = limits.offset_limit;
    }
    let pattern_limits = &ir.limits;
    let limits = (
        lowest(limits.match_limit, pattern_limits.match_limit),
        lowest(limits.depth_limit, pattern_limits.depth),
        lowest(limits.heap_limit, pattern_limits.heap),
    );
    let utf_mode = popts & UTF != 0;
    if utf_mode && opts & NO_UTF_CHECK == 0 {
        check_utf(subject, start, facts.max_lookbehind)?;
    }
    let newline = match Newline::from_pcre2(ir.newline) {
        Some(n) => n,
        None => return Err(MatchError { code: codes::ERROR_INTERNAL, offset: 0 }),
    };
    let text = Text { s: subject, utf: utf_mode, newline };
    let mut cx = Ctx::new(prog, ir, text, tables, opts, start, limits, hook);
    cx.configure(
        (opts | popts) & ENDANCHORED != 0,
        prog::dollar_endonly(ir),
        ir.bsr == 2,
        facts.max_lookbehind > 0 || facts.match_empty,
    );

    let anchored = opts & (ANCHORED | DFA_RESTART) != 0 || popts & ANCHORED != 0
        || facts.anchored;
    let firstline = !anchored && popts & FIRSTLINE != 0;
    let crlf_advance = !ir.facts.has_cr_or_lf && matches!(
        newline,
        Newline::Any | Newline::AnyCrLf | Newline::CrLf
    );
    let scan = StartScan {
        start_offset: start,
        utf: utf_mode,
        anchored,
        firstline,
        newline,
        partial: opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0,
        opt: start_opt,
    };
    let optimize = opts & DFA_RESTART == 0;
    // The literal prefilter, where skipping attempts is unobservable (the
    // module comment): the code object has one only without callout
    // points and verbs, and its facts are empty without start-of-match
    // optimization.
    let default_limits = limits.0 >= crate::defaults::MATCH_LIMIT && limits.1
        >= crate::defaults::DEPTH_LIMIT && limits.2 >= crate::defaults::HEAP_LIMIT;
    let allowed = if U::WIDTH == Width::W8 && !scan.partial && !anchored && !firstline && optimize
        && default_limits && workspace.len() >= PREFILTER_WORKSPACE {
        prefilter
    } else {
        None
    };
    // Where upstream's scans already pick start positions, the prefilter
    // starts after the first failed attempt, so that attempt, and a limit
    // it reaches, are as without it.
    let mut pf = if start_opt.first.is_none() && start_opt.bitmap.is_none() && !start_opt.startline {
        allowed
    } else {
        None
    };
    let unchecked = utf_mode && opts & NO_UTF_CHECK != 0;
    let mut memory = prefilter::Memory::empty();
    let mut first_found: (Option<usize>, Option<usize>) = (None, None);
    let mut req_found: Option<usize> = None;
    // FIRSTLINE: the first line's end, once a scan has walked it
    // (`StartScan::optimize_line`), and the start that walk began from.
    let mut line: Option<usize> = None;
    let ghost mut line_from = 0int;
    let mut at = start;
    cg_pcre2_syntax::units::units_len(subject);
    let mut pool: Vec<Vec<i32>> = Vec::new();
    // Every attempt reuses one frame stack (and the nested workspaces in
    // `pool`), so a call allocates them once, not once per start position.
    let mut frames: Vec<Frame> = Vec::new();
    let mut bufs: Vec<Bufs> = Vec::new();
    proof {
        assert(pool@ =~= Seq::<Vec<i32>>::empty());
    }
    // Each attempt starts further on, and inside the subject. Between
    // attempts no workspace words are given out, and the workspaces kept
    // for reuse fit the room (HL3).
    loop
        invariant
            at <= subject@.len() <= isize::MAX,
            cx.inv(),
            cx.subject_len() == subject@.len(),
            cx.quiet(),
            pool_ok(pool@, cx.avail()),
            prefilter::memory_within(memory, subject@.len() as int),
            line matches Some(e) ==> crate::driver::line_end_at(subject@, scan.newline, scan.utf, line_from, e as int),
            0 <= line_from <= at,
        decreases subject@.len() - at,
    {
        if optimize {
            let ghost before = at;
            let tracked mut spent = Ghost(0int);
            proof {
                crate::driver::lemma_line_kept(subject@, scan.newline, scan.utf, line, line_from, at as int);
            }
            at = match scan.optimize_line(
                subject,
                subject,
                at,
                &mut first_found,
                &mut req_found,
                &mut line,
                Ghost(0),
                Tracked(&mut spent),
            ) {
                Start::At(at) => at,
                Start::Stop => break,
            };
            proof {
                if let Some(e) = line {
                    if crate::driver::line_end_at(subject@, scan.newline, scan.utf, before as int, e as int) {
                        line_from = before as int;
                    }
                }
            }
        }
        if at > bumpalong_limit {
            break;
        }
        if let Some(p) = pf {
            match prefilter_skip(p, &text, start, crlf_advance, unchecked, at, &mut memory) {
                Some(to) => {
                    if to > at {
                        at = to;
                        continue;
                    }
                },
                None => break,
            }
        }
        let rc = match run_attempt(&mut cx, at, workspace, ovector, &mut frames, &mut bufs, &mut pool) {
            Ok(rc) => rc,
            Err(code) => return Err(MatchError { code, offset: 0 }),
        };
        if rc != codes::ERROR_NOMATCH || anchored {
            if rc == codes::ERROR_NOMATCH {
                break;
            }
            if rc >= 0 || rc == codes::ERROR_PARTIAL {
                let partial = rc == codes::ERROR_PARTIAL;
                if partial {
                    if let Some(o) = ovector.get_mut(0..2) {
                        o[0] = at;
                        o[1] = subject.len();
                    }
                }
                return Ok(Found {
                    status: if partial {
                        MatchStatus::Partial
                    } else {
                        MatchStatus::Matched
                    },
                    count: u32::try_from(if rc > 0 { rc } else { 0 }).unwrap_or(0),
                    startchar: at,
                    leftchar: cx.start_used(),
                    rightchar: cx.last_used(),
                });
            }
            return Err(MatchError { code: rc, offset: 0 });
        }
        pf = allowed;
        if firstline && text.newline_at(at).is_some() {
            break;
        }
        at = text.across(at + 1);
        if at > subject.len() {
            break;
        }
        if crlf_advance && text.unit(at - 1) == Some(CR) && text.unit(at) == Some(LF) {
            at += 1;
        }
    }
    Ok(Found { status: MatchStatus::NoMatch, count: 0, startchar: 0, leftchar: 0, rightchar: 0 })
}

/// The CRLF advance (the start loop's): after a CR, a start position one
/// character on skips the LF.
fn crlf_skip<U: CodeUnit>(text: &Text<'_, U>, start: usize, crlf_advance: bool, at: usize) -> (r:
    usize)
    ensures
        r == at || (r == at + 1 && at > start && at < text.s@.len()),
{
    cg_pcre2_syntax::units::units_len(text.s);
    if crlf_advance && at > start && text.unit(at - 1) == Some(CR) && text.unit(at) == Some(LF) {
        at + 1
    } else {
        at
    }
}

/// Where the start loop goes on from `at` after asking the prefilter (the
/// VM driver's `Search::prefilter_skip`): `at` to attempt there, a later
/// position to run upstream's optimizations from, or `None` when no match
/// starts at `at` or later. A later candidate moves on to its character's
/// first unit; one that is the LF of a CRLF moves to the CR, where the
/// loop fails without an attempt and the CRLF advance steps over the LF,
/// as after an attempt at the CR. Out of line, so the loop stays as small
/// as without a prefilter.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn prefilter_skip<U: CodeUnit>(
    pf: &Prefilter,
    text: &Text<'_, U>,
    start: usize,
    crlf_advance: bool,
    unchecked: bool,
    at: usize,
    memory: &mut prefilter::Memory,
) -> (r: Option<usize>)
    requires
        at <= text.s@.len(),
        prefilter::memory_within(*old(memory), text.s@.len() as int),
    ensures
        r matches Some(to) ==> at <= to <= text.s@.len(),
        prefilter::memory_within(*final(memory), text.s@.len() as int),
{
    // Only the 8-bit library has a prefilter (`search_in`).
    let bytes = match crate::driver::as_bytes(text.s) {
        Some(b) => b,
        None => return Some(at),
    };
    let candidate = pf.candidate(bytes, at, unchecked, memory)?;
    if candidate == at {
        return Some(at);
    }
    // Past continuation units, or back to the CR of a CRLF whose LF the
    // candidate is.
    let first = text.across(candidate);
    let to = if first > candidate || crlf_skip(text, start, crlf_advance, first) == first {
        first
    } else {
        first - 1
    };
    if to > at {
        Some(to)
    } else {
        // `at` is the CR of the CRLF whose LF the candidate is: fail here
        // without an attempt.
        Some(crlf_skip(text, start, crlf_advance, text.across(at + 1)))
    }
}

/// Upstream's restart check (`workspace[0]` is 0 or 1, `workspace[1]`
/// is a positive count that fits), and cg-pcre2's own: every saved state
/// is one this program (of `ops` ops) can have left (upstream reads them
/// unchecked).
fn check_restart(ops: usize, ws: &[i32]) -> Result<(), MatchError> {
    let bad = Err(MatchError { code: codes::ERROR_DFA_BADRESTART, offset: 0 });
    let (which, count) = match (ws.first(), ws.get(1)) {
        (Some(&which), Some(&count)) => (which, count),
        _ => return bad,
    };
    let words = ws.len().min(i32::MAX as usize).saturating_sub(2);
    let pair = 2 * exec::INTS_PER_STATE;
    proof {
        assert(words % pair <= words) by (nonlinear_arith)
            requires
                pair == 6,
        ;
    }
    let cap = (words - words % pair) / pair;
    let fits = match usize::try_from(count) {
        Ok(c) => {
            if c > cap {
                None
            } else {
                Some(c)
            }
        },
        Err(_) => None,
    };
    if which & -2 != 0 || count < 1 || fits.is_none() {
        return bad;
    }
    proof {
        assert(which & -2i32 == 0 ==> 0 <= which <= 1) by (bit_vector);
    }
    let which = usize::try_from(which).unwrap_or(0);
    let count = fits.unwrap_or(0);
    proof {
        assert(6 * cap <= words) by (nonlinear_arith)
            requires
                pair == 6,
                cap == (words - words % pair) as int / 6,
                words % pair <= words,
        ;
        assert(which * 3 * cap <= 3 * cap) by (nonlinear_arith)
            requires
                which <= 1,
        ;
    }
    let base = 2 + which * exec::INTS_PER_STATE * cap;
    let mut k: usize = 0;
    while k < count
        decreases count - k,
    {
        proof {
            assert(k * 3 + 3 <= 3 * cap) by (nonlinear_arith)
                requires
                    k < count,
                    count <= cap,
            ;
        }
        let at = base + k * exec::INTS_PER_STATE;
        let (off, cnt, data) = match ws.get(at..at + exec::INTS_PER_STATE) {
            Some(s) if s.len() == exec::INTS_PER_STATE => (s[0], s[1], s[2]),
            _ => return bad,
        };
        let pc = off.unsigned_abs() as usize;
        if off == 0 || pc > ops || cnt < 0 || (off < 0 && data < -1) {
            return bad;
        }
        k += 1;
    }
    Ok(())
}

/// The lower of a limit and the pattern's own, if it sets one.
fn lowest(a: u32, b: Option<u32>) -> (r: u32)
    ensures
        r <= a,
{
    match b {
        Some(b) => {
            if b < a {
                b
            } else {
                a
            }
        },
        None => a,
    }
}

/// Upstream's checks before the pattern is looked at, in its order.
fn check_args(popts: u32, len: usize, start: usize, opts: u32, wscount: usize) -> (r: Result<
    (),
    MatchError,
>)
    ensures
        r is Ok <==> !(opts & !PUBLIC_DFA_MATCH_OPTIONS != 0 || wscount < MIN_WORKSPACE || start
            > len || (opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && (popts | opts) & ENDANCHORED
            != 0) || popts & MATCH_INVALID_UTF != 0),
        r matches Err(e) ==> e.offset == 0 && e.code == if opts & !PUBLIC_DFA_MATCH_OPTIONS != 0 {
            codes::ERROR_BADOPTION
        } else if wscount < MIN_WORKSPACE {
            codes::ERROR_DFA_WSSIZE
        } else if start > len {
            codes::ERROR_BADOFFSET
        } else if opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && (popts | opts) & ENDANCHORED != 0 {
            codes::ERROR_BADOPTION
        } else {
            codes::ERROR_DFA_UINVALID_UTF
        },
{
    let fail = |code: i32| -> (r: Result<(), MatchError>)
        ensures
            r == Err::<(), MatchError>(MatchError { code, offset: 0 }),
        { Err(MatchError { code, offset: 0 }) };
    if opts & !PUBLIC_DFA_MATCH_OPTIONS != 0 {
        return fail(codes::ERROR_BADOPTION);
    }
    if wscount < MIN_WORKSPACE {
        return fail(codes::ERROR_DFA_WSSIZE);
    }
    if start > len {
        return fail(codes::ERROR_BADOFFSET);
    }
    if opts & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && (popts | opts) & ENDANCHORED != 0 {
        return fail(codes::ERROR_BADOPTION);
    }
    if popts & MATCH_INVALID_UTF != 0 {
        return fail(codes::ERROR_DFA_UINVALID_UTF);
    }
    Ok(())
}

/// The UTF check of the subject from `max_lookbehind` characters before
/// `start` (upstream's, as `pcre2_match` makes it).
fn check_utf<U: CodeUnit>(subject: &[U], start: usize, max_lookbehind: u32) -> Result<
    (),
    MatchError,
> {
    let mut check = start;
    if start > 0 {
        if subject.get(start).is_some_and(|u: &U| u.is_continuation()) {
            return Err(MatchError { code: codes::ERROR_BADUTFOFFSET, offset: 0 });
        }
        let back = usize::try_from(max_lookbehind).unwrap_or(usize::MAX);
        check = U::back_chars(subject, start, back);
    }
    let rest = subject.get(check..).unwrap_or(&[]);
    match U::validate(rest) {
        Ok(()) => Ok(()),
        Err(e) => Err(MatchError { code: e.code, offset: check.saturating_add(e.offset) }),
    }
}

/// The stack's weight: three for each match call left (one fewer while
/// the top frame has not started, as its start spends one), two for each
/// frame, and one when the top frame has a nested match's result to take.
spec fn stack_weight(calls_left: nat, depth: nat, top_started: bool) -> nat {
    if top_started {
        3 * (calls_left + 1) + 2 * depth + 1
    } else {
        3 * calls_left + 2 * depth
    }
}

/// The frames of one attempt at rest: each but the top waits for the one
/// above it, and the top can run. The first runs on the caller's
/// workspace (`wlen` words), the others on their own.
spec fn stack_ok(frames: Seq<Frame>, wlen: nat, len: nat) -> bool {
    &&& frames.len() > 0
    &&& forall|k: int|
        #![trigger frames[k]]
        0 <= k < frames.len() - 1 ==> {
            &&& frames[k].waiting()
            &&& frames[k].ok(if k == 0 { wlen } else { NESTED_WS as nat }, len)
        }
    &&& frames.last().ready(if frames.len() == 1 { wlen } else { NESTED_WS as nat }, len)
}

/// The words of the nested matches' workspaces and ovectors (HL3).
spec fn bufs_words(bs: Seq<Bufs>) -> int
    decreases bs.len(),
{
    if bs.len() == 0 {
        0
    } else {
        bufs_words(bs.drop_last()) + bs.last().ws@.len() + exec::OVEC_UNIT * bs.last().ovec@.len()
    }
}

/// The words of the ovectors the frames have back from nested matches.
spec fn results_words(fs: Seq<Frame>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        results_words(fs.drop_last()) + fs.last().result_words()
    }
}

/// The words of the recursion workspace the frames hold.
spec fn held_words(fs: Seq<Frame>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        held_words(fs.drop_last()) + fs.last().held()
    }
}

/// The words of the workspaces kept for reuse.
spec fn pool_words(p: Seq<Vec<i32>>) -> int
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        pool_words(p.drop_last()) + p.last()@.len()
    }
}

/// The memory a DFA match's nested matches use, in 32-bit words, by the
/// lengths of the vectors that hold it: each nested match's workspace and
/// ovector, the ovectors the frames have back, and the workspaces kept
/// for reuse (HL3).
spec fn dfa_heap(frames: Seq<Frame>, bufs: Seq<Bufs>, pool: Seq<Vec<i32>>) -> int {
    bufs_words(bufs) + results_words(frames) + pool_words(pool)
}

/// The workspace words the top frame has given up for the ovector it has
/// back: the nested match's workspace, kept for reuse.
spec fn spare(top: Frame) -> int {
    if top.has_result() {
        NESTED_WS as int
    } else {
        0
    }
}

/// Each frame but the top waits for the one above it, holding words for
/// exactly that frame's workspace and ovector; the top holds words for
/// the ovector it has back and a workspace.
spec fn bufs_ok(frames: Seq<Frame>, bufs: Seq<Bufs>) -> bool {
    &&& bufs.len() + 1 == frames.len()
    &&& forall|k: int|
        #![trigger bufs[k]]
        0 <= k < bufs.len() ==> {
            &&& bufs[k].ws@.len() == NESTED_WS
            &&& frames[k].held() == NESTED_WS + exec::OVEC_UNIT * bufs[k].ovec@.len()
        }
    &&& frames.last().has_result() ==> frames.last().held() == NESTED_WS + frames.last().result_words()
}

/// The pool holds whole nested workspaces, within `words`.
spec fn pool_ok(pool: Seq<Vec<i32>>, words: int) -> bool {
    &&& pool_words(pool) <= words
    &&& forall|k: int| 0 <= k < pool.len() ==> (#[trigger] pool[k])@.len() == NESTED_WS
}

/// A pool of whole workspaces holds that many of them.
proof fn lemma_pool_words(p: Seq<Vec<i32>>)
    requires
        forall|k: int| 0 <= k < p.len() ==> (#[trigger] p[k])@.len() == NESTED_WS,
    ensures
        pool_words(p) == p.len() * NESTED_WS,
    decreases p.len(),
{
    if p.len() > 0 {
        let d = p.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k])@.len() == NESTED_WS by {
            assert(d[k] == p[k]);
        }
        lemma_pool_words(d);
        assert(p[p.len() - 1] == p.last());
    }
}

/// The frames' sums after the top frame changes.
proof fn lemma_sums_top(fs: Seq<Frame>, f: Frame)
    requires
        fs.len() > 0,
    ensures
        held_words(fs.update(fs.len() - 1, f)) == held_words(fs) - fs.last().held() + f.held(),
        results_words(fs.update(fs.len() - 1, f)) == results_words(fs) - fs.last().result_words()
            + f.result_words(),
{
    assert(fs.update(fs.len() - 1, f).drop_last() =~= fs.drop_last());
}

/// The frames' sums after a frame is pushed.
proof fn lemma_sums_push(fs: Seq<Frame>, f: Frame)
    ensures
        held_words(fs.push(f)) == held_words(fs) + f.held(),
        results_words(fs.push(f)) == results_words(fs) + f.result_words(),
{
    assert(fs.push(f).drop_last() =~= fs);
}

/// HL3 at a turn of the attempt's loop: the nested matches' vectors stay
/// within the recursion workspace's room, and so within upstream's stack
/// vector and `heap_limit`.
proof fn lemma_hl3<U: CodeUnit>(cx: &Ctx<'_, U>, frames: Seq<Frame>, bufs: Seq<Bufs>, pool: Seq<Vec<i32>>)
    requires
        cx.inv(),
        frames.len() > 0,
        cx.room() - cx.avail() == held_words(frames),
        bufs_words(bufs) + results_words(frames) + spare(frames.last()) == held_words(frames),
        pool_ok(pool, cx.avail() + spare(frames.last())),
    ensures
        dfa_heap(frames, bufs, pool) <= cx.room(),
        hl3(cx, dfa_heap(frames, bufs, pool)),
{
    cx.lemma_room();
}

/// HL3's bound: `words` 32-bit words are within upstream's 30 KiB stack
/// vector and `heap_limit` KiB, plus under 1 KiB for each of upstream's
/// largest (4 GiB) blocks, of which there are none below a `heap_limit` of
/// 4 GiB.
spec fn hl3<U: CodeUnit>(cx: &Ctx<'_, U>, words: int) -> bool {
    &&& words <= exec::RWS_BASE_WORDS + exec::WORDS_PER_K * cx.limit_k() + 255 * cx.big_blocks()
    &&& cx.limit_k() < exec::CAP_WORDS / exec::WORDS_PER_K ==> cx.big_blocks() == 0
}

/// The pool after its last workspace is taken.
proof fn lemma_pool_pop(p0: Seq<Vec<i32>>, p1: Seq<Vec<i32>>, words: int)
    requires
        pool_ok(p0, words),
        p0.len() > 0 ==> p1 == p0.drop_last(),
        p0.len() == 0 ==> p1 == p0,
    ensures
        forall|k: int| 0 <= k < p1.len() ==> (#[trigger] p1[k])@.len() == NESTED_WS,
{
    if p0.len() > 0 {
        assert forall|k: int| 0 <= k < p1.len() implies (#[trigger] p1[k])@.len() == NESTED_WS by {
            assert(p1[k] == p0[k]);
        }
    }
}

/// A pool cut to `free / NESTED_WS` workspaces fits in `free` words.
proof fn lemma_pool_truncated(p1: Seq<Vec<i32>>, p2: Seq<Vec<i32>>, free: int)
    requires
        forall|k: int| 0 <= k < p1.len() ==> (#[trigger] p1[k])@.len() == NESTED_WS,
        free >= 0,
        p1.len() >= free / NESTED_WS as int ==> p2 == p1.subrange(0, free / NESTED_WS as int),
        p1.len() < free / NESTED_WS as int ==> p2 == p1,
    ensures
        pool_ok(p2, free),
{
    assert forall|k: int| 0 <= k < p2.len() implies (#[trigger] p2[k])@.len() == NESTED_WS by {
        assert(p2[k] == p1[k]);
    }
    lemma_pool_words(p2);
    let q = free / NESTED_WS as int;
    assert(p2.len() <= q);
    assert(q * NESTED_WS <= free) by (nonlinear_arith)
        requires
            q == free / NESTED_WS as int,
            free >= 0,
            NESTED_WS == 1000,
    ;
    assert(p2.len() * NESTED_WS <= q * NESTED_WS) by (nonlinear_arith)
        requires
            p2.len() <= q,
    ;
}

/// The buffers' words after the last entry changes.
proof fn lemma_bufs_top(bs: Seq<Bufs>, b: Bufs)
    requires
        bs.len() > 0,
    ensures
        bufs_words(bs.update(bs.len() - 1, b)) == bufs_words(bs) - (bs.last().ws@.len() + exec::OVEC_UNIT
            * bs.last().ovec@.len()) + (b.ws@.len() + exec::OVEC_UNIT * b.ovec@.len()),
        bufs_words(bs) == bufs_words(bs.drop_last()) + bs.last().ws@.len() + exec::OVEC_UNIT
            * bs.last().ovec@.len(),
{
    assert(bs.update(bs.len() - 1, b).drop_last() =~= bs.drop_last());
}

/// The buffers' words after an entry is pushed.
proof fn lemma_bufs_push(bs: Seq<Bufs>, b: Bufs)
    ensures
        bufs_words(bs.push(b)) == bufs_words(bs) + b.ws@.len() + exec::OVEC_UNIT * b.ovec@.len(),
{
    assert(bs.push(b).drop_last() =~= bs);
}

/// The pool's words after a workspace is pushed.
proof fn lemma_pool_push(p: Seq<Vec<i32>>, w: Vec<i32>)
    ensures
        pool_words(p.push(w)) == pool_words(p) + w@.len(),
{
    assert(p.push(w).drop_last() =~= p);
}

/// One attempt at `at`: the top frame and its nested matches on an
/// explicit stack (upstream's call of `internal_dfa_match`). It ends: a
/// frame's start spends one of the match calls, and a run either asks for
/// a nested match (a frame not yet started) or ends its frame.
///
/// HL3: at every turn, the nested matches' vectors (the ovectors the
/// frames have back, `bufs` and `pool`, by length) fit the recursion
/// workspace's room (`dfa_heap(..) <= cx.room()`), which
/// `Ctx::lemma_room` bounds by `heap_limit`. A workspace kept for reuse
/// gives way when the next nested match's would not fit beside it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn run_attempt<U: CodeUnit>(
    cx: &mut Ctx<'_, U>,
    at: usize,
    workspace: &mut [i32],
    ovector: &mut [usize],
    frames: &mut Vec<Frame>,
    bufs: &mut Vec<Bufs>,
    pool: &mut Vec<Vec<i32>>,
) -> (r: Result<i32, i32>)
    requires
        old(cx).inv(),
        at <= old(cx).subject_len(),
        old(cx).quiet(),
        pool_ok(old(pool)@, old(cx).avail()),
    ensures
        r is Ok ==> final(cx).inv() && final(cx).subject_len() == old(cx).subject_len(),
        r is Ok ==> final(cx).same(old(cx)),
        r == Ok::<i32, i32>(codes::ERROR_NOMATCH) ==> final(cx).quiet() && pool_ok(
            final(pool)@,
            final(cx).avail(),
        ),
        final(ovector)@.len() == old(ovector)@.len(),
        r matches Ok(rc) ==> (rc >= 0 ==> rc_within(rc, final(ovector)@, old(cx).subject_len())),
{
    let ghost cxa = *cx;
    cx.begin_attempt(at)?;
    let prog = cx.prog();
    frames.clear();
    bufs.clear();
    budget::try_reserve(frames, 8).map_err(|_e: TryReserveError| -> (r: i32)
        ensures
            r == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })?;
    let top = Frame::top(at, cx.start_offset(), prog);
    budget::push_within(frames, top);
    let ghost cx0 = *cx;
    let ghost wlen = workspace@.len();
    let ghost len = cx.subject_len();
    proof {
        frames@[0].lemma_fresh_ov_ok(ovector@, len);
        Ctx::lemma_same(&cxa, &cx0, &cx0);
        Ctx::lemma_same(&cx0, &cx0, &cx0);
        assert(frames@ =~= seq![top]);
        assert(frames@.last() == top);
        assert(top.ready(wlen, len));
        cx.lemma_stack_start(top);
        cx.lemma_quiet();
        top.lemma_held(wlen, len);
        assert(frames@.drop_last() =~= Seq::<Frame>::empty());
        assert(held_words(Seq::<Frame>::empty()) == 0);
        assert(results_words(Seq::<Frame>::empty()) == 0);
        assert(held_words(frames@) == 0);
        assert(results_words(frames@) == 0);
        assert(bufs@ =~= Seq::<Bufs>::empty());
        assert(pool_words(pool@) <= cx.avail());
        lemma_hl3(cx, frames@, bufs@, pool@);
    }
    loop
        invariant
            cx.inv(),
            cx.same(&cx0),
            cx.same(&cxa),
            cx.subject_len() == len,
            workspace@.len() == wlen,
            stack_ok(frames@, wlen, len),
            bufs_ok(frames@, bufs@),
            cx.stack_rws(frames@),
            cx.room() - cx.avail() == held_words(frames@),
            bufs_words(bufs@) + results_words(frames@) + spare(frames@.last()) == held_words(frames@),
            pool_ok(pool@, cx.avail() + spare(frames@.last())),
            dfa_heap(frames@, bufs@, pool@) <= cx.room(),
            hl3(cx, dfa_heap(frames@, bufs@, pool@)),
            frames@[0].ov_ok(ovector@, len),
            ovector@.len() == old(ovector)@.len(),
        decreases stack_weight(cx.calls_left(), frames@.len(), frames@.last().started()),
    {
        let ghost c1 = *cx;
        let ghost f1 = frames@;
        let ghost b1 = bufs@;
        let ghost top = f1.last();
        let ghost n = f1.len() as int;
        let ghost twlen = if n == 1 { wlen } else { NESTED_WS as nat };
        proof {
            cx.lemma_stack_top(f1);
            top.lemma_held(twlen, len);
        }
        let depth = frames.len();
        let frame = frames.last_mut().ok_or(codes::ERROR_INTERNAL)?;
        let y = if depth == 1 {
            frame.run(workspace, ovector, cx)?
        } else {
            let b = bufs.last_mut().ok_or(codes::ERROR_INTERNAL)?;
            proof {
                assert(b1[n - 2] == b1.last());
            }
            frame.run(b.ws.as_mut_slice(), b.ovec.as_mut_slice(), cx)?
        };
        let ghost f2 = frames@;
        let ghost ran = f2.last();
        proof {
            Ctx::lemma_same(&c1, cx, cx);
            Ctx::lemma_same(&cx0, &c1, cx);
            Ctx::lemma_same(&cxa, &c1, cx);
            assert(f2 == f1.update(n - 1, ran));
            assert(ran.ok(twlen, len));
            cx.lemma_rws_sums(ran.hold(), &c1, top.hold());
            cx.lemma_stack_ran(f1, ran, &c1);
            lemma_sums_top(f1, ran);
            ran.lemma_held(twlen, len);
            if n > 1 {
                lemma_bufs_top(b1, bufs@[n - 2]);
                assert(bufs@ == b1.update(n - 2, bufs@[n - 2]));
            } else {
                assert(bufs@ == b1);
            }
            // The nested frames' buffers keep their lengths.
            assert forall|k: int| 0 <= k < bufs@.len() implies {
                &&& (#[trigger] bufs@[k]).ws@.len() == NESTED_WS
                &&& f2[k].held() == NESTED_WS + exec::OVEC_UNIT * bufs@[k].ovec@.len()
            } by {
                assert(f2[k] == f1[k]);
                assert(bufs@[k].ws@.len() == b1[k].ws@.len());
            }
            assert(bufs_words(bufs@) == bufs_words(b1));
            // What the top frame holds now backs its call's buffers, or
            // nothing.
            assert(bufs_words(bufs@) + results_words(f2) + ran.held() == held_words(f2));
            assert(cx.avail() >= c1.avail() + top.held() - ran.held());
            if n > 1 {
                assert(f2[0] == f1[0]);
            }
        }
        let ghost b2 = bufs@;
        match y {
            Yield::Call(call) => {
                let ghost p0 = pool@;
                let ws = pool.pop().unwrap_or_default();
                let ghost p1 = pool@;
                proof {
                    lemma_pool_pop(p0, p1, c1.avail() + spare(top));
                    cx.lemma_rws_kept_ok(ran.hold(), c1.blocks_view(), top.hold());
                    cx.lemma_rws_block(ran.hold());
                }
                // Keep only the workspaces that fit beside this one.
                pool.truncate(cx.free_at(call.rws) / NESTED_WS);
                let (child, cb) = Frame::nested(&call, prog, ws)?;
                budget::reserve_one(frames)?;
                budget::reserve_one(bufs)?;
                budget::push_within(frames, child);
                budget::push_within(bufs, cb);
                proof {
                    assert(child.ready(NESTED_WS as nat, len));
                    assert(frames@ == f2.push(child));
                    assert(bufs@ == b2.push(cb));
                    assert forall|k: int| 0 <= k < frames@.len() - 1 implies {
                        &&& (#[trigger] frames@[k]).waiting()
                        &&& frames@[k].ok(if k == 0 { wlen } else { NESTED_WS as nat }, len)
                    } by {
                        if k < n - 1 {
                            assert(frames@[k] == f1[k]);
                        } else {
                            assert(frames@[k] == ran);
                        }
                    }
                    cx.lemma_stack_push(f2, child);
                    lemma_sums_push(f2, child);
                    child.lemma_held(NESTED_WS as nat, len);
                    assert(frames@.last() == child);
                    assert forall|k: int| 0 <= k < bufs@.len() implies {
                        &&& (#[trigger] bufs@[k]).ws@.len() == NESTED_WS
                        &&& frames@[k].held() == NESTED_WS + exec::OVEC_UNIT * bufs@[k].ovec@.len()
                    } by {
                        assert(frames@[k] == f2[k]);
                        if k < b2.len() {
                            assert(bufs@[k] == b2[k]);
                        }
                    }
                    cx.lemma_free_le(call.rws as int);
                    lemma_pool_truncated(p1, pool@, cx.free_of(call.rws as int));
                    lemma_bufs_push(b2, cb);
                    lemma_hl3(cx, frames@, bufs@, pool@);
                }
            },
            Yield::Return(rc) => {
                proof {
                    Ctx::lemma_same(&cx0, cx, cx);
                    cx.lemma_stack_pop(f2);
                }
                frames.pop().ok_or(codes::ERROR_INTERNAL)?;
                proof {
                    assert(f2.drop_last() == frames@);
                    assert(f2.last() == ran);
                }
                let Some(parent) = frames.last_mut() else {
                    proof {
                        assert(n == 1);
                        if rc >= 0 {
                            ran.lemma_reported(ovector@, len);
                        }
                    }
                    return Ok(rc);
                };
                let ghost p0 = *parent;
                let ghost d = f2.drop_last();
                proof {
                    assert(p0 == f1[n - 2]);
                    assert(d.last() == p0);
                    p0.lemma_waiting_started(if n - 2 == 0 { wlen } else { NESTED_WS as nat }, len);
                    p0.lemma_held(if n - 2 == 0 { wlen } else { NESTED_WS as nat }, len);
                    assert(held_words(f2) == held_words(d) + ran.held());
                    assert(results_words(f2) == results_words(d) + ran.result_words());
                }
                // A nested match's error or partial result ends the whole
                // match, as upstream returns it straight up.
                if rc < 0 && rc != codes::ERROR_NOMATCH {
                    return Ok(rc);
                }
                let ghost pl = pool@;
                let Bufs { ws: done_ws, ovec: done_ovec } = bufs.pop().ok_or(codes::ERROR_INTERNAL)?;
                proof {
                    assert(b2.drop_last() == bufs@);
                    assert(b2[n - 2] == b2.last());
                    lemma_bufs_top(b2, b2.last());
                }
                if budget::reserve_one(pool).is_ok() {
                    budget::push_within(pool, done_ws);
                    proof {
                        lemma_pool_push(pl, done_ws);
                        assert forall|k: int| 0 <= k < pool@.len() implies (#[trigger] pool@[k])@.len()
                            == NESTED_WS by {
                            if k < pl.len() {
                                assert(pool@[k] == pl[k]);
                            }
                        }
                    }
                }
                parent.deliver(rc, done_ovec);
                proof {
                    let p1 = frames@.last();
                    assert(frames@ == d.update(d.len() - 1, p1));
                    assert(p1.ready(if n - 2 == 0 { wlen } else { NESTED_WS as nat }, len));
                    if n == 2 {
                        assert(p0 == f1[0]);
                        p1.lemma_ov_ok_kept(&p0, ovector@, len);
                    } else {
                        assert(frames@[0] == f1[0]);
                    }
                    assert forall|k: int| 0 <= k < frames@.len() - 1 implies {
                        &&& (#[trigger] frames@[k]).waiting()
                        &&& frames@[k].ok(if k == 0 { wlen } else { NESTED_WS as nat }, len)
                    } by {
                        assert(frames@[k] == f1[k]);
                    }
                    cx.lemma_stack_top(d);
                    cx.lemma_rws_refl(p0.hold());
                    cx.lemma_stack_ran(d, p1, cx);
                    lemma_sums_top(d, p1);
                    assert forall|k: int| 0 <= k < bufs@.len() implies {
                        &&& (#[trigger] bufs@[k]).ws@.len() == NESTED_WS
                        &&& frames@[k].held() == NESTED_WS + exec::OVEC_UNIT * bufs@[k].ovec@.len()
                    } by {
                        assert(bufs@[k] == b2[k]);
                        assert(frames@[k] == f1[k]);
                    }
                    lemma_hl3(cx, frames@, bufs@, pool@);
                }
            },
        }
    }
}

/// `pcre2_dfa_match` for a compiled [`Regex`]: the argument checks, then
/// the pattern compiled for the DFA ([`DfaPattern`], built on the first
/// call and cached in the `Regex`) and matched. Every offset a result
/// reports is inside the subject (OV1).
// Verus does not support `Option::filter` with a closure.
#[allow(clippy::manual_filter)]
pub fn dfa_match<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    workspace: &mut [i32],
    ovector: &mut [usize],
    callout: Option<&mut dyn DfaCallout<U>>,
) -> (r: Result<DfaOutcome, MatchError>)
    ensures
        r matches Ok(o) ==> forall|i: int|
            0 <= i < dfa_reported(final(ovector)@.len() as int, o.status, o.count) ==> #[trigger] final(ovector)@[i]
                <= subject@.len(),
{
    check_args(
        re.info_current().all_options,
        subject.len(),
        start,
        options.options,
        workspace.len(),
    )?;
    let pattern = crate::lazy::get_or_init(
        re.dfa_cache(),
        || match DfaPattern::new(re.pattern(), re.options()) {
            Ok(p) => Ok(Box::new(p)),
            Err(e) => Err(MatchError {
                code: if e.code == codes::ERROR_HEAP_FAILED {
                    codes::ERROR_NOMEMORY
                } else {
                    codes::ERROR_INTERNAL
                },
                offset: 0,
            }),
        },
    );
    // The code object's literal prefilter, which the search uses where it
    // is unobservable (the module comment).
    let (program, info) = re.active();
    let pf = match program.prefilter(info) {
        Some(f) => if prefilter::enabled() {
            Some(f)
        } else {
            None
        },
        None => None,
    };
    match pattern {
        Ok(p) => match search(
            &p.ir,
            &p.prog,
            &p.facts,
            &p.tables,
            p.start_opt,
            if p.quiet { pf } else { None },
            subject,
            start,
            options,
            workspace,
            ovector,
            exec::hook(callout),
        ) {
            Ok(found) => Ok(outcome(found)),
            Err(e) => Err(e),
        },
        Err(e) => Err(*e),
    }
}

} // verus!

/// The cache of [`dfa_match`] (#130).
#[cfg(test)]
mod cache_tests {
    use std::cell::Cell;

    use super::*;
    use crate::options::{CASELESS, MULTILINE};

    thread_local! {
        /// The [`DfaPattern::new`] calls made on this thread.
        pub(super) static BUILDS: Cell<usize> = const { Cell::new(0) };
    }

    fn regex(p: &str, options: u32) -> Regex {
        Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap()
    }

    /// `dfa_match` with a fresh workspace: the number of matches or the
    /// error code (`PCRE2_ERROR_NOMATCH` for no match), and the ovector.
    fn run(re: &Regex, subject: &[u8], options: u32) -> (Result<u32, i32>, Vec<usize>) {
        let mut ws = vec![0i32; 1000];
        let mut ov = vec![usize::MAX; 10];
        let r = dfa_match(
            re,
            subject,
            0,
            &MatchOptions::with_options(options),
            &mut ws,
            &mut ov,
            None,
        );
        let r = match r {
            Ok(o) if o.status == MatchStatus::NoMatch => Err(codes::ERROR_NOMATCH),
            Ok(o) => Ok(o.count),
            Err(e) => Err(e.code),
        };
        (r, ov)
    }

    #[test]
    fn built_once_per_regex() {
        let re = regex("(?i)a(b|bc|bcd)+", 0);
        assert!(re.dfa_cache().get().is_none());
        let before = BUILDS.get();
        let first = run(&re, b"xABCDBC", 0);
        assert_eq!(BUILDS.get(), before + 1);
        assert_eq!(first.0, Ok(5));
        assert_eq!(&first.1[..2], &[1, 7]);
        for _ in 0..3 {
            assert_eq!(run(&re, b"xABCDBC", 0), first);
        }
        assert_eq!(run(&re, b"no", 0).0, Err(codes::ERROR_NOMATCH));
        // Negative: bad arguments are refused before the cache is used,
        // and do not change it.
        assert_eq!(run(&re, b"ab", 0x8000).0, Err(codes::ERROR_BADOPTION));
        assert_eq!(BUILDS.get(), before + 1);
        // A second code object of the same pattern has its own.
        let other = regex("(?i)a(b|bc|bcd)+", 0);
        assert_eq!(run(&other, b"xABCDBC", 0), first);
        assert_eq!(BUILDS.get(), before + 2);
    }

    // Negative: what the DFA refuses, it refuses on every call, from the
    // cached program, and the ovector is left alone.
    #[test]
    fn refusals_repeat() {
        let before = BUILDS.get();
        for (p, code) in [
            (r"(a)\1", codes::ERROR_DFA_UITEM),
            (r"(?(1)a|b)(x)", codes::ERROR_DFA_UCOND),
        ] {
            let re = regex(p, 0);
            for _ in 0..3 {
                let (r, ov) = run(&re, b"aax", 0);
                assert_eq!(r, Err(code), "{p}");
                assert!(ov.iter().all(|&o| o == usize::MAX), "{p}");
            }
        }
        // MATCH_INVALID_UTF is refused by the argument checks, before any
        // build.
        let re = regex("a", crate::options::MATCH_INVALID_UTF);
        for _ in 0..3 {
            assert_eq!(run(&re, b"a", 0).0, Err(codes::ERROR_DFA_UINVALID_UTF));
        }
        assert_eq!(BUILDS.get(), before + 2);
    }

    // Negative: a build failure is kept and returned on every call.
    #[test]
    fn build_error_is_cached() {
        let re = regex("a", 0);
        let err = MatchError {
            code: codes::ERROR_NOMEMORY,
            offset: 0,
        };
        assert!(re.dfa_cache().set(Err(err)).is_ok());
        let before = BUILDS.get();
        for _ in 0..3 {
            assert_eq!(run(&re, b"a", 0).0, Err(codes::ERROR_NOMEMORY));
        }
        assert_eq!(BUILDS.get(), before);
    }

    // Threads sharing one code object, including its first DFA match, get
    // the single-threaded results. Threads that find the DFA unbuilt at
    // once each build it (`lazy::get_or_init`, #1712); the first one in is kept.
    #[test]
    fn threads_share_one_program() {
        let re = regex("^(?:foo|foobar|fo)$", CASELESS | MULTILINE);
        let subjects: [&[u8]; 4] = [b"x\nFOOBAR\n", b"fo", b"foob", b"FOO\nfo"];
        let solo = regex("^(?:foo|foobar|fo)$", CASELESS | MULTILINE);
        let expect: Vec<_> = subjects.iter().map(|s| run(&solo, s, 0)).collect();
        assert_eq!(expect[0].0, Ok(1));
        assert_eq!(expect[2].0, Err(codes::ERROR_NOMATCH));
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..8)
                .map(|t| {
                    let (re, subjects, expect) = (&re, &subjects, &expect);
                    scope.spawn(move || {
                        let before = BUILDS.get();
                        for i in 0..200 {
                            let k = (t + i) % subjects.len();
                            assert_eq!(run(re, subjects[k], 0), expect[k]);
                        }
                        BUILDS.get() - before
                    })
                })
                .collect();
            let builds: usize = workers.into_iter().map(|w| w.join().unwrap()).sum();
            assert!((1..=8).contains(&builds), "{builds} builds");
        });
    }
}
