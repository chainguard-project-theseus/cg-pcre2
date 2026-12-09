//! Auto-possessification (upstream's `pcre2_auto_possess.c`, design 4.1):
//! a repeated single-character item becomes possessive when what follows
//! it can never match what it consumes, so the matcher never backtracks
//! into it.
//!
//! PCRE documents this as an observable optimization (`architecture.md`
//! 3.3): it changes callout traces and match-limit counts, and upstream's
//! tables even change a few match results (`\R+\s` cannot match "\n\n").
//! So the rules here are upstream's, quirks included, applied to the IR
//! instead of the bytecode:
//!
//! - Each IR node stands for the opcode upstream compiles it to ([`Item`]):
//!   a character list (`OP_CHAR`, `OP_CHARI`, a caseless set), `OP_NOT`, a
//!   character type (`\d` written as such, not `[\d]`, which upstream
//!   compiles as a class), a Unicode property, or a class, split as
//!   upstream's comparisons see it (bitmap class, wide class, class with
//!   properties).
//! - The walk over what follows ([`Walker`]) mirrors `compare_opcodes()`:
//!   callouts are skipped, the end of a branch goes to the end of its
//!   group, the end of the pattern possessifies a greedy repeat, and group
//!   ends follow upstream's `OP_KET` rules (captures when the pattern
//!   recurses, script runs, atomic groups, lookarounds). Upstream's
//!   recursive calls are frames on an explicit stack, run in upstream's
//!   order, and the whole pass makes at most upstream's 1000 calls
//!   (`rec_limit`), so it is bounded by the pattern size.
//!
//! Where upstream copies a repeated group (`(a+){2}`, `(?:a+){0,3}`) each
//! copy is possessified on its own; the IR has one node for all copies, so
//! a repeat inside such a group becomes possessive only when every copy
//! would. Where the IR does not say which opcode upstream chose (some
//! one-character classes), the item is read as the opcode that
//! possessifies less. In both cases cg-pcre2 possessifies a subset of what
//! upstream does (design 4.1).

#![allow(non_shorthand_field_patterns)]
#![allow(clippy::collapsible_if, clippy::collapsible_match)]
// Verus takes neither `while let` nor a `Vec` passed as a slice.
#![allow(clippy::while_let_loop, clippy::ptr_arg)]
#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ir::{
    Anchor, ClassSet, Condition, Greed, Ir, Lookaround, Node, NodeId, NodeKind, PropItem, Property,
    max_char_for,
};
use cg_pcre2_unicode::props::{CategoryGroup, GeneralCategory, Script};

#[cfg(verus_keep_ghost)]
use super::measure::*;
use super::study::{covers_from_256, filled, internal, try_push};
use crate::options::{CASELESS, CompileOptions, NO_AUTO_POSSESS, OPTIM_AUTO_POSSESS, UCP, UTF};
use crate::regex::CompileError;
use crate::tables::{
    CTYPE_DIGIT, CTYPE_SPACE, CTYPE_WORD, CTYPES_OFFSET, FCC_OFFSET, TABLES_LENGTH, default_tables,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::children_below;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::forest::{
    ks_sized, ksum, lemma_forest_links, lemma_ks_size, lemma_links_ge, lemma_sub_tree, links,
    sizes_ge_n, wsum,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{covers, in_range, props_hold, wf};
use cg_pcre2_syntax::subset::Tok;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    POSSESS_MAX, apart, ascii_set, chosen_at, ir_is_rseq, ir_piece_at, ir_pieces, ir_rep_at,
    ir_rseq_toks, ir_sitem, node_tok, possessed, possessive, set_chars, tok_has, tok_of, tok_set,
    walk_from,
};
pub(crate) mod gwalk;

use vstd::prelude::*;

verus! {

// The walk reasons about what each property test holds for.
broadcast use cg_pcre2_unicode::props::lemma_has_property_def;

/// Upstream's `rec_limit`: the most `compare_opcodes()` calls one pattern
/// gets. The call that would be the 1000th fails, and so does every repeat
/// examined after it.
const CALL_LIMIT: u32 = 1000;

/// Rewrites the quantifiers in `ir` that upstream makes possessive, unless
/// `PCRE2_NO_AUTO_POSSESS`, `(*NO_AUTO_POSSESS)` or the optimization flags
/// (`pcre2_set_optimize`) turn the pass off. Only quantifiers' greed
/// changes, so the arena stays well formed.
pub fn run(ir: &mut Ir, options: &CompileOptions) -> (r: Result<(), CompileError>)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
{
    run_width(ir, options, Width::W8)?;
    Ok(())
}

/// [`run`] for the library of `width` (design 4.9), whose rules for
/// classes and characters above 255 differ from the 8-bit library's.
/// `Ok(true)` when upstream's budget of [`CALL_LIMIT`] calls may have run
/// out ([`possessable`]), so that every repeat examined after it may have
/// stayed as it was, and a match pays a call for each of its give-backs
/// (#2240, ABI-029); never on a sequence whose repeats it decides
/// exactly ([`possess_seq`]), the sequence emit's.
pub fn run_width(ir: &mut Ir, options: &CompileOptions, width: Width) -> (r: Result<
    bool,
    CompileError,
>)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
        final(ir).options == old(ir).options,
        same_but_greed(old(ir), final(ir)),
        (forall|j: int| 0 <= j < old(ir).nodes@.len() ==> !(#[trigger] old(ir).nodes@[j].kind is Repeat)) ==> r is Ok,
        possess_seq(old(ir), width) ==> crate::compile::subset::heap_err(r),
        r is Ok && possess_seq(old(ir), width) ==> ir_is_rseq(final(ir)) && ir_rseq_toks(final(ir)) == possessed(
            ir_rseq_toks(old(ir)),
            possess_on(old(ir), options),
        ),
        possess_gseq(old(ir), width) && options.tables is None ==> crate::compile::subset::heap_err(r),
        r is Ok && possess_gseq(old(ir), width) && options.tables is None ==> cg_pcre2_syntax::subset::ir_is_cgseq(final(ir))
            && cg_pcre2_syntax::subset::ir_cgtoks(final(ir)) == crate::compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::ir_cgtoks(old(ir)),
            possess_on(old(ir), options),
        ),
        possess_seq(old(ir), width) ==> !(r matches Ok(true)),
{
    let off = options.options & NO_AUTO_POSSESS != 0 || ir.options.compile & NO_AUTO_POSSESS
        != 0 || options.optimization_flags & OPTIM_AUTO_POSSESS == 0;
    let ghost on = possess_on(&*ir, options);
    // Only a repeat can become possessive.
    if off || !has_repeat(ir) {
        proof {
            if possess_seq(&*ir, width) {
                assert forall|j: int| 0 <= j < ir.nodes@.len() implies ir.nodes@[j] == (if on && decided(&*ir, j) {
                    pnode(ir.nodes@[j])
                } else {
                    ir.nodes@[j]
                }) by {}
                lemma_possess_toks(&*ir, &*ir, on);
            }
            if possess_gseq(&*ir, width) {
                lemma_gseq_same(&*ir, on);
            }
        }
        return Ok(false);
    }
    let tables: &[u8; TABLES_LENGTH] = match &options.tables {
        Some(t) => t,
        None => default_tables(),
    };
    let cx = Cx::new(ir, tables, width, options.tables.is_none())?;
    proof {
        if options.tables is None {
            assert forall|j: int| 0 <= j < 256 implies (#[trigger] cx.ctypes@[j] & CTYPE_DIGIT != 0) == (0x30 <= j <= 0x39) by {
                crate::tables::lemma_default_digit(j);
            }
        }
    }
    let mut spent = false;
    let chosen = possessable(&cx, &mut spent)?;
    proof {
        if possess_seq(old(ir), width) {
            assert(flat_cx(&cx));
        }
    }
    let mut k: usize = 0;
    while k < chosen.len()
        invariant
            ir.wf(),
            same_but_greed(old(ir), ir),
            k <= chosen@.len(),
            on == possess_on(old(ir), options),
            on,
            ir.nodes@.len() == old(ir).nodes@.len(),
            forall|j: int| 0 <= j < ir.nodes@.len() ==> #[trigger] ir.nodes@[j] == (if in_first(chosen@, k as int, j) {
                pnode(old(ir).nodes@[j])
            } else {
                old(ir).nodes@[j]
            }),
        decreases chosen.len() - k,
    {
        let id = chosen[k];
        let ghost before = ir.nodes@;
        if let Some(Node { kind: NodeKind::Repeat(r), .. }) = ir.nodes.get_mut(id.index()) {
            r.greed = Greed::Possessive;
        }
        proof {
            assert forall|j: int| 0 <= j < ir.nodes@.len() && !(#[trigger] old(ir).nodes@[j].kind is Repeat) implies ir.nodes@[j] == old(ir).nodes@[j] by {
                assert(before[j] == old(ir).nodes@[j]);
            }
            assert forall|j: int| 0 <= j < ir.nodes@.len() implies #[trigger] ir.nodes@[j] == (if in_first(chosen@, k + 1, j) {
                pnode(old(ir).nodes@[j])
            } else {
                old(ir).nodes@[j]
            }) by {
                if j == id.spec_index() {
                    assert(chosen@[k as int].spec_index() == j);
                    assert(in_first(chosen@, k + 1, j));
                } else {
                    assert(ir.nodes@[j] == before[j]);
                    if in_first(chosen@, k + 1, j) {
                        let a = choose|a: int| 0 <= a < k + 1 && #[trigger] chosen@[a].spec_index() == j;
                        assert(a < k);
                    }
                    if in_first(chosen@, k as int, j) {
                        let a = choose|a: int| 0 <= a < k && #[trigger] chosen@[a].spec_index() == j;
                        assert(0 <= a < k + 1);
                    }
                }
            }
            assert forall|j: int| 0 <= j < old(ir).nodes@.len() implies (#[trigger] ir.nodes@[j]).options == old(ir).nodes@[j].options by {}
        }
        k += 1;
    }
    proof {
        if possess_seq(old(ir), width) {
            assert(flat_cx(&cx));
            assert forall|j: int| 0 <= j < ir.nodes@.len() implies #[trigger] ir.nodes@[j] == (if on && decided(old(ir), j) {
                pnode(old(ir).nodes@[j])
            } else {
                old(ir).nodes@[j]
            }) by {
                let x = NodeId::spec_new(j as usize);
                NodeId::lemma_index(x, j as usize);
                if in_first(chosen@, chosen@.len() as int, j) {
                    let a = choose|a: int| 0 <= a < chosen@.len() && #[trigger] chosen@[a].spec_index() == j;
                    NodeId::lemma_index(chosen@[a], j as usize);
                    assert(chosen@.contains(x));
                }
                if chosen@.contains(x) {
                    let a = choose|a: int| 0 <= a < chosen@.len() && chosen@[a] == x;
                    assert(in_first(chosen@, chosen@.len() as int, j));
                }
            }
            lemma_possess_toks(old(ir), &*ir, on);
        }
        if possess_gseq(old(ir), width) && options.tables is None {
            assert(*cx.ir == *old(ir));
            assert(gseq_cx(&cx));
            assert(old(ir).root.spec_index() == old(ir).nodes@.len() - 1);
            assert forall|j: int| 0 <= j < ir.nodes@.len() implies #[trigger] ir.nodes@[j] == gwalk::gmod(old(ir).nodes@, true, j) by {
                assert(chosen@.contains(NodeId::spec_new(j as usize)) <==> gdec(cx.ir, j));
                let x = NodeId::spec_new(j as usize);
                NodeId::lemma_index(x, j as usize);
                if in_first(chosen@, chosen@.len() as int, j) {
                    let a = choose|a: int| 0 <= a < chosen@.len() && #[trigger] chosen@[a].spec_index() == j;
                    NodeId::lemma_index(chosen@[a], j as usize);
                    assert(chosen@.contains(x));
                }
                if chosen@.contains(x) {
                    let a = choose|a: int| 0 <= a < chosen@.len() && chosen@[a] == x;
                    assert(in_first(chosen@, chosen@.len() as int, j));
                }
            }
            gwalk::lemma_gtree(old(ir).nodes@);
            gwalk::lemma_gmod(old(ir).nodes@, ir.nodes@, true);
        }
    }
    Ok(spent)
}

/// The node of piece `t` of `ir`'s root: a `Concat`'s item `t`, or the
/// root itself ([`at_piece`]).
spec fn piece_node(ir: &Ir, t: int) -> int {
    match &ir.nodes@[ir.root.spec_index() as int].kind {
        NodeKind::Concat(items) => items@[t].spec_index() as int,
        _ => ir.root.spec_index() as int,
    }
}

/// How many pieces `ir`'s root has ([`at_piece`]).
spec fn piece_count(ir: &Ir) -> int {
    match &ir.nodes@[ir.root.spec_index() as int].kind {
        NodeKind::Concat(items) => items@.len() as int,
        NodeKind::Empty => 0,
        _ => 1,
    }
}

/// Piece `t` of `ir`'s root is a repeat node.
spec fn piece_rep(ir: &Ir, t: int) -> bool {
    0 <= piece_node(ir, t) < ir.nodes@.len() && ir.nodes@[piece_node(ir, t)].kind is Repeat
}

/// The repeat nodes among the first `t` pieces of `ir`'s root.
spec fn reps_nodes(ir: &Ir, t: int) -> int
    decreases t,
{
    if t <= 0 {
        0
    } else {
        reps_nodes(ir, t - 1) + if piece_rep(ir, t - 1) {
            1int
        } else {
            0int
        }
    }
}

/// Node `x` is a repeat among the first `t` pieces of `ir`'s root whose
/// bit of `m` is set, at its rank among the repeats.
spec fn marked(ir: &Ir, m: u64, t: int, x: int) -> bool {
    exists|s: int| 0 <= s < t && #[trigger] piece_node(ir, s) == x && piece_rep(ir, s) && crate::direct::bit(m, reps_nodes(ir, s))
}

/// Makes possessive the repeats among the pieces of `ir`'s root whose bit
/// of `mask` is set, the `i`th repeat's bit `i`, when it has `n`
/// repeats; false, leaving it as it was, when it has not. For a sequence
/// whose possessed tokens `mask` gives ([`crate::direct::mask_is`]), that
/// is auto-possessification's ([`run_width`]), from the direct emit's
/// decisions ([`crate::direct::compile_possess`]).
pub(crate) fn set_possessive(ir: &mut Ir, mask: u64, n: u32, Ghost(on): Ghost<bool>) -> (r: bool)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
        final(ir).options == old(ir).options,
        same_but_greed(old(ir), final(ir)),
        !r ==> *final(ir) == *old(ir),
        r && ir_is_rseq(old(ir)) && crate::direct::mask_is(possessed(ir_rseq_toks(old(ir)), on), Some((mask, n))) ==> ir_is_rseq(final(ir))
            && ir_rseq_toks(final(ir)) == possessed(ir_rseq_toks(old(ir)), on),
{
    let root = ir.root.index();
    if root >= ir.nodes.len() {
        return false;
    }
    let count = match &ir.nodes[root].kind {
        NodeKind::Concat(items) => items.len(),
        NodeKind::Empty => 0,
        _ => 1,
    };
    // The repeats are counted first, so that a mask for some other
    // sequence changes nothing.
    let mut reps: u32 = 0;
    let mut t: usize = 0;
    while t < count
        invariant
            count == piece_count(&*ir),
            0 <= root < ir.nodes@.len(),
            root == ir.root.spec_index(),
            t <= count,
            reps <= n,
        decreases count - t,
    {
        let x = match &ir.nodes[root].kind {
            NodeKind::Concat(items) => items[t].index(),
            _ => root,
        };
        if let Some(Node { kind: NodeKind::Repeat(_), .. }) = ir.nodes.get(x) {
            if reps == n {
                return false;
            }
            reps += 1;
        }
        t += 1;
    }
    if reps != n {
        return false;
    }
    let ghost a = *ir;
    let mut k: usize = 0;
    let mut t: usize = 0;
    while t < count
        invariant
            a.wf(),
            a == *old(ir),
            ir.wf(),
            ir.options == a.options,
            same_but_greed(&a, &*ir),
            count == piece_count(&a),
            0 <= root < ir.nodes@.len(),
            root == a.root.spec_index(),
            t <= count,
            k <= t,
            k == reps_nodes(&a, t as int),
            forall|x: int| 0 <= x < ir.nodes@.len() ==> #[trigger] ir.nodes@[x] == (if marked(&a, mask, t as int, x) {
                pnode(a.nodes@[x])
            } else {
                a.nodes@[x]
            }),
        decreases count - t,
    {
        let x = match &ir.nodes[root].kind {
            NodeKind::Concat(items) => items[t].index(),
            _ => root,
        };
        proof {
            assert(x == piece_node(&a, t as int));
        }
        let ghost before = ir.nodes@;
        let set = k < 64 && mask & (1u64 << (k as u64)) != 0;
        proof {
            if k < 64 {
                crate::direct::lemma_bit_test(mask, k as u64);
            }
            assert(set == crate::direct::bit(mask, k as int));
        }
        let mut rep = false;
        if let Some(Node { kind: NodeKind::Repeat(r), .. }) = ir.nodes.get_mut(x) {
            if set {
                r.greed = Greed::Possessive;
            }
            rep = true;
        }
        proof {
            assert(rep == piece_rep(&a, t as int)) by {
                if x < a.nodes@.len() {
                    assert((before[x as int].kind is Repeat) == (a.nodes@[x as int].kind is Repeat));
                }
            }
            assert forall|y: int| 0 <= y < ir.nodes@.len() implies #[trigger] ir.nodes@[y] == (if marked(&a, mask, t + 1, y) {
                pnode(a.nodes@[y])
            } else {
                a.nodes@[y]
            }) by {
                if marked(&a, mask, t as int, y) {
                    let s = choose|s: int| 0 <= s < t && #[trigger] piece_node(&a, s) == y && piece_rep(&a, s) && crate::direct::bit(mask, reps_nodes(&a, s));
                    assert(marked(&a, mask, t + 1, y));
                }
                if y == x && rep && set {
                    assert(marked(&a, mask, t + 1, y));
                } else if y != x {
                    assert(ir.nodes@[y] == before[y]);
                    if marked(&a, mask, t + 1, y) {
                        let s = choose|s: int| 0 <= s < t + 1 && #[trigger] piece_node(&a, s) == y && piece_rep(&a, s) && crate::direct::bit(mask, reps_nodes(&a, s));
                        assert(s != t);
                        assert(marked(&a, mask, t as int, y));
                    }
                } else if marked(&a, mask, t + 1, y) {
                    let s = choose|s: int| 0 <= s < t + 1 && #[trigger] piece_node(&a, s) == y && piece_rep(&a, s) && crate::direct::bit(mask, reps_nodes(&a, s));
                    if s == t {
                        assert(rep && set);
                    }
                    assert(marked(&a, mask, t as int, y));
                }
            }
            assert(reps_nodes(&a, t + 1) == reps_nodes(&a, t as int) + if piece_rep(&a, t as int) { 1int } else { 0int });
        }
        if rep {
            k += 1;
        }
        t += 1;
    }
    proof {
        if ir_is_rseq(&a) && crate::direct::mask_is(possessed(ir_rseq_toks(&a), on), Some((mask, n))) {
            lemma_marked_decided(&a, &*ir, mask, n, on);
        }
    }
    true
}

/// A sequence whose repeats are made possessive where a mask of its
/// possessed tokens says ([`set_possessive`]) is the possessed sequence.
proof fn lemma_marked_decided(a: &Ir, b: &Ir, mask: u64, n: u32, on: bool)
    requires
        a.wf(),
        ir_is_rseq(a),
        b.nodes@.len() == a.nodes@.len(),
        b.root == a.root,
        crate::direct::mask_is(possessed(ir_rseq_toks(a), on), Some((mask, n))),
        forall|x: int| 0 <= x < b.nodes@.len() ==> #[trigger] b.nodes@[x] == (if marked(a, mask, piece_count(a), x) {
            pnode(a.nodes@[x])
        } else {
            a.nodes@[x]
        }),
    ensures
        ir_is_rseq(b),
        ir_rseq_toks(b) == possessed(ir_rseq_toks(a), on),
{
    let ts = ir_rseq_toks(a);
    let pts = possessed(ts, on);
    let c = piece_count(a);
    assert(ts.len() == c);
    // A piece is a repeat node just where its token is a repeat, so the
    // ranks agree.
    assert forall|t: int| 0 <= t < c implies #[trigger] piece_rep(a, t) == (pts[t] is Rep) && at_piece(a, piece_node(a, t), t) by {
        assert(at_piece(a, piece_node(a, t), t));
        lemma_piece_rep(a, piece_node(a, t), t);
    }
    assert forall|t: int| 0 <= t <= c implies #[trigger] reps_nodes(a, t) == crate::direct::reps_before(pts, t) by {
        lemma_reps_nodes(a, pts, t);
    }
    assert forall|x: int| 0 <= x < a.nodes@.len() implies #[trigger] b.nodes@[x] == (if on && decided(a, x) {
        pnode(a.nodes@[x])
    } else {
        a.nodes@[x]
    }) by {
        if marked(a, mask, c, x) {
            let s = choose|s: int| 0 <= s < c && #[trigger] piece_node(a, s) == x && piece_rep(a, s) && crate::direct::bit(mask, reps_nodes(a, s));
            assert(at_piece(a, x, s));
            lemma_piece_rep(a, x, s);
            assert(pts[s] is Rep);
            assert(crate::direct::rep_poss(pts[s]));
            if !(on && decided(a, x)) {
                assert(!(on && chosen_at(ts, s))) by {
                    if on && chosen_at(ts, s) {
                        assert(decided(a, x));
                    }
                }
                assert(pnode(a.nodes@[x]) == a.nodes@[x]);
            }
        } else if on && decided(a, x) {
            let s = choose|s: int| #[trigger] at_piece(a, x, s) && chosen_at(ts, s);
            lemma_piece_rep(a, x, s);
            assert(piece_node(a, s) == x);
            assert(crate::direct::rep_poss(pts[s]));
            assert(marked(a, mask, c, x));
        }
    }
    lemma_possess_toks(a, b, on);
}

/// The repeat nodes among a sequence's first `t` pieces are its possessed
/// tokens' repeats before `t`.
proof fn lemma_reps_nodes(a: &Ir, pts: Seq<Tok>, t: int)
    requires
        0 <= t <= piece_count(a),
        forall|s: int| 0 <= s < piece_count(a) ==> #[trigger] piece_rep(a, s) == (pts[s] is Rep),
    ensures
        reps_nodes(a, t) == crate::direct::reps_before(pts, t),
    decreases t,
{
    if t > 0 {
        lemma_reps_nodes(a, pts, t - 1);
        assert(piece_rep(a, t - 1) == (pts[t - 1] is Rep));
    }
}

/// Node `j` of `nodes` repeats an item: a repeat, not an optional group's
/// `)?` ([`cg_pcre2_syntax::subset::igopt_at`]).
spec fn irep(nodes: Seq<Node>, j: int) -> bool {
    nodes[j].kind is Repeat && !cg_pcre2_syntax::subset::igopt_at(nodes, j)
}

/// How many of the first `k` of `nodes` repeat an item ([`irep`]).
spec fn icount(nodes: Seq<Node>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        icount(nodes, k - 1) + if irep(nodes, k - 1) {
            1int
        } else {
            0int
        }
    }
}

/// Node `x` of `a` under the mask `m` of its item repeats: one whose bit,
/// at its rank among them ([`icount`]), is set made possessive.
spec fn gmark(a: Seq<Node>, m: u64, x: int) -> Node {
    if irep(a, x) && crate::direct::bit(m, icount(a, x)) {
        pnode(a[x])
    } else {
        a[x]
    }
}

/// Fewer nodes repeat no more items ([`icount`]).
proof fn lemma_icount_mono(nodes: Seq<Node>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        icount(nodes, i) <= icount(nodes, j),
    decreases j - i,
{
    if i < j {
        lemma_icount_mono(nodes, i, j - 1);
    }
}

/// Nodes that repeat no item are their own marking by any mask.
proof fn lemma_icount_none(nodes: Seq<Node>, m: u64)
    requires
        icount(nodes, nodes.len() as int) == 0,
    ensures
        gwalk::gmarked(nodes, nodes, m),
{
    assert forall|e: int| 0 <= e < nodes.len() implies #[trigger] nodes[e] == gmark(nodes, m, e) by {
        lemma_icount_mono(nodes, 0, e);
        lemma_icount_mono(nodes, e + 1, nodes.len() as int);
    }
}

/// Whether node `x` of `nodes` repeats an item ([`irep`]).
fn item_repeat(nodes: &Vec<Node>, x: usize) -> (r: bool)
    requires
        x < nodes@.len(),
    ensures
        r == irep(nodes@, x as int),
{
    match &nodes[x].kind {
        NodeKind::Repeat(r) => !(x > 0 && r.child.index() == x - 1 && r.min == 0 && matches!(r.max, Some(1))
            && matches!(r.greed, Greed::Greedy) && matches!(nodes[x - 1].kind, NodeKind::Group(_) | NodeKind::Capture { .. })),
        _ => false,
    }
}

/// [`set_possessive`] for a pattern of alternatives and groups: makes
/// possessive the repeats of an item (an optional group's `)?` never)
/// whose bit of `mask` is set, the `i`th such repeat in node order its
/// bit `i`, when there are `n` of them; false, leaving `ir` as it was,
/// when there are not. For a pattern whose possessed elements `mask`
/// gives ([`crate::direct::grp::gmask_is`]), it is true, as the pattern
/// has `n` item repeats ([`gwalk::lemma_gcount`]), and the result is
/// auto-possessification's ([`run_width`]), from the grouped direct
/// emit's decisions, read off its program
/// ([`crate::direct::grp_mask::mask_of`]).
pub(crate) fn set_possessive_g(ir: &mut Ir, mask: u64, n: u32, Ghost(on): Ghost<bool>) -> (r: bool)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
        final(ir).options == old(ir).options,
        same_but_greed(old(ir), final(ir)),
        !r ==> *final(ir) == *old(ir),
        r && cg_pcre2_syntax::subset::ir_is_cgseq(old(ir)) && crate::direct::grp::gmask_is(
            crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(old(ir)), on),
            Some((mask, n)),
        ) ==> cg_pcre2_syntax::subset::ir_is_cgseq(final(ir)) && cg_pcre2_syntax::subset::ir_cgtoks(final(ir))
            == crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(old(ir)), on),
        cg_pcre2_syntax::subset::ir_is_cgseq(old(ir)) && crate::direct::grp::gmask_is(
            crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(old(ir)), on),
            Some((mask, n)),
        ) ==> r,
{
    let len = ir.nodes.len();
    // Whether the mask is that of this pattern's possessed elements, when
    // the setter must take it: then it has `n` item repeats.
    let ghost fits = cg_pcre2_syntax::subset::ir_is_cgseq(ir) && crate::direct::grp::gmask_is(
        crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(ir), on),
        Some((mask, n)),
    );
    proof {
        if fits {
            gwalk::lemma_gcount(ir.nodes@, mask, n, on);
        }
    }
    // The repeats are counted first, so that a mask for some other
    // pattern changes nothing.
    let mut reps: u32 = 0;
    let mut x: usize = 0;
    while x < len
        invariant
            *ir == *old(ir),
            len == ir.nodes@.len(),
            x <= len,
            reps <= n,
            reps == icount(ir.nodes@, x as int),
            fits ==> icount(ir.nodes@, len as int) == n,
        decreases len - x,
    {
        if item_repeat(&ir.nodes, x) {
            if reps == n {
                proof {
                    lemma_icount_mono(ir.nodes@, x as int + 1, len as int);
                }
                return false;
            }
            reps += 1;
        }
        x += 1;
    }
    if reps != n {
        return false;
    }
    if n == 0 {
        // No item repeats, so no node to mark.
        proof {
            lemma_icount_none(ir.nodes@, mask);
            if fits {
                gwalk::lemma_gmark(ir.nodes@, ir.nodes@, mask, n, on);
            }
        }
        return true;
    }
    let ghost a = *ir;
    let mut k: usize = 0;
    let mut x: usize = 0;
    while x < len
        invariant
            a.wf(),
            a == *old(ir),
            ir.wf(),
            ir.options == a.options,
            same_but_greed(&a, &*ir),
            len == a.nodes@.len(),
            x <= len,
            k <= x,
            k == icount(a.nodes@, x as int),
            forall|y: int| 0 <= y < len ==> #[trigger] ir.nodes@[y] == (if y < x {
                gmark(a.nodes@, mask, y)
            } else {
                a.nodes@[y]
            }),
        decreases len - x,
    {
        proof {
            assert(ir.nodes@[x as int] == a.nodes@[x as int]);
            if x > 0 {
                assert(ir.nodes@[x - 1] == gmark(a.nodes@, mask, x - 1));
            }
            assert(irep(ir.nodes@, x as int) == irep(a.nodes@, x as int));
        }
        let rep = item_repeat(&ir.nodes, x);
        let set = k < 64 && mask & (1u64 << (k as u64)) != 0;
        proof {
            if k < 64 {
                crate::direct::lemma_bit_test(mask, k as u64);
            }
            assert(set == crate::direct::bit(mask, k as int));
        }
        let ghost before = ir.nodes@;
        if rep && set {
            if let Some(Node { kind: NodeKind::Repeat(r), .. }) = ir.nodes.get_mut(x) {
                r.greed = Greed::Possessive;
            }
        }
        proof {
            assert forall|y: int| 0 <= y < len implies #[trigger] ir.nodes@[y] == (if y < x + 1 {
                gmark(a.nodes@, mask, y)
            } else {
                a.nodes@[y]
            }) by {
                if y != x {
                    assert(ir.nodes@[y] == before[y]);
                }
            }
        }
        if rep {
            k += 1;
        }
        x += 1;
    }
    proof {
        let nodes = ir.nodes@;
        assert(gwalk::gmarked(a.nodes@, nodes, mask));
        if cg_pcre2_syntax::subset::ir_is_cgseq(&a) && crate::direct::grp::gmask_is(
            crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(&a), on),
            Some((mask, n)),
        ) {
            gwalk::lemma_gmark(a.nodes@, nodes, mask, n, on);
        }
    }
    true
}

/// Auto-possessification off, or a pattern with no repeat: such a pattern
/// is its possessed self.
proof fn lemma_gseq_same(ir: &Ir, on: bool)
    requires
        ir.wf(),
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        on ==> forall|j: int| 0 <= j < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[j].kind is Repeat),
    ensures
        cg_pcre2_syntax::subset::ir_cgtoks(ir) == crate::compile::gseq::gpossessed(cg_pcre2_syntax::subset::ir_cgtoks(ir), on),
{
    let es = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    if on {
        gwalk::lemma_gtree(ir.nodes@);
        assert forall|e: int| 0 <= e < ir.nodes@.len() implies #[trigger] ir.nodes@[e] == gwalk::gmod(ir.nodes@, on, e) by {}
        gwalk::lemma_gmod(ir.nodes@, ir.nodes@, on);
    } else {
        assert(crate::compile::gseq::gpossessed(es, on) =~= es);
    }
}

/// Auto-possessification is on for `ir` under `options`: neither
/// `PCRE2_NO_AUTO_POSSESS`, `(*NO_AUTO_POSSESS)` nor the optimization flags
/// turn it off.
pub open spec fn possess_on(ir: &Ir, options: &CompileOptions) -> bool {
    !(options.options & NO_AUTO_POSSESS != 0 || ir.options.compile & NO_AUTO_POSSESS != 0
        || options.optimization_flags & OPTIM_AUTO_POSSESS == 0)
}

/// A sequence ([`ir_is_rseq`]) whose repeats auto-possessification decides
/// exactly ([`run_width`]): in the 8-bit library outside UTF, a node
/// written caselessly as [`cg_pcre2_syntax::subset::case_node`] says, fewer
/// pieces than [`POSSESS_MAX`] and an arena well below `usize`'s range.
pub open spec fn possess_seq(ir: &Ir, width: Width) -> bool {
    &&& ir.wf()
    &&& ir_is_rseq(ir)
    &&& width == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
    &&& ir_rseq_toks(ir).len() < POSSESS_MAX
    &&& ir.nodes@.len() < 0x4000_0000
}

/// A pattern of alternatives and groups
/// ([`cg_pcre2_syntax::subset::ir_is_cgseq`]) whose repeats
/// auto-possessification decides exactly ([`run_width`]): in the 8-bit
/// library outside UTF, a caseless node no class, an arena well below
/// `usize`'s range, and few enough repeats that upstream's 1000 calls are
/// never spent, each repeat taking at most four a node (one for each
/// state of a node a frame may start at).
pub open spec fn possess_gseq(ir: &Ir, width: Width) -> bool {
    &&& ir.wf()
    &&& cg_pcre2_syntax::subset::ir_is_cgseq(ir)
    &&& width == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
    &&& ir.nodes@.len() < 0x4000_0000
    &&& 4 * ir.nodes@.len() * rep_count(ir.nodes@, ir.nodes@.len() as int) < 1000
    &&& !ir.facts.has_recursion
    &&& doll_nl(ir)
}

/// A pattern with `$` has a newline convention whose newlines are all
/// vertical spaces (not `NEWLINE_NUL`): `$` then conflicts with a
/// character before it just when that is a vertical space
/// ([`crate::compile::gseq::doll_apart`]).
pub open spec fn doll_nl(ir: &Ir) -> bool {
    forall|k: int|
        0 <= k < ir.nodes@.len() && ((#[trigger] ir.nodes@[k]).kind matches NodeKind::Assertion(a) && a is Dollar)
            ==> 1 <= ir.newline <= 5
}

/// How many of the first `k` of `nodes` are repeats.
pub open spec fn rep_count(nodes: Seq<Node>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        rep_count(nodes, k - 1) + if nodes[k - 1].kind is Repeat {
            1int
        } else {
            0int
        }
    }
}

/// A pattern of alternatives and groups of `E` elements, `R` of them
/// repeats, with `4 * (2 * E + 1) * R` below 1000, is within
/// [`possess_gseq`]'s call budget: it has at most `2 * E + 1` nodes, and
/// `R` repeat nodes.
pub(crate) proof fn lemma_gseq_budget(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        4 * (2 * cg_pcre2_syntax::subset::ir_cgtoks(ir).len() + 1) * crate::compile::gseq::nrep(
            cg_pcre2_syntax::subset::ir_cgtoks(ir),
        ) < 1000,
    ensures
        4 * ir.nodes@.len() * rep_count(ir.nodes@, ir.nodes@.len() as int) < 1000,
        ir.nodes@.len() <= 2 * cg_pcre2_syntax::subset::ir_cgtoks(ir).len() + 1,
{
    let es = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    gwalk::lemma_gseq_size(ir);
    crate::compile::gseq::lemma_nrep_cat(es, Seq::empty());
    let n = ir.nodes@.len() as int;
    let e = es.len() as int;
    let r = rep_count(ir.nodes@, n);
    assert(4 * n * r <= 4 * (2 * e + 1) * r) by (nonlinear_arith)
        requires
            n <= 2 * e + 1,
            r >= 0,
    ;
}

/// The pattern of `cx` is one [`possess_gseq`] describes, under the
/// default tables' `ctypes` ([`dflt`]).
spec fn gseq_cx(cx: &Cx) -> bool {
    possess_gseq(cx.ir, cx.width) && dflt(cx)
}

/// The `ctypes` of `cx` mark the digits `CTYPE_DIGIT` as the default
/// tables' do, which makes `\d`'s set the `\d` type.
spec fn dflt(cx: &Cx) -> bool {
    forall|j: int| 0 <= j < 256 ==> (#[trigger] cx.ctypes@[j] & CTYPE_DIGIT != 0) == (0x30 <= j <= 0x39)
}

/// Node `k` is a repeat auto-possessification examines ([`rep_cand`]): of
/// an item, an optional group's never.
spec fn gcand(ir: &Ir, k: int) -> bool {
    &&& 0 <= k < ir.nodes@.len()
    &&& ir.nodes@[k].kind is Repeat
    &&& !cg_pcre2_syntax::subset::igopt_at(ir.nodes@, k)
    &&& rep_cand(cg_pcre2_syntax::subset::inode_tok(ir.nodes@, k))
}

/// [`candidate`] takes a node of such a pattern exactly when it is a
/// repeat auto-possessification examines.
proof fn lemma_gcand_iff(cx: &Cx, k: int, node: &Node, out: Option<(Item, bool)>)
    requires
        gseq_cx(cx),
        0 <= k < cx.ir.nodes@.len(),
        *node == cx.ir.nodes@[k],
        cand_post(cx, node, out),
    ensures
        (out is Some) == gcand(cx.ir, k),
{
    gwalk::lemma_gtree(cx.ir.nodes@);
    gwalk::lemma_gkind(cx.ir.nodes@, k);
    if node.kind is Repeat {
        assert(cg_pcre2_syntax::subset::case_node(cx.ir, k - 1));
    }
}

/// One of the first `k` of `cs` is node `j`.
spec fn in_first(cs: Seq<NodeId>, k: int, j: int) -> bool {
    exists|a: int| 0 <= a < k && #[trigger] cs[a].spec_index() == j
}

/// `n` with its greed made possessive, if it is a repeat.
spec fn pnode(n: Node) -> Node {
    match n.kind {
        NodeKind::Repeat(r) => Node { kind: NodeKind::Repeat(cg_pcre2_syntax::ir::Repeat { greed: Greed::Possessive, ..r }), ..n },
        _ => n,
    }
}

/// A sequence whose chosen repeats ([`decided`]) are made possessive is
/// a sequence of the possessed pieces ([`possessed`]).
proof fn lemma_possess_toks(a: &Ir, b: &Ir, on: bool)
    requires
        a.wf(),
        ir_is_rseq(a),
        b.nodes@.len() == a.nodes@.len(),
        b.root == a.root,
        forall|j: int| 0 <= j < a.nodes@.len() ==> #[trigger] b.nodes@[j] == (if on && decided(a, j) { pnode(a.nodes@[j]) } else { a.nodes@[j] }),
    ensures
        ir_is_rseq(b),
        ir_rseq_toks(b) == possessed(ir_rseq_toks(a), on),
{
    let r = a.root.spec_index() as int;
    let ts = ir_rseq_toks(a);
    // A node that is no repeat is as it was; a repeat keeps its child and
    // counts.
    assert forall|j: int| 0 <= j < a.nodes@.len() implies (ir_sitem(&b.nodes@[j]) == ir_sitem(&a.nodes@[j]) && ir_rep_at(b, j)
        == ir_rep_at(a, j)) by {
        assert(b.nodes@[j] == a.nodes@[j] || a.nodes@[j].kind is Repeat);
        if j > 0 {
            assert(b.nodes@[j - 1] == a.nodes@[j - 1] || a.nodes@[j - 1].kind is Repeat);
        }
    }
    assert forall|j: int| 0 <= j < a.nodes@.len() implies #[trigger] ir_piece_at(b, j) == ir_piece_at(a, j) by {}
    // The token of a piece at `t` is its possessed token.
    assert forall|t: int, x: int| #[trigger] at_piece(a, x, t) implies node_tok(b, x) == (if on && chosen_at(ts, t) {
        possessive(ts[t])
    } else {
        ts[t]
    }) by {
        lemma_piece_rep(a, x, t);
        assert(decided(a, x) == chosen_at(ts, t)) by {
            if decided(a, x) {
                let s = choose|s: int| #[trigger] at_piece(a, x, s) && chosen_at(ts, s);
                lemma_pos_order(a, x, t, x, s);
            }
        }
        if a.nodes@[x].kind is Repeat {
            let c = x - 1;
            assert(ir_rep_at(a, x));
            assert(b.nodes@[c] == a.nodes@[c]);
        }
    }
    match &a.nodes@[r].kind {
        NodeKind::Concat(items) => {
            assert(b.nodes@[r] == a.nodes@[r]);
            assert forall|j: int| 0 <= j < items@.len() implies #[trigger] ir_piece_at(b, items@[j].spec_index() as int) by {
                assert(ir_piece_at(a, items@[j].spec_index() as int));
            }
            assert(ir_pieces(b, items@, r));
            assert forall|t: int| 0 <= t < items@.len() implies ir_rseq_toks(b)[t] == possessed(ts, on)[t] by {
                assert(at_piece(a, items@[t].spec_index() as int, t));
            }
            assert(ir_rseq_toks(b) =~= possessed(ts, on));
        },
        NodeKind::Empty => {
            assert(b.nodes@[r] == a.nodes@[r]);
            assert(ir_rseq_toks(b) =~= possessed(ts, on));
        },
        _ => {
            assert(at_piece(a, r, 0));
            assert(ir_piece_at(b, r));
            if !(a.nodes@[r].kind is Repeat) {
                assert(b.nodes@[r] == a.nodes@[r]);
            }
            assert(ir_rseq_toks(b) =~= possessed(ts, on));
        },
    }
}

/// `b` is `a` with at most some repeats' greed changed: every other node,
/// and every field but the nodes, is as it was, and a repeat is a repeat
/// of the same child, as few and as many times.
pub open spec fn same_but_greed(a: &Ir, b: &Ir) -> bool {
    &&& forall|j: int| 0 <= j < a.nodes@.len() ==> ((#[trigger] b.nodes@[j]).kind is Repeat) == (a.nodes@[j].kind is Repeat)
    &&& forall|j: int| 0 <= j < a.nodes@.len() && a.nodes@[j].kind is Repeat ==> {
        &&& (#[trigger] b.nodes@[j]).kind->Repeat_0.child == a.nodes@[j].kind->Repeat_0.child
        &&& b.nodes@[j].kind->Repeat_0.min == a.nodes@[j].kind->Repeat_0.min
        &&& b.nodes@[j].kind->Repeat_0.max == a.nodes@[j].kind->Repeat_0.max
    }
    &&& b.nodes@.len() == a.nodes@.len()
    &&& b.root == a.root
    &&& b.options == a.options
    &&& b.captures == a.captures
    &&& b.names == a.names
    &&& b.newline == a.newline
    &&& b.bsr == a.bsr
    &&& b.limits == a.limits
    &&& b.facts == a.facts
    &&& b.class_shapes@ == a.class_shapes@
    &&& forall|j: int| 0 <= j < a.nodes@.len() && !(#[trigger] a.nodes@[j].kind is Repeat) ==> b.nodes@[j] == a.nodes@[j]
    &&& forall|j: int| 0 <= j < a.nodes@.len() ==> (#[trigger] b.nodes@[j]).options == a.nodes@[j].options
}

/// Auto-possessification changes no link: an arena in which no node has
/// two parents stays one (#1168).
pub(crate) proof fn lemma_greed_tree(a: &Ir, b: &Ir)
    requires
        same_but_greed(a, b),
        cg_pcre2_syntax::ir::tree(a.nodes@),
    ensures
        cg_pcre2_syntax::ir::tree(b.nodes@),
{
    assert forall|k: int| 0 <= k < b.nodes@.len() implies #[trigger] cg_pcre2_syntax::ir::kids(&b.nodes@[k].kind)
        == cg_pcre2_syntax::ir::kids(&a.nodes@[k].kind) by {
        if a.nodes@[k].kind is Repeat {
            assert(b.nodes@[k].kind->Repeat_0.child == a.nodes@[k].kind->Repeat_0.child);
        } else {
            assert(b.nodes@[k] == a.nodes@[k]);
        }
    }
    cg_pcre2_syntax::ir::lemma_tree_kids(a.nodes@, b.nodes@);
}

/// Auto-possessification keeps lowering's normalized class sets
/// (`cg_pcre2_syntax::ir::sets_wf`, #2335): it changes repeats only, and
/// a class node is no repeat.
pub(crate) proof fn lemma_greed_sets(a: &Ir, b: &Ir)
    requires
        same_but_greed(a, b),
        cg_pcre2_syntax::ir::sets_wf(a.nodes@),
    ensures
        cg_pcre2_syntax::ir::sets_wf(b.nodes@),
{
    assert forall|k: int| 0 <= k < b.nodes@.len() implies cg_pcre2_syntax::ir::kind_sets_wf(&(#[trigger] b.nodes@[k]).kind) by {
        if !(a.nodes@[k].kind is Repeat) {
            assert(b.nodes@[k] == a.nodes@[k]);
        }
    }
}

/// Whether `ir` has a repeat node (`any`).
fn has_repeat(ir: &Ir) -> (r: bool)
    ensures
        !r <==> forall|j: int| 0 <= j < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[j].kind is Repeat),
{
    let mut k: usize = 0;
    while k < ir.nodes.len()
        invariant
            k <= ir.nodes@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] ir.nodes@[j].kind is Repeat),
        decreases ir.nodes@.len() - k,
    {
        if matches!(ir.nodes[k].kind, NodeKind::Repeat(_)) {
            return true;
        }
        k += 1;
    }
    false
}

/// Auto-possessification leaves a sequence of items as it is
/// ([`cg_pcre2_syntax::subset::ir_is_seq`]): it has no repeat.
pub proof fn lemma_run_unchanged(a: &Ir, b: &Ir)
    requires
        a.wf(),
        same_but_greed(a, b),
        cg_pcre2_syntax::subset::ir_is_seq(a),
    ensures
        b.nodes@ == a.nodes@,
        cg_pcre2_syntax::subset::ir_is_seq(b),
        cg_pcre2_syntax::subset::ir_seq_kinds(b) == cg_pcre2_syntax::subset::ir_seq_kinds(a),
        cg_pcre2_syntax::subset::ir_seq_toks(b) == cg_pcre2_syntax::subset::ir_seq_toks(a),
{
    lemma_run_no_repeat(a);
    assert(b.nodes@ =~= a.nodes@);
}

/// A sequence of items has no repeat.
pub proof fn lemma_run_no_repeat(a: &Ir)
    requires
        a.wf(),
        cg_pcre2_syntax::subset::ir_is_seq(a),
    ensures
        forall|j: int| 0 <= j < a.nodes@.len() ==> !(#[trigger] a.nodes@[j].kind is Repeat),
{
    assert forall|j: int| 0 <= j < a.nodes@.len() implies !(#[trigger] a.nodes@[j].kind is Repeat) by {
        if j < a.root.spec_index() {
            assert(cg_pcre2_syntax::subset::ir_item(&a.nodes@[j].kind));
        } else {
            assert(j == a.root.spec_index());
        }
    }
}

/// [`collect`]'s record of a sequence's candidates below node `i`: each
/// a piece auto-possessification examines, at its place `ps`, in order;
/// every such piece below `i` among them.
#[verifier::opaque]
spec fn cinv(ir: &Ir, cands: Seq<NodeId>, ps: Seq<int>, i: int) -> bool {
    &&& ps.len() == cands.len()
    &&& forall|a: int| 0 <= a < ps.len() ==> at_piece(ir, (#[trigger] cands[a]).spec_index() as int, ps[a]) && a <= ps[a]
        < ir_rseq_toks(ir).len() && pcand_at(ir, cands[a].spec_index() as int)
    &&& forall|k: int| 0 <= k < i && pcand_at(ir, k) ==> #[trigger] cands.contains(NodeId::spec_new(k as usize))
}

/// No candidate yet.
proof fn lemma_cinv_init(ir: &Ir)
    ensures
        cinv(ir, Seq::empty(), Seq::empty(), 0),
{
    reveal(cinv);
}

/// Node `i`, no piece examined, is no candidate.
proof fn lemma_cinv_skip(ir: &Ir, c: Seq<NodeId>, ps: Seq<int>, i: int)
    requires
        cinv(ir, c, ps, i),
        !pcand_at(ir, i),
    ensures
        cinv(ir, c, ps, i + 1),
{
    reveal(cinv);
    assert forall|k: int| 0 <= k < i + 1 && pcand_at(ir, k) implies #[trigger] c.contains(NodeId::spec_new(k as usize)) by {
        assert(k < i);
    }
}

/// Node `i`, a piece examined, joins the candidates at its place.
proof fn lemma_cinv_push(ir: &Ir, c0: Seq<NodeId>, c1: Seq<NodeId>, ps: Seq<int>, i: int) -> (ps2: Seq<int>)
    requires
        ir_is_rseq(ir),
        cinv(ir, c0, ps, i),
        pcand_at(ir, i),
        c1 == c0.push(NodeId::spec_new(i as usize)),
        forall|a: int| 0 <= a < c0.len() ==> (#[trigger] c0[a]).spec_index() < i,
        0 <= i < usize::MAX,
    ensures
        cinv(ir, c1, ps2, i + 1),
{
    reveal(cinv);
    let ts = ir_rseq_toks(ir);
    let t = choose|t: int| #[trigger] at_piece(ir, i, t) && rep_cand(ts[t]);
    lemma_piece_rep(ir, i, t);
    NodeId::lemma_index(NodeId::spec_new(i as usize), i as usize);
    if ps.len() > 0 {
        lemma_pos_order(ir, c0.last().spec_index() as int, ps.last(), i, t);
        assert(c0.last() == c0[c0.len() - 1]);
    }
    let ps2 = ps.push(t);
    assert forall|a: int| 0 <= a < ps2.len() implies at_piece(ir, (#[trigger] c1[a]).spec_index() as int, ps2[a]) && a
        <= ps2[a] < ts.len() && pcand_at(ir, c1[a].spec_index() as int) by {
        if a < ps2.len() - 1 {
            assert(c1[a] == c0[a]);
        }
    }
    assert forall|k: int| 0 <= k < i + 1 && pcand_at(ir, k) implies #[trigger] c1.contains(NodeId::spec_new(k as usize)) by {
        if k == i {
            assert(c1[c0.len() as int] == NodeId::spec_new(k as usize));
        } else {
            assert(c0.contains(NodeId::spec_new(k as usize)));
            let a = choose|a: int| 0 <= a < c0.len() && c0[a] == NodeId::spec_new(k as usize);
            assert(c1[a] == c0[a]);
        }
    }
    ps2
}

/// All nodes seen: [`collect`]'s promise.
proof fn lemma_cinv_done(ir: &Ir, c: Seq<NodeId>, ps: Seq<int>, n: int)
    requires
        cinv(ir, c, ps, n),
        ir_rseq_toks(ir).len() < POSSESS_MAX,
    ensures
        c.len() < POSSESS_MAX,
        forall|a: int| 0 <= a < c.len() ==> pcand_at(ir, (#[trigger] c[a]).spec_index() as int),
        forall|k: int| 0 <= k < n && pcand_at(ir, k) ==> #[trigger] c.contains(NodeId::spec_new(k as usize)),
{
    reveal(cinv);
    if c.len() > 0 {
        let l = c.len() - 1;
        assert(ps.len() == c.len());
        assert(0 <= l < ps.len());
        assert(at_piece(ir, c[l].spec_index() as int, ps[l]));
        assert(l <= ps[l]);
        assert(ps[l] < ir_rseq_toks(ir).len());
    }
}

/// The repeats of `cx`'s pattern [`candidate`] takes that `tree` reaches, in
/// index order. On a sequence ([`flat_cx`]), exactly the pieces
/// auto-possessification examines ([`pcand_at`]), fewer than
/// [`POSSESS_MAX`]. PW5: its rounds, one per node.
#[verifier::spinoff_prover]
fn collect(cx: &Cx<'_>, tree: &Tree, Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>) -> (r: Result<
    Vec<NodeId>,
    CompileError,
>)
    requires
        cx.ir.wf(),
        tree.inv(cx.ir),
        flat_cx(cx) ==> flat_links(cx.ir, tree.parent@, tree.reachable@, 0),
    ensures
        final(s).n <= old(s).n + cx.ir.nodes@.len(),
        r is Ok ==> final(s).n == old(s).n + cx.ir.nodes@.len(),
        flat_cx(cx) ==> crate::compile::subset::heap_err(r),
        gseq_cx(cx) ==> crate::compile::subset::heap_err(r),
        r matches Ok(c) ==> forall|a: int, b: int| 0 <= a < b < c@.len() ==> (#[trigger] c@[a]).spec_index() < (#[trigger] c@[b]).spec_index(),
        r matches Ok(c) ==> (flat_cx(cx) ==> {
            &&& c@.len() < POSSESS_MAX
            &&& forall|a: int| 0 <= a < c@.len() ==> pcand_at(cx.ir, (#[trigger] c@[a]).spec_index() as int)
            &&& forall|k: int| 0 <= k < cx.ir.nodes@.len() && pcand_at(cx.ir, k) ==> #[trigger] c@.contains(NodeId::spec_new(k as usize))
        }),
        r matches Ok(c) ==> (gseq_cx(cx) && gwalk::glinked(cx.ir, tree) ==> {
            &&& c@.len() <= rep_count(cx.ir.nodes@, cx.ir.nodes@.len() as int)
            &&& forall|a: int| 0 <= a < c@.len() ==> gcand(cx.ir, (#[trigger] c@[a]).spec_index() as int)
            &&& forall|k: int| 0 <= k < cx.ir.nodes@.len() && gcand(cx.ir, k) ==> #[trigger] c@.contains(NodeId::spec_new(k as usize))
        }),
{
    let ir = cx.ir;
    let ghost fc = flat_cx(cx);
    let ghost gc = gseq_cx(cx) && gwalk::glinked(cx.ir, tree);
    let mut candidates: Vec<NodeId> = Vec::new();
    // Each candidate's piece, in order.
    let ghost mut ps: Seq<int> = Seq::empty();
    proof {
        lemma_cinv_init(ir);
    }
    let mut i: usize = 0;
    while i < ir.nodes.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < candidates@.len() ==> (#[trigger] candidates@[a]).spec_index() < (#[trigger] candidates@[b]).spec_index(),
            forall|a: int| 0 <= a < candidates@.len() ==> (#[trigger] candidates@[a]).spec_index() < i,
            i <= ir.nodes@.len(),
            fc == flat_cx(cx),
            tree.inv(ir),
            fc ==> flat_links(ir, tree.parent@, tree.reachable@, 0),
            fc ==> cinv(ir, candidates@, ps, i as int),
            gc == (gseq_cx(cx) && gwalk::glinked(cx.ir, tree)),
            gc ==> forall|a: int| 0 <= a < candidates@.len() ==> gcand(ir, (#[trigger] candidates@[a]).spec_index() as int),
            gc ==> forall|k: int| 0 <= k < i && gcand(ir, k) ==> #[trigger] candidates@.contains(NodeId::spec_new(k as usize)),
            s.n == old(s).n + i,
        decreases ir.nodes.len() - i,
    {
        // PW5: one round per node.
        proof {
            s.n = s.n + 1;
        }
        let node = &ir.nodes[i];
        if tree.reachable(i) {
            let c = candidate(cx, node);
            proof {
                if fc {
                    lemma_cand_iff(cx, tree, i as int, node, c);
                }
                if gc {
                    lemma_gcand_iff(cx, i as int, node, c);
                }
            }
            if c.is_some() {
                let ghost c0 = candidates@;
                try_push(&mut candidates, NodeId::new(i))?;
                proof {
                    if fc {
                        ps = lemma_cinv_push(ir, c0, candidates@, ps, i as int);
                    }
                    if gc {
                        NodeId::lemma_index(NodeId::spec_new(i), i);
                        assert forall|a: int| 0 <= a < candidates@.len() implies gcand(ir, (#[trigger] candidates@[a]).spec_index() as int) by {
                            if a < c0.len() {
                                assert(candidates@[a] == c0[a]);
                            }
                        }
                        assert forall|k: int| 0 <= k < i + 1 && gcand(ir, k) implies #[trigger] candidates@.contains(NodeId::spec_new(k as usize)) by {
                            if k == i {
                                assert(candidates@[c0.len() as int] == NodeId::spec_new(k as usize));
                            } else {
                                assert(c0.contains(NodeId::spec_new(k as usize)));
                                let a = choose|a: int| 0 <= a < c0.len() && c0[a] == NodeId::spec_new(k as usize);
                                assert(candidates@[a] == c0[a]);
                            }
                        }
                    }
                }
            } else {
                proof {
                    if fc {
                        lemma_cinv_skip(ir, candidates@, ps, i as int);
                    }
                }
            }
        } else {
            proof {
                if fc {
                    lemma_cand_reach(cx, tree, i as int);
                    lemma_cinv_skip(ir, candidates@, ps, i as int);
                }
                if gc {
                    assert(tree.reachable@[i as int]);
                }
            }
        }
        i += 1;
    }
    proof {
        if fc {
            lemma_cinv_done(ir, candidates@, ps, i as int);
        }
        if gc {
            assert forall|a: int| 0 <= a < candidates@.len() implies (#[trigger] candidates@[a]).spec_index() < ir.nodes@.len() && ir.nodes@[candidates@[a].spec_index() as int].kind is Repeat by {
                assert(gcand(ir, candidates@[a].spec_index() as int));
            }
            gwalk::lemma_rep_count(ir.nodes@, candidates@, ir.nodes@.len() as int);
        }
    }
    Ok(candidates)
}

/// The repeats of `ir` that upstream would make possessive, without
/// changing anything. On a sequence ([`flat_cx`]) exactly those
/// [`decided`] says, failing only for want of memory. `spent` is set
/// when upstream's budget of [`CALL_LIMIT`] calls may have run out, after
/// which every repeat it examines stays as it was (#2240): this walk's
/// calls and those upstream spends again where two of a walk's paths
/// meet ([`Rewalk`]: upstream walks on from there once for each path,
/// this walk once) reach it, as with `x*` and ten `(?:y?)?` but not
/// nine (#2264). Never on a
/// sequence ([`flat_cx`]), whose walks each take one call.
#[verifier::spinoff_prover]
fn possessable(cx: &Cx<'_>, spent: &mut bool) -> (r: Result<Vec<NodeId>, CompileError>)
    requires
        cx.ir.wf(),
    ensures
        flat_cx(cx) ==> !*final(spent),
        flat_cx(cx) ==> crate::compile::subset::heap_err(r),
        r matches Ok(ch) ==> (flat_cx(cx) ==> forall|x: int|
            0 <= x < cx.ir.nodes@.len() ==> (ch@.contains(NodeId::spec_new(x as usize)) <==> decided(cx.ir, x))),
        gseq_cx(cx) ==> crate::compile::subset::heap_err(r),
        r matches Ok(ch) ==> (gseq_cx(cx) ==> forall|x: int|
            0 <= x < cx.ir.nodes@.len() ==> (ch@.contains(NodeId::spec_new(x as usize)) <==> gdec(cx.ir, x))),
{
    *spent = false;
    let ir = cx.ir;
    let ghost fc = flat_cx(cx);
    let ghost gc = gseq_cx(cx);
    let ghost ts = ir_rseq_toks(ir);
    let ghost n = ir.nodes@.len() as int;
    let ghost rc = rep_count(ir.nodes@, n);
    proof {
        lemma_rseq_ir(ir);
        reveal(gseq_o);
    }
    // PW5: building the tree and collecting the candidates, counted
    // before the sort's and the walks' rounds.
    let tracked mut prep = cg_pcre2_syntax::sort::Steps { n: 0 };
    let tree = Tree::new(ir, Tracked(&mut prep))?;
    proof {
        if gc {
            gwalk::lemma_glinked(ir, &tree);
        }
    }
    let mut candidates = collect(cx, &tree, Tracked(&mut prep))?;
    assert(prep.n <= tree_bound(ir) + ir.nodes@.len());
    let ghost before = candidates@;
    // Upstream scans the bytecode in pattern order, which decides the
    // repeats the call limit cuts off.
    // PW5: the sort's rounds, counted before the walks'.
    let tracked mut sorted = cg_pcre2_syntax::sort::Steps { n: 0 };
    sort_by_start(ir, &mut candidates, Tracked(&mut sorted));
    let ghost sort_steps: int = sorted.n as int;
    proof {
        assert forall|x: NodeId| before.contains(x) <==> candidates@.contains(x) by {
            vstd::seq_lib::to_multiset_contains(before, x);
            vstd::seq_lib::to_multiset_contains(candidates@, x);
        }
        if fc {
            assert forall|a: int| 0 <= a < candidates@.len() implies pcand_at(ir, (#[trigger] candidates@[a]).spec_index() as int) by {
                assert(candidates@.contains(candidates@[a]));
                assert(before.contains(candidates@[a]));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == candidates@[a];
                assert(pcand_at(ir, before[k].spec_index() as int));
            }
        }
        if gc {
            assert forall|a: int| 0 <= a < candidates@.len() implies gcand(ir, (#[trigger] candidates@[a]).spec_index() as int) by {
                assert(candidates@.contains(candidates@[a]));
                assert(before.contains(candidates@[a]));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == candidates@[a];
                assert(gcand(ir, before[k].spec_index() as int));
            }
            assert forall|x: int| 0 <= x < n && gdec(ir, x) implies gcand(ir, x) && candidates@.contains(NodeId::spec_new(x as usize)) by {
                gwalk::lemma_gdec(ir.nodes@, x);
                assert(before.contains(NodeId::spec_new(x as usize)));
            }
        }
    }
    if candidates.is_empty() {
        proof {
            if fc {
                assert forall|x: int| 0 <= x < ir.nodes@.len() implies !decided(ir, x) by {
                    if decided(ir, x) {
                        let t = choose|t: int| #[trigger] at_piece(ir, x, t) && chosen_at(ts, t);
                        assert(pcand_at(ir, x));
                        assert(before.contains(NodeId::spec_new(x as usize)));
                    }
                }
            }
        }
        return Ok(candidates);
    }
    // PW5: building the walker, counted with the tree and the candidates.
    let mut walker = Walker::new(cx, tree, Tracked(&mut prep))?;
    let ghost prep_steps: int = prep.n as int;
    assert(prep_steps <= prep_bound(ir));
    proof {
        if fc {
            lemma_walker_flat(cx, &walker.tree);
        }
    }
    let mut chosen: Vec<NodeId> = Vec::new();
    // The calls upstream spends where two paths of a walk meet
    // (`Walker::possessable`, #2264).
    let mut rw = Rewalk::new(walker.seen.len());
    let mut j: usize = 0;
    // PW5: the walks' rounds so far.
    let ghost mut total: int = 0;
    // In the arena's length (#1168), for an arena in which no node has
    // two parents, as lowering's is.
    let ghost lb = prep_bound(ir) + cg_pcre2_syntax::sort::sort_bound(candidates@.len() as int) + possess_bound(
        ir,
        candidates@.len() as int,
    );
    proof {
        if cg_pcre2_syntax::ir::tree(ir.nodes@) {
            lemma_possess_len(ir, candidates@.len() as int);
        }
    }
    while j < candidates.len()
        invariant
            cg_pcre2_syntax::ir::tree(ir.nodes@) ==> lb <= possess_len_bound(ir, candidates@.len() as int),
            lb == prep_bound(ir) + cg_pcre2_syntax::sort::sort_bound(candidates@.len() as int) + possess_bound(
                ir,
                candidates@.len() as int,
            ),
            walker.inv(),
            walker.ir == ir,
            j <= candidates@.len(),
            0 <= total,
            total + walker.calls_left * kp(ir) <= CALL_LIMIT * kp(ir) + j,
            fc == flat_cx(cx),
            ts == ir_rseq_toks(ir),
            fc ==> walker.flat(),
            fc ==> walker.calls_left == CALL_LIMIT - j && walker.generation == j,
            fc ==> candidates@.len() < POSSESS_MAX,
            fc ==> forall|a: int| 0 <= a < candidates@.len() ==> pcand_at(ir, (#[trigger] candidates@[a]).spec_index() as int),
            fc ==> forall|c: NodeId| #[trigger] chosen@.contains(c) ==> decided(ir, c.spec_index() as int),
            fc ==> forall|a: int| 0 <= a < j && decided(ir, (#[trigger] candidates@[a]).spec_index() as int) ==> chosen@.contains(candidates@[a]),
            gc == gseq_cx(cx),
            n == ir.nodes@.len(),
            rc == rep_count(ir.nodes@, n),
            gc ==> walker.gm(),
            gc ==> walker.calls_left as int >= CALL_LIMIT as int - 4 * n * j,
            gc ==> walker.generation as int <= j,
            gc ==> walker.seen@.len() == 4 * n,
            gc ==> candidates@.len() <= rc && 4 * n * rc < 1000,
            gc ==> forall|a: int| 0 <= a < candidates@.len() ==> gcand(ir, (#[trigger] candidates@[a]).spec_index() as int),
            gc ==> forall|c: NodeId| #[trigger] chosen@.contains(c) ==> gdec(ir, c.spec_index() as int),
            gc ==> forall|a: int| 0 <= a < j && gdec(ir, (#[trigger] candidates@[a]).spec_index() as int) ==> chosen@.contains(candidates@[a]),
            fc ==> rw.extra == 0,
        decreases candidates.len() - j,
    {
        let id = candidates[j];
        let ghost t: int = if fc {
            choose|t: int| #[trigger] at_piece(ir, id.spec_index() as int, t) && rep_cand(ts[t])
        } else {
            0
        };
        let ghost w0 = walker;
        proof {
            if fc {
                assert(pcand_at(ir, id.spec_index() as int));
                walker.lemma_mk_ppre(id, t);
            }
            if gc {
                assert(gcand(ir, id.spec_index() as int));
                assert(4 * n * (j + 1) <= 4 * n * rc) by (nonlinear_arith)
                    requires
                        j + 1 <= rc,
                        n >= 0,
                ;
                assert(4 * n * (j + 1) == 4 * n * j + 4 * n) by (nonlinear_arith);
                assert(rc <= 4 * n * rc) by (nonlinear_arith)
                    requires
                        n >= 1,
                        rc >= 0,
                ;
                assert(walker.gppre(id));
            }
        }
        let (got, Ghost(steps)) = walker.possessable(id, Ghost(Some(t)), Ghost(gc), &mut rw);
        proof {
            total = total + steps;
            lemma_kp_mul(0, walker.calls_left as int, kp(ir) as int);
            // PW5: the tree, the candidates, the walker, the sort and
            // every walk so far, this one included, failed or not.
            assert(prep_steps + sort_steps + total <= prep_bound(ir) + cg_pcre2_syntax::sort::sort_bound(
                candidates@.len() as int,
            ) + possess_bound(ir, candidates@.len() as int));
            assert(cg_pcre2_syntax::ir::tree(ir.nodes@) ==> prep_steps + sort_steps + total <= possess_len_bound(
                ir,
                candidates@.len() as int,
            ));
            if fc {
                walker.lemma_ppost_facts(&w0, got, t);
                lemma_piece_rep(ir, id.spec_index() as int, t);
            }
        }
        let b = got?;
        let ghost c0 = chosen@;
        if b {
            try_push(&mut chosen, id)?;
        }
        proof {
            if fc {
                assert(decided(ir, id.spec_index() as int) == chosen_at(ts, t)) by {
                    if decided(ir, id.spec_index() as int) {
                        let s = choose|s: int| #[trigger] at_piece(ir, id.spec_index() as int, s) && chosen_at(ts, s);
                        lemma_pos_order(ir, id.spec_index() as int, t, id.spec_index() as int, s);
                    }
                }
                assert forall|c: NodeId| #[trigger] chosen@.contains(c) implies decided(ir, c.spec_index() as int) by {
                    if !c0.contains(c) {
                        assert(c == id);
                    }
                }
                assert forall|a: int| 0 <= a < j + 1 && decided(ir, (#[trigger] candidates@[a]).spec_index() as int) implies chosen@.contains(candidates@[a]) by {
                    if a == j {
                        assert(chosen@[chosen@.len() - 1] == id);
                    } else {
                        assert(c0.contains(candidates@[a]));
                        let k = choose|k: int| 0 <= k < c0.len() && c0[k] == candidates@[a];
                        assert(chosen@[k] == c0[k]);
                    }
                }
            }
            if gc {
                assert(4 * n * (j + 1) == 4 * n * j + 4 * n) by (nonlinear_arith);
                assert forall|c: NodeId| #[trigger] chosen@.contains(c) implies gdec(ir, c.spec_index() as int) by {
                    if !c0.contains(c) {
                        assert(c == id);
                    }
                }
                assert forall|a: int| 0 <= a < j + 1 && gdec(ir, (#[trigger] candidates@[a]).spec_index() as int) implies chosen@.contains(candidates@[a]) by {
                    if a == j {
                        assert(chosen@[chosen@.len() - 1] == id);
                    } else {
                        assert(c0.contains(candidates@[a]));
                        let k = choose|k: int| 0 <= k < c0.len() && c0[k] == candidates@[a];
                        assert(chosen@[k] == c0[k]);
                    }
                }
            }
        }
        j += 1;
    }
    proof {
        if fc {
            assert forall|x: int| 0 <= x < ir.nodes@.len() implies (chosen@.contains(NodeId::spec_new(x as usize)) <==> decided(ir, x)) by {
                NodeId::lemma_index(NodeId::spec_new(x as usize), x as usize);
                if decided(ir, x) {
                    let t = choose|t: int| #[trigger] at_piece(ir, x, t) && chosen_at(ts, t);
                    assert(pcand_at(ir, x));
                    assert(before.contains(NodeId::spec_new(x as usize)));
                    assert(candidates@.contains(NodeId::spec_new(x as usize)));
                    let a = choose|a: int| 0 <= a < candidates@.len() && candidates@[a] == NodeId::spec_new(x as usize);
                    assert(decided(ir, candidates@[a].spec_index() as int));
                }
            }
        }
        if gc {
            assert forall|x: int| 0 <= x < ir.nodes@.len() implies (chosen@.contains(NodeId::spec_new(x as usize)) <==> gdec(ir, x)) by {
                NodeId::lemma_index(NodeId::spec_new(x as usize), x as usize);
                if gdec(ir, x) {
                    assert(candidates@.contains(NodeId::spec_new(x as usize)));
                    let a = choose|a: int| 0 <= a < candidates@.len() && candidates@[a] == NodeId::spec_new(x as usize);
                    assert(gdec(ir, candidates@[a].spec_index() as int));
                }
            }
        }
    }
    // The call that would be the last of the budget failed, and so did
    // every walk after it (`Walker::begin`), or upstream's re-walks where
    // two paths met (`Rewalk`) made up the calls left: upstream's
    // `rec_limit` ran out, so it may leave the repeats it examines after
    // as they were, and each pays a match call per give-back (#2264).
    *spent = rw.extra >= walker.calls_left;
    Ok(chosen)
}

/// The pattern of `cx` is a sequence ([`ir_is_rseq`]) whose repeats
/// auto-possessification decides exactly: the 8-bit library outside UTF,
/// a caseless node no class, fewer pieces than [`POSSESS_MAX`] (each repeat one
/// call of upstream's 1000), and an arena well below `usize`'s range.
spec fn flat_cx(cx: &Cx) -> bool {
    &&& cx.ir.wf()
    &&& ir_is_rseq(cx.ir)
    &&& cx.width == Width::W8
    &&& cx.ir.options.compile & UTF == 0
    &&& forall|k: int| 0 <= k < cx.ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(cx.ir, k)
    &&& ir_rseq_toks(cx.ir).len() < POSSESS_MAX
    &&& cx.ir.nodes@.len() < 0x4000_0000
}

/// Node `x` is a piece of the sequence `ir` is that auto-possessification
/// examines ([`rep_cand`]).
spec fn pcand_at(ir: &Ir, x: int) -> bool {
    exists|t: int| #[trigger] at_piece(ir, x, t) && rep_cand(ir_rseq_toks(ir)[t])
}

/// Node `x` is a piece of the sequence `ir` is that auto-possessification
/// makes possessive ([`chosen_at`]).
spec fn decided(ir: &Ir, x: int) -> bool {
    exists|t: int| #[trigger] at_piece(ir, x, t) && chosen_at(ir_rseq_toks(ir), t)
}

/// Pieces of a sequence are in index order, each at one place.
proof fn lemma_pos_order(ir: &Ir, x: int, t: int, y: int, s: int)
    requires
        ir_is_rseq(ir),
        at_piece(ir, x, t),
        at_piece(ir, y, s),
    ensures
        x < y ==> t < s,
        x == y ==> t == s,
{
    let r = ir.root.spec_index() as int;
    if let NodeKind::Concat(items) = &ir.nodes@[r].kind {
        if s < t {
            lemma_items_mono(ir, items@, r, s, t);
        }
        if t < s {
            lemma_items_mono(ir, items@, r, t, s);
        }
    }
}

/// A sequence's tree reaches a node and [`candidate`] takes it exactly
/// for a piece auto-possessification examines.
#[verifier::spinoff_prover]
proof fn lemma_cand_iff(cx: &Cx, t: &Tree, k: int, node: &Node, out: Option<(Item, bool)>)
    requires
        flat_cx(cx),
        t.inv(cx.ir),
        flat_links(cx.ir, t.parent@, t.reachable@, 0),
        0 <= k < cx.ir.nodes@.len(),
        *node == cx.ir.nodes@[k],
        cand_post(cx, node, out),
    ensures
        (t.reachable@[k] && out is Some) == pcand_at(cx.ir, k),
        pcand_at(cx.ir, k) ==> t.reachable@[k],
{
    reveal(flat_links);
    let ir = cx.ir;
    let r = ir.root.spec_index() as int;
    let ts = ir_rseq_toks(ir);
    if t.reachable@[k] && out is Some {
        assert(node.kind is Repeat);
        let pos: int = if k == r {
            0
        } else {
            assert(t.parent@[k] != usize::MAX);
            if ir_rep_at(ir, k + 1) && t.parent@[k] == k + 1 {
                assert(ir_sitem(&ir.nodes@[k]));
                assert(false);
            }
            let items = ir.nodes@[r].kind->Concat_0@;
            choose|j: int| 0 <= j < items.len() && #[trigger] items[j].spec_index() == k
        };
        if k == r {
            assert(!(ir.nodes@[r].kind is Concat));
            assert(!(ir.nodes@[r].kind is Empty));
        }
        assert(at_piece(ir, k, pos));
        lemma_piece_rep(ir, k, pos);
        assert(cg_pcre2_syntax::subset::case_node(ir, k - 1));
        assert(rep_cand(ts[pos]));
    }
    if pcand_at(ir, k) {
        let pos = choose|p: int| #[trigger] at_piece(ir, k, p) && rep_cand(ts[p]);
        lemma_piece_rep(ir, k, pos);
        if k != r {
            let items = ir.nodes@[r].kind->Concat_0@;
            assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, r));
            assert(kids(&ir.nodes@[r].kind)[pos] == items[pos]);
        }
        assert(cg_pcre2_syntax::subset::case_node(ir, k - 1));
    }
}

/// Piece `t` of a sequence, node `x`: its token; a repeat's is of the
/// item just before it.
proof fn lemma_piece_rep(ir: &Ir, x: int, t: int)
    requires
        ir_is_rseq(ir),
        at_piece(ir, x, t),
    ensures
        0 <= t < ir_rseq_toks(ir).len(),
        0 <= x < ir.nodes@.len(),
        ir_rseq_toks(ir)[t] == node_tok(ir, x),
        ir_piece_at(ir, x),
        ir.nodes@[x].kind is Repeat ==> ir_rep_at(ir, x),
{
    let r = ir.root.spec_index() as int;
    if let NodeKind::Concat(items) = &ir.nodes@[r].kind {
        assert(items@[t].spec_index() == x);
        assert(ir_piece_at(ir, items@[t].spec_index() as int));
    }
}

/// A piece auto-possessification examines is reachable in a sequence's
/// tree.
proof fn lemma_cand_reach(cx: &Cx, t: &Tree, k: int)
    requires
        flat_cx(cx),
        t.inv(cx.ir),
        flat_links(cx.ir, t.parent@, t.reachable@, 0),
        0 <= k < cx.ir.nodes@.len(),
    ensures
        pcand_at(cx.ir, k) ==> t.reachable@[k],
{
    reveal(flat_links);
    let ir = cx.ir;
    let r = ir.root.spec_index() as int;
    if pcand_at(ir, k) {
        let pos = choose|p: int| #[trigger] at_piece(ir, k, p) && rep_cand(ir_rseq_toks(ir)[p]);
        if k != r {
            let items = ir.nodes@[r].kind->Concat_0@;
            assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, r));
            assert(kids(&ir.nodes@[r].kind)[pos] == items[pos]);
        }
    }
}

/// A sequence's walker, its tree reaching the root ([`flat_of`]).
proof fn lemma_walker_flat(cx: &Cx, t: &Tree)
    requires
        flat_cx(cx),
        flat_links(cx.ir, t.parent@, t.reachable@, 0),
    ensures
        flat_of(cx.ir, cx.width, t),
{
    reveal(flat_links);
    reveal(flat_of);
}

/// Where node `id` starts in the pattern, 0 past the arena: the key
/// [`sort_by_start`] sorts by.
spec fn start_key(ir: &Ir, id: NodeId) -> int {
    if id.spec_index() < ir.nodes@.len() {
        ir.nodes@[id.spec_index() as int].span.start as int
    } else {
        0
    }
}

/// [`start_key`].
fn start_of(ir: &Ir, id: NodeId) -> (r: usize)
    ensures
        r as int == start_key(ir, id),
{
    match ir.get(id) {
        Some(n) => n.span.start,
        None => 0,
    }
}

/// Repeats by where they start, then by index: the order of a stable sort
/// by start of ids in index order.
struct ByStart<'a> {
    ir: &'a Ir,
}

impl cg_pcre2_syntax::sort::Order<NodeId> for ByStart<'_> {
    closed spec fn le(&self, a: NodeId, b: NodeId) -> bool {
        start_key(self.ir, a) < start_key(self.ir, b) || (start_key(self.ir, a) == start_key(self.ir, b)
            && a.spec_index() <= b.spec_index())
    }

    proof fn lemma_total(&self, a: NodeId, b: NodeId) {
    }

    proof fn lemma_trans(&self, a: NodeId, b: NodeId, c: NodeId) {
    }

    fn lt(&self, a: &NodeId, b: &NodeId) -> bool {
        let (sa, sb) = (start_of(self.ir, *a), start_of(self.ir, *b));
        sa < sb || (sa == sb && a.index() < b.index())
    }
}

/// Sorts repeats by where they start in the pattern, a permutation (a heap
/// sort). The candidates come in index order, and ids that tie in
/// [`ByStart`] are equal, so the order is the one a stable sort by start
/// (`sort_by_key`) gives. PW5: the sort's rounds, at most
/// [`sort_bound`](cg_pcre2_syntax::sort::sort_bound)`(m)` for `m` ids.
fn sort_by_start(ir: &Ir, ids: &mut Vec<NodeId>, Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>)
    requires
        forall|a: int, b: int| 0 <= a < b < old(ids)@.len() ==> (#[trigger] old(ids)@[a]).spec_index() < (#[trigger] old(ids)@[b]).spec_index(),
    ensures
        final(ids)@.len() == old(ids)@.len(),
        final(ids)@.to_multiset() == old(ids)@.to_multiset(),
        cg_pcre2_syntax::sort::sorted_by(&ByStart { ir }, final(ids)@),
        final(s).n <= old(s).n + cg_pcre2_syntax::sort::sort_bound(old(ids)@.len() as int),
{
    cg_pcre2_syntax::sort::heap_sort_counted(&ByStart { ir }, ids.as_mut_slice(), Tracked(s));
}

/// The item a repeat at `node` repeats, and whether it is greedy, if it is
/// one upstream may possessify: a single-character item repeated by `*`,
/// `+`, `?`, `{0,m}` or `{n,m}`/`{n,}` (the part after upstream's
/// `OP_EXACT`), lazy or greedy. Fixed counts are never changed, nor is
/// `\C` where it is `OP_ANYBYTE` ([`item`]).
fn candidate<'a>(cx: &Cx<'a>, node: &'a Node) -> (out: Option<(Item<'a>, bool)>)
    ensures
        cand_post(cx, node, out),
{
    let NodeKind::Repeat(r) = &node.kind else {
        return None;
    };
    if matches!(r.greed, Greed::Possessive) || max_is(r.max, r.min) || max_is(r.max, 0) {
        return None;
    }
    let child = cx.ir.get(r.child)?;
    if !is_char_item(&child.kind) {
        return None;
    }
    Some((item(cx, child)?, matches!(r.greed, Greed::Greedy)))
}

/// What [`candidate`] gives for a repeat of an item of a sequence: an
/// item exactly when it is neither possessive nor of a fixed count, the
/// item of its child's token, and its greed; for a repeat of anything but
/// a one-character item, none.
spec fn cand_post<'a>(cx: &Cx<'a>, node: &'a Node, out: Option<(Item<'a>, bool)>) -> bool {
    match node.kind {
        NodeKind::Repeat(r) => (r.child.spec_index() < cx.ir.nodes@.len() && !char_kind(&cx.ir.nodes@[r.child.spec_index() as int].kind)
            ==> out is None) && (r.child.spec_index() < cx.ir.nodes@.len() && snode(cx, &cx.ir.nodes@[r.child.spec_index() as int]) ==> {
            &&& (out is Some) == (r.greed != Greed::Possessive && r.max != Some(r.min) && r.max != Some(0u32))
            &&& match out {
                Some((it, g)) => sitem(it, cg_pcre2_syntax::subset::ntok(cx.ir.nodes@[r.child.spec_index() as int])) && (dflt(cx)
                    ==> sdoll(it, cg_pcre2_syntax::subset::ntok(cx.ir.nodes@[r.child.spec_index() as int]))) && g == (r.greed
                    == Greed::Greedy) && (ir_sitem(&cx.ir.nodes@[r.child.spec_index() as int]) ==> sitem(
                    it,
                    tok_of(cx.ir.nodes@[r.child.spec_index() as int].kind),
                )),
                None => true,
            }
        }),
        _ => out is None,
    }
}

/// Whether a repeat's most is `n` (`max == Some(n)`).
fn max_is(max: Option<u32>, n: u32) -> (r: bool)
    ensures
        r == (max == Some(n)),
{
    match max {
        Some(m) => m == n,
        None => false,
    }
}

/// The pattern, the library it is compiled for and the character tables.
#[derive(Debug)]
struct Cx<'a> {
    ir: &'a Ir,
    width: Width,
    /// The tables' `ctypes`, which give `\d`, `\s` and `\w` outside a
    /// class.
    ctypes: [u8; 256],
    /// The tables' `fcc` (other case below 256).
    fcc: [u8; 256],
    /// The tables are the default ones, so `ctypes` is theirs
    /// ([`default_ctypes`]).
    default: bool,
}

/// `ctypes` is the default tables' (`crate::tables::default_block`).
/// Opaque, so the proofs about a `Cx` do not unfold it.
#[verifier::opaque]
spec fn default_ctypes(ctypes: [u8; 256]) -> bool {
    forall|j: int| 0 <= j < 256 ==> #[trigger] ctypes@[j] == crate::tables::default_block()[CTYPES_OFFSET + j]
}

/// The 256-byte table at `offset` in a tables block; an internal error if
/// the block is too short for it.
fn table256(tables: &[u8; TABLES_LENGTH], offset: usize) -> (r: Result<[u8; 256], CompileError>)
    ensures
        offset + 256 <= TABLES_LENGTH ==> r is Ok,
        r matches Ok(t) ==> forall|j: int| 0 <= j < 256 ==> #[trigger] t@[j] == tables@[offset + j],
{
    let mut out = [0u8; 256];
    let mut k: usize = 0;
    while k < 256
        invariant
            k <= 256,
            forall|j: int| 0 <= j < k ==> #[trigger] out@[j] == tables@[offset + j],
        decreases 256 - k,
    {
        let Some(i) = offset.checked_add(k) else {
            return Err(internal());
        };
        let Some(&b) = tables.get(i) else {
            return Err(internal());
        };
        out[k] = b;
        k += 1;
    }
    Ok(out)
}

impl<'a> Cx<'a> {
    /// The `ctypes` of default tables are theirs.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.default ==> default_ctypes(self.ctypes)
    }

    fn new(ir: &'a Ir, tables: &[u8; TABLES_LENGTH], width: Width, default: bool) -> (r: Result<Cx<'a>, CompileError>)
        requires
            default ==> tables@ == crate::tables::default_block(),
        ensures
            r matches Ok(c) ==> c.ir == ir,
            r is Ok,
            r matches Ok(c) ==> c.width == width,
            r matches Ok(c) ==> forall|j: int| 0 <= j < 256 ==> #[trigger] c.ctypes@[j] == tables@[CTYPES_OFFSET + j],
            r matches Ok(c) ==> (c.default ==> default_ctypes(c.ctypes)),
    {
        let ctypes = table256(tables, CTYPES_OFFSET)?;
        let fcc = table256(tables, FCC_OFFSET)?;
        proof {
            reveal(default_ctypes);
        }
        Ok(Cx { ir, width, ctypes, fcc, default })
    }

    /// The other case `get_chr_property_list()` gives a caseless
    /// character that lowering left caseful: outside UTF and UCP mode the
    /// wide libraries' characters above 255 match caselessly only as
    /// themselves, but upstream's list still holds `UCD_OTHERCASE`.
    fn hidden_other_case(&self, node: &Node, c: u32) -> (r: Option<u32>)
        ensures
            self.width == Width::W8 ==> r is None,
    {
        let compile = node.options.compile;
        let plain = self.ir.options.compile & (UTF | UCP) == 0;
        if self.width == Width::W8 || !plain || compile & CASELESS == 0 || c < 256 {
            return None;
        }
        cg_pcre2_unicode::case::other_case(c).filter(|o: &u32| *o != c)
    }
}

/// Whether a node is one upstream compiles to a single-character opcode
/// that a repeat folds into (`OP_STAR`, `OP_TYPESTAR`, `OP_CRSTAR`, ...).
fn is_char_item(kind: &NodeKind) -> (r: bool)
    ensures
        r == char_kind(kind),
{
    matches!(
        kind,
        NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline
            | NodeKind::AnyCodeUnit
            | NodeKind::AnyNewline
            | NodeKind::ExtendedGrapheme
    )
}

} // verus!

verus! {

// ---- Items ----

/// Upstream's opcodes for character types and the assertions
/// `compare_opcodes()` accepts, in opcode order: the index into
/// [`AUTOPOSSTAB`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    NotDigit = 0,
    Digit = 1,
    NotSpace = 2,
    Space = 3,
    NotWord = 4,
    Word = 5,
    /// `.` without dotall, `\N`
    Any = 6,
    /// `.` with dotall, `\p{Any}`, `[^]`
    AllAny = 7,
    /// `\R`
    AnyNl = 11,
    NotHSpace = 12,
    HSpace = 13,
    NotVSpace = 14,
    VSpace = 15,
    /// `\X`
    ExtUni = 16,
    /// `\Z`
    Eodn = 17,
    /// `\z`
    Eod = 18,
    /// `$`
    Doll = 19,
    /// `$` in multiline mode
    DollM = 20,
}

/// Upstream's `autoposstab`: whether a repeated type (row) can be
/// possessified before another type (column). Columns 8 to 10 (`\C`, `\P`,
/// `\p`) are never 1; properties are compared separately. The VM's
/// decoded repeats read it too (`vm::verify::declined_at`, #2240).
pub(crate) const AUTOPOSSTAB: [[u8; 21]; 17] = [
    // \D \d \S \s \W \w  . .+ \C \P \p \R \H \h \V \v \X \Z \z  $ $M
    [
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // \D
    [
        1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1,
    ], // \d
    [
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1,
    ], // \S
    [
        0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // \s
    [
        0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // \W
    [
        0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1,
    ], // \w
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // .
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // .+
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // \C
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ], // \P
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ], // \p
    [
        0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0,
    ], // \R
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0,
    ], // \H
    [
        0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0,
    ], // \h
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0,
    ], // \V
    [
        0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0,
    ], // \v
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    ], // \X
];

/// Upstream's property types (`PT_*`), the index into [`PROPPOSSTAB`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pt {
    Lamp = 0,
    Gc = 1,
    Pc = 2,
    Sc = 3,
    Scx = 4,
    Alnum = 5,
    Space = 6,
    PxSpace = 7,
    Word = 8,
    Ucnc = 10,
    BidiCl = 11,
    Bool = 12,
}

/// Upstream's `propposstab`: how two adjacent property items are compared
/// (the codes are explained in [`compare_props`]). Row and column 9
/// (`PT_CLIST`) are never used: caseless sets are character lists here.
const PROPPOSSTAB: [[u8; 13]; 13] = [
    // LAMP GC PC SC SCX ALNUM SPACE PXSPACE WORD CLIST UCNC BIDICL BOOL
    [3, 0, 0, 0, 0, 3, 1, 1, 0, 0, 0, 0, 0],     // LAMP
    [0, 2, 4, 0, 0, 9, 10, 10, 11, 0, 0, 0, 0],  // GC
    [0, 5, 2, 0, 0, 15, 16, 16, 17, 0, 0, 0, 0], // PC
    [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],     // SC
    [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0],     // SCX
    [3, 6, 12, 0, 0, 3, 1, 1, 0, 0, 0, 0, 0],    // ALNUM
    [1, 7, 13, 0, 0, 1, 3, 3, 1, 0, 0, 0, 0],    // SPACE
    [1, 7, 13, 0, 0, 1, 3, 3, 1, 0, 0, 0, 0],    // PXSPACE
    [0, 8, 14, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0],    // WORD
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],     // CLIST
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],     // UCNC
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],     // BIDICL
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],     // BOOL
];

/// Upstream's `catposstab`: 1 when a particular category (column) is not
/// in a general category (row).
const CATPOSSTAB: [[u8; 30]; 7] = [
    // Cc Cf Cn Co Cs Ll Lm Lo Lt Lu Mc Me Mn Nd Nl No Pc Pd Pe Pf Pi Po Ps Sc Sk Sm So Zl Zp Zs
    [
        0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ], // C
    [
        1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ], // L
    [
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ], // M
    [
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ], // N
    [
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1,
    ], // P
    [
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1,
    ], // S
    [
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0,
    ], // Z
];

/// Upstream's `posspropstab`: for ALNUM, SPACE/PXSPACE and WORD, two
/// general categories they always cover, then a general and a particular
/// category that hold some of their characters.
exec const POSSPROPSTAB: [[u8; 4]; 3] = [
    [
        CategoryGroup::L as u8,
        CategoryGroup::N as u8,
        CategoryGroup::N as u8,
        GeneralCategory::Nl as u8,
    ],
    [
        CategoryGroup::Z as u8,
        CategoryGroup::Z as u8,
        CategoryGroup::C as u8,
        GeneralCategory::Cc as u8,
    ],
    [
        CategoryGroup::L as u8,
        CategoryGroup::N as u8,
        CategoryGroup::P as u8,
        GeneralCategory::Po as u8,
    ],
];

/// The characters upstream's `HSPACE_LIST` and `VSPACE_LIST` hold.
// Verus needs the lifetime spelled out.
#[allow(clippy::redundant_static_lifetimes)]
exec const HSPACE: &'static [(u32, u32)]
    ensures
        HSPACE@.len() == 9,
        HSPACE@[0] == (0x09u32, 0x09u32),
{
    &[
        (0x09, 0x09),
        (0x20, 0x20),
        (0xa0, 0xa0),
        (0x1680, 0x1680),
        (0x180e, 0x180e),
        (0x2000, 0x200a),
        (0x202f, 0x202f),
        (0x205f, 0x205f),
        (0x3000, 0x3000),
    ]
}
#[allow(clippy::redundant_static_lifetimes)]
exec const VSPACE: &'static [(u32, u32)]
    ensures
        VSPACE@.len() == 3,
        VSPACE@[0] == (0x0au32, 0x0du32),
{
    &[(0x0a, 0x0d), (0x85, 0x85), (0x2028, 0x2029)]
}

/// `c` is in one of `list`'s inclusive ranges, in specifications.
spec fn listed(list: Seq<(u32, u32)>, c: u32) -> bool {
    exists|j: int| 0 <= j < list.len() && (#[trigger] list[j]).0 <= c && c <= list[j].1
}

/// The characters of [`VSPACE`], in specifications: what `\R` can start
/// with.
spec fn vspace(c: u32) -> bool {
    (0x0a <= c && c <= 0x0d) || c == 0x85 || c == 0x2028 || c == 0x2029
}

/// A character the newline convention `nl` (`PCRE2_NEWLINE_*`) makes a
/// newline: CR (1), LF (2), CR or LF (CRLF, 3, and ANYCRLF, 5), every
/// vertical space (ANY, 4), NUL (NUL, 6); for any other value, every
/// vertical space and NUL.
spec fn nl_char(nl: u32, c: u32) -> bool {
    if nl == 1 {
        c == 0x0d
    } else if nl == 2 {
        c == 0x0a
    } else if nl == 3 || nl == 5 {
        c == 0x0d || c == 0x0a
    } else if nl == 4 {
        vspace(c)
    } else if nl == 6 {
        c == 0
    } else {
        vspace(c) || c == 0
    }
}

/// A character `\R` can start with under `bsr` (`PCRE2_BSR_*`): CR or LF
/// under ANYCRLF (2), every vertical space otherwise (the compiler's
/// `Bsr` reads the value the same way).
spec fn bsr_char(bsr: u32, c: u32) -> bool {
    if bsr == 2 {
        c == 0x0d || c == 0x0a
    } else {
        vspace(c)
    }
}

/// A character `.` (not dotall) can match under the newline convention
/// `nl`: any but the convention's newlines, which each are one character
/// under CR, LF, ANY, ANYCRLF and NUL. Under CRLF a CR or an LF alone is
/// not a newline, so `.` can match every character, as it is taken to for
/// any other value.
spec fn dot_char(nl: u32, c: u32) -> bool {
    !((nl == 1 || nl == 2 || nl == 4 || nl == 5 || nl == 6) && nl_char(nl, c))
}

/// [`nl_char`], decided.
fn in_newline(nl: u32, c: u32) -> (r: bool)
    ensures
        r == nl_char(nl, c),
{
    match nl {
        1 => c == 0x0d,
        2 => c == 0x0a,
        3 | 5 => c == 0x0d || c == 0x0a,
        4 => in_vspace(c),
        6 => c == 0,
        _ => in_vspace(c) || c == 0,
    }
}

/// Whether `c` is one of `s` (`s.contains(&c)`).
fn in_slice(s: &[u32], c: u32) -> (r: bool)
    ensures
        r == s@.contains(c),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            forall|j: int| 0 <= j < i ==> s@[j] != c,
        decreases s@.len() - i,
    {
        if s[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `c` is in [`VSPACE`] (`in_list(VSPACE, c)`, written out so that
/// Verus sees the characters).
fn in_vspace(c: u32) -> (r: bool)
    ensures
        r == vspace(c),
{
    matches!(c, 0x0a..=0x0d | 0x85 | 0x2028..=0x2029)
}

/// The characters of [`HSPACE`], in specifications.
spec fn hspace(c: u32) -> bool {
    c == 0x09 || c == 0x20 || c == 0xa0 || c == 0x1680 || c == 0x180e || (0x2000 <= c && c <= 0x200a)
        || c == 0x202f || c == 0x205f || c == 0x3000
}

/// Whether `c` is in [`HSPACE`] (`in_list(HSPACE, c)`, written out).
fn in_hspace(c: u32) -> (r: bool)
    ensures
        r == hspace(c),
{
    matches!(c, 0x09 | 0x20 | 0xa0 | 0x1680 | 0x180e | 0x2000..=0x200a | 0x202f | 0x205f | 0x3000)
}

/// Whether `c` is in one of `list`'s inclusive ranges
/// (`list.iter().any(|&(lo, hi)| (lo..=hi).contains(&c))`).
fn in_list(list: &[(u32, u32)], c: u32) -> (r: bool)
    ensures
        r == listed(list@, c),
{
    let mut i: usize = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] list@[j]).0 <= c && c <= list@[j].1),
        decreases list.len() - i,
    {
        let (lo, hi) = list[i];
        if lo <= c && c <= hi {
            return true;
        }
        i += 1;
    }
    false
}

/// How upstream's comparisons see a class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClassKind {
    /// `OP_CLASS`, or `OP_NCLASS` without UTF: a bitmap of 256 characters.
    Bitmap,
    /// `OP_NCLASS` in UTF mode, or `OP_XCLASS` without properties.
    Wide,
    /// `OP_XCLASS` with properties.
    Props,
}

} // verus!

/// The empty class (`\P{Any}`, which upstream compiles as `[]`).
static EMPTY: ClassSet = ClassSet {
    ranges: Vec::new(),
    props: Vec::new(),
    negated: false,
};

verus! {

/// An IR item as upstream's `get_chr_property_list()` describes the opcode
/// it compiles to.
#[allow(inconsistent_fields)]
#[derive(Clone, Copy, Debug)]
enum Item<'a> {
    /// `OP_CHAR`, `OP_CHARI` or a caseless set (`PT_CLIST`): `first` and
    /// `rest` (the other cases), and `hidden`, an other case the IR does
    /// not keep ([`Cx::hidden_other_case`]).
    Chars { first: u32, rest: &'a [u32], hidden: Option<u32> },
    /// `OP_NOT`, `OP_NOTI` or a negated caseless set; the set is the IR's
    /// class, which matches what the opcode matches.
    Not(&'a ClassSet),
    /// A character type or an assertion; `set` is the IR's set for the
    /// types that have one, `nl` the newline convention, which `.`, `$`,
    /// `\Z` and multiline `$` read, and `bsr` what `\R` matches.
    Type { op: Op, set: Option<&'a ClassSet>, nl: u32, bsr: u32 },
    /// `OP_PROP` or `OP_NOTPROP`.
    Prop { pt: Pt, prop: PropItem },
    /// A class.
    Class { set: &'a ClassSet, kind: ClassKind },
}

// ---- AP1: what an item can match ----

/// The sets an item reads are normalized, so [`ClassSet::contains`] is
/// [`ClassSet::spec_contains`].
spec fn item_ok(it: Item) -> bool {
    match it {
        Item::Not(set) => wf(set.ranges@),
        Item::Class { set, .. } => wf(set.ranges@),
        Item::Type { set: Some(set), .. } => wf(set.ranges@) && set.props@.len() == 0,
        Item::Prop { pt, prop } => pt_of(prop.prop) == Some(pt),
        _ => true,
    }
}

/// The characters with which `it` can take part in a match right after a
/// repeat, by the matcher's semantics: the characters an item that
/// consumes one can start with, and for an assertion the characters a
/// repeat would have to give back for it to hold. `$` and `\Z` hold before
/// a final newline and `$` in multiline mode before any newline, so giving
/// back a newline can change their outcome (a newline is a vertical space,
/// or NUL under `NEWLINE_NUL`: [`nl_char`]); `\z` holds only at the end,
/// which giving back never reaches. `\R` starts with a character of the
/// BSR setting ([`bsr_char`]), and `.` matches no newline ([`dot_char`]).
/// A bitmap class (`OP_CLASS`) matches no character above 255.
spec fn conflicts(it: Item, c: u32) -> bool {
    match it {
        Item::Chars { first, rest, hidden } => c == first || rest@.contains(c) || hidden == Some(c),
        Item::Not(set) => set.spec_contains(c),
        Item::Class { set, kind } => set.spec_contains(c) && (kind == ClassKind::Bitmap ==> c < 256),
        Item::Type { op, set, nl, bsr } => match op {
            Op::Digit
            | Op::NotDigit
            | Op::Space
            | Op::NotSpace
            | Op::Word
            | Op::NotWord
            | Op::HSpace
            | Op::NotHSpace
            | Op::VSpace
            | Op::NotVSpace => match set {
                Some(s) => s.spec_contains(c),
                None => true,
            },
            Op::AnyNl => bsr_char(bsr, c),
            Op::Doll | Op::Eodn | Op::DollM => nl_char(nl, c),
            Op::Eod => false,
            Op::Any => dot_char(nl, c),
            Op::AllAny | Op::ExtUni => true,
        },
        Item::Prop { prop, .. } => prop.spec_holds(c),
    }
}

/// AP1's local criterion: no character can take part in both.
spec fn disjoint(base: Item, next: Item) -> bool {
    forall|c: u32| !(#[trigger] conflicts(base, c) && conflicts(next, c))
}

/// [`disjoint`] up to the mode's largest character `max`, which is what
/// two types' sets are compared over.
spec fn disjoint_to(base: Item, next: Item, max: u32) -> bool {
    forall|c: u32| c <= max ==> !(#[trigger] conflicts(base, c) && conflicts(next, c))
}

/// The mode's largest character, in specifications ([`max_char_for`]).
spec fn max_of(ir: &Ir, width: Width) -> u32 {
    if ir.options.compile & UTF != 0 {
        0x10_ffff
    } else {
        match width {
            Width::W8 => 0xff,
            Width::W16 => 0xffff,
            Width::W32 => u32::MAX,
        }
    }
}

/// A node an item can describe matches whole characters: not `\C` where a
/// code unit is less than a character (UTF-8 and UTF-16), which matches
/// part of one (#362).
spec fn char_based(ir: &Ir, width: Width, node: &Node) -> bool {
    node.kind is AnyCodeUnit ==> (ir.options.compile & UTF == 0 || width == Width::W32)
}

/// The sets a node reads are normalized (lowering normalizes every class;
/// `Ir::wf` does not state it).
spec fn node_sets_wf(node: &Node) -> bool {
    match &node.kind {
        NodeKind::Class(set) => wf(set.ranges@),
        _ => true,
    }
}

/// The characters with which `node` can take part in a match right after a
/// repeat, by the IR's semantics, as [`conflicts`] reads an item: the first
/// character a consuming node can match, and for an assertion the
/// characters giving back could change its outcome over.
spec fn node_first(ir: &Ir, node: &Node, c: u32) -> bool {
    match &node.kind {
        NodeKind::Literal(l) => c == *l,
        NodeKind::CaselessLiteral(l) => c == l.c || l.others@.contains(c),
        NodeKind::Class(set) => set.spec_contains(c),
        NodeKind::Property(p) => p.spec_holds(c),
        NodeKind::AnyNewline => bsr_char(ir.bsr, c),
        NodeKind::AnyNotNewline => dot_char(ir.newline, c),
        NodeKind::AnyChar | NodeKind::AnyCodeUnit | NodeKind::ExtendedGrapheme => true,
        NodeKind::Assertion(a) => match a {
            Anchor::SubjectEnd => false,
            Anchor::SubjectEndOrNewline | Anchor::Dollar { .. } | Anchor::DollarMultiline => nl_char(ir.newline, c),
            _ => true,
        },
        _ => true,
    }
}

/// AP1 for one node: the item covers every character the node can take
/// part in a match with, up to the mode's largest character.
spec fn describes(ir: &Ir, width: Width, node: &Node, it: Item) -> bool {
    &&& char_based(ir, width, node)
    &&& (node_sets_wf(node) ==> {
        &&& item_ok(it)
        &&& forall|c: u32| c <= max_of(ir, width) && #[trigger] node_first(ir, node, c) ==> conflicts(it, c)
    })
}


/// The empty class (`&EMPTY`), outside `verus!` as a static.
///
/// Trusted (seam S-s2-16): a static's address.
#[verifier::external_body]
#[inline(always)]
fn empty_class() -> (r: &'static ClassSet)
    ensures
        r.ranges@.len() == 0 && r.props@.len() == 0 && !r.negated,
{
    &EMPTY
}

/// A character type or assertion item without a set.
fn ty<'a>(cx: &Cx<'_>, op: Op) -> (r: Option<Item<'a>>)
    ensures
        r == Some(Item::Type { op, set: None, nl: cx.ir.newline, bsr: cx.ir.bsr }),
{
    Some(Item::Type { op, set: None, nl: cx.ir.newline, bsr: cx.ir.bsr })
}

/// The item a node compiles to, or `None` for one upstream's comparisons
/// do not accept (UTF `\C`, groups, verbs, `^`, `\b`, ...).
fn item<'a>(cx: &Cx<'a>, node: &'a Node) -> (r: Option<Item<'a>>)
    ensures
        r matches Some(it) ==> describes(cx.ir, cx.width, node, it),
        snode(cx, node) ==> (r matches Some(it) && sitem(it, cg_pcre2_syntax::subset::ntok(*node))),
        snode(cx, node) && ir_sitem(node) ==> (r matches Some(it) && sitem(it, tok_of(node.kind))),
        snode(cx, node) && dflt(cx) ==> (r matches Some(it) && sdoll(it, cg_pcre2_syntax::subset::ntok(*node))),
        node.kind matches NodeKind::Assertion(a) && a is Circ ==> r is None,
        node.kind matches NodeKind::Assertion(a) && a is Dollar ==> r == Some(
            Item::Type { op: Op::Doll, set: None, nl: cx.ir.newline, bsr: cx.ir.bsr },
        ),
{
    proof {
        cg_pcre2_syntax::subset::lemma_ir_dig(node);
        cg_pcre2_syntax::subset::lemma_ntok(*node);
    }
    match &node.kind {
        NodeKind::Literal(c) => Some(Item::Chars {
            first: *c,
            rest: &[],
            hidden: cx.hidden_other_case(node, *c),
        }),
        NodeKind::CaselessLiteral(c) => Some(Item::Chars {
            first: c.c,
            rest: &c.others,
            hidden: None,
        }),
        NodeKind::AnyChar => ty(cx, Op::AllAny),
        // `\C` is OP_ALLANY outside UTF mode and in the 32-bit library
        // (#362); in UTF-8 and UTF-16 it is OP_ANYBYTE, which the
        // comparisons refuse.
        NodeKind::AnyCodeUnit if cx.ir.options.compile & UTF == 0 || cx.width == Width::W32 => {
            ty(cx, Op::AllAny)
        },
        NodeKind::AnyNotNewline => ty(cx, Op::Any),
        NodeKind::AnyNewline => ty(cx, Op::AnyNl),
        NodeKind::ExtendedGrapheme => ty(cx, Op::ExtUni),
        NodeKind::Property(p) => match prop_type(p.prop) {
            Some(pt) => Some(Item::Prop { pt, prop: *p }),
            // `\p{Any}` is `OP_ALLANY` and `\P{Any}` an empty class.
            None if p.negated => Some(Item::Class {
                set: empty_class(),
                kind: ClassKind::Bitmap,
            }),
            None => ty(cx, Op::AllAny),
        },
        NodeKind::Class(set) => {
            let it = class_item(cx, node, set);
            proof {
                if snode(cx, node) && cg_pcre2_syntax::subset::ir_not(node) {
                    lemma_not_sitem(cx, node, &**set, it);
                }
            }
            Some(it)
        },
        NodeKind::Assertion(a) => match a {
            Anchor::SubjectEnd => ty(cx, Op::Eod),
            Anchor::SubjectEndOrNewline => ty(cx, Op::Eodn),
            Anchor::Dollar { .. } => ty(cx, Op::Doll),
            Anchor::DollarMultiline => ty(cx, Op::DollM),
            _ => None,
        },
        _ => None,
    }
}


} // verus!

verus! {

/// The property type of a property, `None` for `Any`.
/// [`prop_type`], in specifications.
spec fn pt_of(prop: Property) -> Option<Pt> {
    match prop {
        Property::Any => None,
        Property::LAmp => Some(Pt::Lamp),
        Property::Group(_) => Some(Pt::Gc),
        Property::Category(_) => Some(Pt::Pc),
        Property::Script(_) => Some(Pt::Sc),
        Property::ScriptExtensions(_) => Some(Pt::Scx),
        Property::Bidi(_) => Some(Pt::BidiCl),
        Property::Bool(_) => Some(Pt::Bool),
        Property::Xan => Some(Pt::Alnum),
        Property::Xps => Some(Pt::PxSpace),
        Property::Xsp => Some(Pt::Space),
        Property::Xuc => Some(Pt::Ucnc),
        Property::Xwd => Some(Pt::Word),
    }
}

fn prop_type(prop: Property) -> (r: Option<Pt>)
    ensures
        r == pt_of(prop),
{
    Some(match prop {
        Property::Any => return None,
        Property::LAmp => Pt::Lamp,
        Property::Group(_) => Pt::Gc,
        Property::Category(_) => Pt::Pc,
        Property::Script(_) => Pt::Sc,
        Property::ScriptExtensions(_) => Pt::Scx,
        Property::Bidi(_) => Pt::BidiCl,
        Property::Bool(_) => Pt::Bool,
        Property::Xan => Pt::Alnum,
        Property::Xps => Pt::PxSpace,
        Property::Xsp => Pt::Space,
        Property::Xuc => Pt::Ucnc,
        Property::Xwd => Pt::Word,
    })
}

} // verus!

verus! {

/// How many characters the first `k` ranges of `s` hold (a reversed pair
/// holds none, as [`nth_char`] reads it).
spec fn count(s: Seq<(u32, u32)>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        count(s, k - 1) + if s[k - 1].0 <= s[k - 1].1 {
            s[k - 1].1 - s[k - 1].0 + 1
        } else {
            0
        }
    }
}

proof fn lemma_count_mono(s: Seq<(u32, u32)>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        count(s, i) <= count(s, j),
    decreases j - i,
{
    if i < j {
        lemma_count_mono(s, i, j - 1);
    }
}

/// A normalized list holding at most one character covers at most one.
proof fn lemma_one_char(s: Seq<(u32, u32)>, a: u32, b: u32)
    requires
        wf(s),
        count(s, s.len() as int) <= 1,
        covers(s, a as int),
        covers(s, b as int),
    ensures
        a == b,
{
    let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], a as int);
    let j = choose|j: int| 0 <= j < s.len() && #[trigger] in_range(s[j], b as int);
    if s.len() >= 2 {
        lemma_count_mono(s, 2, s.len() as int);
        assert(count(s, 2) >= 2) by {
            assert(count(s, 1) == count(s, 0) + (s[0].1 - s[0].0 + 1));
        }
    }
    assert(s.len() == 1);
    assert(i == 0 && j == 0);
    assert(count(s, 1) == count(s, 0) + (s[0].1 - s[0].0 + 1));
}

/// Every character a normalized list covers is at most its last end.
proof fn lemma_below_last(s: Seq<(u32, u32)>, c: u32)
    requires
        wf(s),
        covers(s, c as int),
    ensures
        s.len() > 0 && c <= s.last().1,
{
    let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], c as int);
    if i < s.len() - 1 {
        assert(s[i].1 + 1 < s[s.len() - 1].0);
    }
}

/// The `n`th character of a class's ranges, in order
/// (`ranges.iter().flat_map(|&(lo, hi)| lo..=hi).nth(n)`).
// `left` is below a range's size, so it fits a `u32`.
#[allow(clippy::cast_possible_truncation)]
fn nth_char(ranges: &[(u32, u32)], n: u64) -> (r: Option<u32>)
    ensures
        r matches Some(c) ==> exists|k: int| 0 <= k < ranges@.len() && (#[trigger] ranges@[k]).0 <= c <= ranges@[k].1,
        r is None ==> count(ranges@, ranges@.len() as int) <= n,
        r is Some ==> count(ranges@, ranges@.len() as int) > n,
{
    let mut left = n;
    let mut k: usize = 0;
    while k < ranges.len()
        invariant
            k <= ranges@.len(),
            left as int == n as int - count(ranges@, k as int),
        decreases ranges@.len() - k,
    {
        let (lo, hi) = ranges[k];
        if lo <= hi {
            let count = (hi - lo) as u64 + 1;
            if left < count {
                proof {
                    lemma_count_mono(ranges@, k + 1, ranges@.len() as int);
                }
                // At most `hi`, so `checked_add` is `Some`.
                return lo.checked_add(left as u32);
            }
            left -= count;
        }
        k += 1;
    }
    None
}

/// A class node of a sequence's items as [`class_item`] reads it: an
/// ASCII set ([`ascii_set`]), written as more than two code units,
/// without `CASELESS`, in the 8-bit library outside UTF.
spec fn sclass(cx: &Cx, node: &Node, set: &ClassSet) -> bool {
    &&& ascii_set(set)
    &&& !(node.span.end >= node.span.start && node.span.end - node.span.start == 2)
    &&& cx.width == Width::W8
    &&& cx.ir.options.compile & UTF == 0
    &&& node.options.compile & CASELESS == 0
}

/// An item node of a sequence ([`ir_sitem`]), or `\d`'s of a pattern of
/// alternatives and groups (`ir_dig`), as [`item`] reads it: in the
/// 8-bit library outside UTF, a class without `CASELESS`.
spec fn snode(cx: &Cx, node: &Node) -> bool {
    &&& cg_pcre2_syntax::subset::ir_gitem(node)
    &&& cx.width == Width::W8
    &&& cx.ir.options.compile & UTF == 0
    &&& node.options.compile & CASELESS != 0 ==> !(node.kind is Class)
}

/// `\d`'s class node (`ir_dig`), of `set`, as [`class_item`] reads it: in
/// the 8-bit library outside UTF.
spec fn sdig(cx: &Cx, node: &Node, set: &ClassSet) -> bool {
    &&& cg_pcre2_syntax::subset::dig_ranges(set)
    &&& node.span.end >= node.span.start && node.span.end - node.span.start == 2
    &&& cx.width == Width::W8
    &&& cx.ir.options.compile & UTF == 0
}

/// A normalized list of one range or more holds a character.
proof fn lemma_count_one(s: Seq<(u32, u32)>)
    requires
        wf(s),
        s.len() > 0,
    ensures
        count(s, s.len() as int) >= 1,
{
    assert(count(s, 1) == count(s, 0) + (s[0].1 - s[0].0 + 1));
    lemma_count_mono(s, 1, s.len() as int);
}

/// An ASCII set of one character `c` is `OP_CHAR` of it, or negated
/// `OP_NOT`: either compares as the set's token.
proof fn lemma_sclass_one(set: &ClassSet, c: u32, r: Item)
    requires
        ascii_set(set),
        count(set.ranges@, set.ranges@.len() as int) <= 1,
        exists|k: int| 0 <= k < set.ranges@.len() && (#[trigger] set.ranges@[k]).0 <= c <= set.ranges@[k].1,
        !set.negated ==> (r matches Item::Chars { first, rest, hidden } && first == c && rest@.len() == 0 && hidden is None),
        set.negated ==> r == Item::Not(set),
    ensures
        sitem(r, Tok::Class(set_chars(set))),
{
    broadcast use vstd::iset::lemma_iset_new;

    let k = choose|k: int| 0 <= k < set.ranges@.len() && (#[trigger] set.ranges@[k]).0 <= c <= set.ranges@[k].1;
    assert(in_range(set.ranges@[k], c as int));
    lemma_count_one(set.ranges@);
    assert forall|x: u32| x < 256 implies (#[trigger] tok_has(Tok::Class(set_chars(set)), x) == item_has(r, x)) by {
        if !set.negated && covers(set.ranges@, x as int) {
            lemma_one_char(set.ranges@, c, x);
        }
        assert(!props_hold(set.props@, x));
    }
}

/// An ASCII set of two characters or more, or a negated one, is a bitmap
/// class, which compares as the set's token.
proof fn lemma_sclass_many(set: &ClassSet, r: Item)
    requires
        ascii_set(set),
        count(set.ranges@, set.ranges@.len() as int) >= 2 || set.negated,
        r == (Item::Class { set, kind: ClassKind::Bitmap }),
    ensures
        sitem(r, Tok::Class(set_chars(set))),
{
    broadcast use vstd::iset::lemma_iset_new;

    assert forall|x: u32| x < 256 implies (#[trigger] tok_has(Tok::Class(set_chars(set)), x) == item_has(r, x)) by {
        assert(!props_hold(set.props@, x));
    }
}

/// `\d`'s set (`dig_ranges`): an ASCII set of the ten digits.
proof fn lemma_dig_set(set: &ClassSet)
    requires
        cg_pcre2_syntax::subset::dig_ranges(set),
    ensures
        ascii_set(set),
        wf(set.ranges@),
        count(set.ranges@, set.ranges@.len() as int) == 10,
        forall|c: u32| #[trigger] set.spec_contains(c) == (0x30 <= c <= 0x39),
{
    cg_pcre2_syntax::subset::lemma_dig_ranges(set);
    assert(set.ranges@.len() == 1);
    assert(count(set.ranges@, 1) == count(set.ranges@, 0) + 10);
    assert forall|c: u32| #[trigger] set.spec_contains(c) == (0x30 <= c <= 0x39) by {
        assert(!props_hold(set.props@, c));
        if 0x30 <= c <= 0x39 {
            assert(in_range(set.ranges@[0], c as int));
        }
    }
}

/// `\d`'s type item compares as `\d`'s token.
proof fn lemma_dig_type_sitem(it: Item)
    requires
        dig_type(it),
    ensures
        sitem(it, Tok::Class(cg_pcre2_syntax::subset::dig_set())),
{
    broadcast use vstd::iset::lemma_iset_new;

    lemma_dig_set(it->Type_set->Some_0);
    assert forall|c: u32| c < 256 implies (#[trigger] tok_has(Tok::Class(cg_pcre2_syntax::subset::dig_set()), c) == item_has(
        it,
        c,
    )) by {}
}

/// `\d`'s type item compares with `$` as `\d`'s token does.
proof fn lemma_dig_doll(it: Item)
    requires
        dig_type(it),
        it->Type_op is Digit,
    ensures
        sdoll(it, Tok::Class(cg_pcre2_syntax::subset::dig_set())),
{
}

/// `\d`'s set as a bitmap class compares as `\d`'s token.
proof fn lemma_dig_tok(set: &ClassSet)
    requires
        cg_pcre2_syntax::subset::dig_ranges(set),
    ensures
        sitem(Item::Class { set, kind: ClassKind::Bitmap }, Tok::Class(cg_pcre2_syntax::subset::dig_set())),
{
    broadcast use vstd::iset::lemma_iset_new;

    lemma_dig_set(set);
    assert forall|c: u32| c < 256 implies (#[trigger] tok_has(Tok::Class(cg_pcre2_syntax::subset::dig_set()), c) == item_has(
        Item::Class { set, kind: ClassKind::Bitmap },
        c,
    )) by {}
}

/// The item for a [`NodeKind::Class`].
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn class_item<'a>(cx: &Cx<'_>, node: &Node, set: &'a ClassSet) -> (r: Item<'a>)
    ensures
        wf(set.ranges@) ==> item_ok(r) && forall|c: u32|
            c <= max_of(cx.ir, cx.width) && #[trigger] set.spec_contains(c) ==> conflicts(r, c),
        sclass(cx, node, set) ==> sitem(r, Tok::Class(set_chars(set))),
        sdig(cx, node, set) ==> sitem(r, Tok::Class(cg_pcre2_syntax::subset::dig_set())),
        sclass(cx, node, set) ==> sdoll(r, Tok::Class(set_chars(set))),
        sdig(cx, node, set) && dflt(cx) ==> sdoll(r, Tok::Class(cg_pcre2_syntax::subset::dig_set())),
{
    let ghost exact = sclass(cx, node, set);
    let ghost dig = sdig(cx, node, set);
    proof {
        if exact {
            lemma_count_one(set.ranges@);
        }
        if dig {
            lemma_dig_set(set);
        }
    }
    let ir = cx.ir;
    let utf = ir.options.compile & UTF != 0;
    // A type escape such as `\d` is the only class two code units long;
    // upstream compiles it to a type opcode (or a property under UCP),
    // while `[\d]` is a class.
    if node.span.end.checked_sub(node.span.start) == Some(2) {
        if let Some(item) = type_item(cx, set) {
            proof {
                if dig {
                    lemma_dig_type_sitem(item);
                    if dflt(cx) {
                        lemma_dig_doll(item);
                    }
                }
            }
            return item;
        }
    }
    if !set.props.is_empty() {
        return Item::Class {
            set,
            kind: ClassKind::Props,
        };
    }
    if set.negated && set.ranges.is_empty() {
        // `[^]`
        return Item::Type {
            op: Op::AllAny,
            set: None,
            nl: ir.newline,
            bsr: ir.bsr,
        };
    }
    let caseless = node.options.compile & CASELESS != 0;
    let ucp = ir.options.compile & UCP != 0;
    let ranges = set.ranges.as_slice();
    let first = nth_char(ranges, 0);
    let second = nth_char(ranges, 1);
    match (first, second) {
        // `[a-a]` is `OP_CHAR`, `[^a]` and `(?i)[^a]` are `OP_NOT(I)`.
        (Some(c), None) => {
            if !set.negated {
                proof {
                    // One character: every one the set holds is `c`.
                    if wf(set.ranges@) {
                        let k = choose|k: int| 0 <= k < ranges@.len() && (#[trigger] ranges@[k]).0 <= c <= ranges@[k].1;
                        assert(in_range(set.ranges@[k], c as int));
                        assert forall|d: u32| #[trigger] set.spec_contains(d) implies d == c by {
                            assert(!props_hold(set.props@, d));
                            lemma_one_char(set.ranges@, c, d);
                        }
                    }
                }
                let r = Item::Chars {
                    first: c,
                    rest: &[],
                    hidden: cx.hidden_other_case(node, c),
                };
                proof {
                    if exact {
                        lemma_sclass_one(set, c, r);
                        assert(!props_hold(set.props@, c));
                        lemma_sdoll_one(set, c, r);
                    }
                }
                return r;
            }
            proof {
                if exact {
                    lemma_sclass_one(set, c, Item::Not(set));
                    lemma_sdoll_one(set, c, Item::Not(set));
                }
            }
            return Item::Not(set);
        },
        // A negated caseless set is `OP_NOTI` when it was written as one
        // character; read it so either way, which possessifies less than
        // a class would.
        (Some(c), Some(d)) => {
            if set.negated && caseless {
                let unicode = utf || ucp;
                // The third to fifth characters, as far as there are any.
                let mut rest_ok = true;
                let mut k: u64 = 2;
                while k < 5
                    decreases 5 - k,
                {
                    match nth_char(ranges, k) {
                        Some(e) => {
                            if !case_partners(cx, c, e, unicode) {
                                rest_ok = false;
                                break;
                            }
                        },
                        None => break,
                    }
                    k += 1;
                }
                let more = nth_char(ranges, 4);
                if more.is_none() && case_partners(cx, c, d, unicode) && rest_ok {
                    return Item::Not(set);
                }
            }
        },
        _ => {},
    }
    // Only the 8-bit library without UTF reads an OP_NCLASS as a bitmap.
    // Elsewhere a class that matches no character above 255 is an
    // OP_CLASS: a set whose ranges end below 256, or a negated one whose
    // ranges hold every character from 256 up (`[^\W]`, whose `\W` flips
    // upstream's negation, or `XCLASS_HIGH_ANY`), #673.
    let plain8 = !utf && cx.width == Width::W8;
    let bitmap = plain8 || if set.negated {
        covers_from_256(ranges, max_char_for(cx.ir.options.compile & UTF != 0, cx.width))
    } else {
        ranges.is_empty() || ranges[ranges.len() - 1].1 < 256
    };
    proof {
        // A bitmap class holds no character above 255 that the mode has.
        if bitmap && !plain8 && wf(set.ranges@) {
            assert forall|d: u32| d <= max_of(cx.ir, cx.width) && #[trigger] set.spec_contains(d) implies d < 256 by {
                if set.negated {
                    if d >= 256 {
                        let k = choose|k: int| 0 <= k < set.ranges@.len() && set.ranges@[k].0 <= 0x100 && set.ranges@[k].1 >= max_of(cx.ir, cx.width);
                        assert(in_range(set.ranges@[k], d as int));
                    }
                } else {
                    lemma_below_last(set.ranges@, d);
                }
            }
        }
    }
    proof {
        if exact {
            assert(second is Some);
            assert(bitmap);
            lemma_sclass_many(set, Item::Class { set, kind: ClassKind::Bitmap });
            lemma_sdoll_many(set, Item::Class { set, kind: ClassKind::Bitmap });
        }
        if dig {
            assert(second is Some);
            assert(bitmap);
            lemma_dig_tok(set);
        }
    }
    Item::Class {
        set,
        kind: if bitmap {
            ClassKind::Bitmap
        } else {
            ClassKind::Wide
        },
    }
}

/// Whether `b` is another case of `a`.
fn case_partners(cx: &Cx<'_>, a: u32, b: u32, unicode: bool) -> bool {
    if !unicode {
        // The tables' `fcc`.
        return match usize::try_from(a) {
            Ok(i) => if i < 256 {
                a != b && cx.fcc[i] as u32 == b
            } else {
                false
            },
            Err(_) => false,
        };
    }
    if cg_pcre2_unicode::case::other_case(a) == Some(b) {
        return true;
    }
    match cg_pcre2_unicode::case::caseless_set(a) {
        Some(s) => s.contains(&b),
        None => false,
    }
}

/// `ranges` is `list` without the ranges that start above `max`
/// (`ranges.iter().copied().eq(list.iter().copied().filter(..))`).
fn same_ranges(ranges: &[(u32, u32)], list: &[(u32, u32)], max: u32) -> (r: bool)
    ensures
        r && list@.len() > 0 && list@[0].0 <= max ==> ranges@.len() > 0 && ranges@[0] == list@[0],
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    while j < list.len()
        invariant
            j <= list@.len(),
            j == 0 ==> i == 0,
            j > 0 && list@[0].0 <= max ==> ranges@.len() > 0 && ranges@[0] == list@[0],
        decreases list@.len() - j,
    {
        let e = list[j];
        j += 1;
        if e.0 <= max {
            if i >= ranges.len() || ranges[i].0 != e.0 || ranges[i].1 != e.1 {
                return false;
            }
            i += 1;
        }
    }
    i == ranges.len()
}

/// Whether the bytes of `ranges` are exactly those whose `ctypes` entry
/// has `bit`.
// `b` is below 256.
#[allow(clippy::cast_possible_truncation)]
fn same_ctype(cx: &Cx<'_>, ranges: &[(u32, u32)], bit: u8) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < 256 ==> (#[trigger] cx.ctypes@[j] & bit != 0) == listed(ranges@, j as u32),
{
    // `\d`, `\s` and `\w` under the default tables: their ranges.
    if cx.default && default_ranges(ranges, bit) {
        proof {
            use_type_invariant(cx);
            lemma_default_ranges(cx, ranges, bit);
        }
        return true;
    }
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
            forall|j: int| 0 <= j < b ==> (#[trigger] cx.ctypes@[j] & bit != 0) == listed(ranges@, j as u32),
        decreases 256 - b,
    {
        let has = cx.ctypes[b] & bit != 0;
        if in_list(ranges, b as u32) != has {
            return false;
        }
        b += 1;
    }
    true
}

/// The default tables' ranges of the `ctypes` bit `bit`, for `\d`, `\s`
/// and `\w`.
spec fn default_list(bit: u8) -> Seq<(u32, u32)> {
    if bit == CTYPE_DIGIT {
        seq![(0x30u32, 0x39u32)]
    } else if bit == CTYPE_SPACE {
        seq![(0x09u32, 0x0du32), (0x20u32, 0x20u32)]
    } else if bit == CTYPE_WORD {
        seq![(0x30u32, 0x39u32), (0x41u32, 0x5au32), (0x5fu32, 0x5fu32), (0x61u32, 0x7au32)]
    } else {
        Seq::empty()
    }
}

/// `ranges` is [`default_list`] of `bit`, which is `CTYPE_DIGIT`,
/// `CTYPE_SPACE` or `CTYPE_WORD`.
fn default_ranges(ranges: &[(u32, u32)], bit: u8) -> (r: bool)
    ensures
        r ==> (bit == CTYPE_DIGIT || bit == CTYPE_SPACE || bit == CTYPE_WORD) && ranges@ == default_list(bit),
{
    let n = ranges.len();
    let r = if bit == CTYPE_DIGIT {
        n == 1 && ranges[0].0 == 0x30 && ranges[0].1 == 0x39
    } else if bit == CTYPE_SPACE {
        n == 2 && ranges[0].0 == 0x09 && ranges[0].1 == 0x0d && ranges[1].0 == 0x20 && ranges[1].1 == 0x20
    } else if bit == CTYPE_WORD {
        n == 4 && ranges[0].0 == 0x30 && ranges[0].1 == 0x39 && ranges[1].0 == 0x41 && ranges[1].1 == 0x5a
            && ranges[2].0 == 0x5f && ranges[2].1 == 0x5f && ranges[3].0 == 0x61 && ranges[3].1 == 0x7a
    } else {
        false
    };
    proof {
        if r {
            assert(ranges@ =~= default_list(bit));
        }
    }
    r
}

/// Under the default tables, the bytes of [`default_list`] are those of
/// its `ctypes` bit.
proof fn lemma_default_ranges(cx: &Cx<'_>, ranges: &[(u32, u32)], bit: u8)
    requires
        default_ctypes(cx.ctypes),
        bit == CTYPE_DIGIT || bit == CTYPE_SPACE || bit == CTYPE_WORD,
        ranges@ == default_list(bit),
    ensures
        forall|j: int| 0 <= j < 256 ==> (#[trigger] cx.ctypes@[j] & bit != 0) == listed(ranges@, j as u32),
{
    reveal(default_ctypes);
    assert forall|j: int| 0 <= j < 256 implies (#[trigger] cx.ctypes@[j] & bit != 0) == listed(ranges@, j as u32) by {
        let c = j as u32;
        assert(cx.ctypes@[j] == crate::tables::default_block()[CTYPES_OFFSET + j]);
        let l = ranges@;
        if bit == CTYPE_DIGIT {
            crate::tables::lemma_default_digit(j);
            if 0x30 <= j <= 0x39 {
                assert(l[0].0 <= c && c <= l[0].1);
            }
        } else if bit == CTYPE_SPACE {
            crate::tables::lemma_default_space(j);
            if 0x09 <= j <= 0x0d {
                assert(l[0].0 <= c && c <= l[0].1);
            } else if j == 0x20 {
                assert(l[1].0 <= c && c <= l[1].1);
            }
        } else {
            crate::tables::lemma_default_word(j);
            if 0x30 <= j <= 0x39 {
                assert(l[0].0 <= c && c <= l[0].1);
            } else if 0x41 <= j <= 0x5a {
                assert(l[1].0 <= c && c <= l[1].1);
            } else if j == 0x5f {
                assert(l[2].0 <= c && c <= l[2].1);
            } else if 0x61 <= j <= 0x7a {
                assert(l[3].0 <= c && c <= l[3].1);
            }
        }
    }
}


/// The type a two-code-unit class is: `\d`, `\s`, `\w`, `\h`, `\v` or a
/// negation, as a type opcode, or under UCP as the property upstream uses.
fn type_item<'a>(cx: &Cx<'_>, set: &'a ClassSet) -> (r: Option<Item<'a>>)
    ensures
        r matches Some(it) ==> (wf(set.ranges@) ==> item_ok(it) && forall|c: u32|
            #[trigger] set.spec_contains(c) ==> conflicts(it, c)),
        // `\d`'s set is a type the tables give, or none.
        cg_pcre2_syntax::subset::dig_ranges(set) ==> (r matches Some(it) ==> dig_type(it) && it->Type_set == Some(set)),
        // Under the default tables `\d`'s set is the `\d` type.
        cg_pcre2_syntax::subset::dig_ranges(set) && dflt(cx) ==> (r matches Some(it) && it->Type_op is Digit),
{
    if set.ranges.is_empty() && set.props.len() == 1 && !set.negated {
        let p = set.props[0];
        let pt = match p.prop {
            Property::Category(GeneralCategory::Nd) => Pt::Pc,
            Property::Xsp => Pt::Space,
            Property::Xwd => Pt::Word,
            _ => return None,
        };
        return Some(Item::Prop { pt, prop: p });
    }
    if !set.props.is_empty() {
        return None;
    }
    let max = max_char_for(cx.ir.options.compile & UTF != 0, cx.width);
    let ranges = set.ranges.as_slice();
    proof {
        if cg_pcre2_syntax::subset::dig_ranges(set) {
            // Its one range starts at `0`, where `\h`'s and `\v`'s start
            // at TAB and LF.
            assert(ranges@[0] == (0x30u32, 0x39u32));
            assert(max >= 0xff);
            if dflt(cx) {
                assert forall|b: int| 0 <= b < 256 implies (#[trigger] cx.ctypes@[b] & CTYPE_DIGIT != 0) == listed(
                    ranges@,
                    b as u32,
                ) by {
                    if 0x30 <= b <= 0x39 {
                        assert(ranges@[0].0 <= b as u32 && b as u32 <= ranges@[0].1);
                    }
                }
            }
        }
    }
    // `\d`, `\s` and `\w` come from the tables' `ctypes`.
    let byte_set = ranges.is_empty() || ranges[ranges.len() - 1].1 <= 0xff;
    let neg = set.negated;
    let op = if byte_set && same_ctype(cx, ranges, CTYPE_DIGIT) {
        if neg { Op::NotDigit } else { Op::Digit }
    } else if byte_set && same_ctype(cx, ranges, CTYPE_SPACE) {
        if neg { Op::NotSpace } else { Op::Space }
    } else if byte_set && same_ctype(cx, ranges, CTYPE_WORD) {
        if neg { Op::NotWord } else { Op::Word }
    } else if same_ranges(ranges, HSPACE, max) {
        if neg { Op::NotHSpace } else { Op::HSpace }
    } else if same_ranges(ranges, VSPACE, max) {
        if neg { Op::NotVSpace } else { Op::VSpace }
    } else {
        return None;
    };
    Some(Item::Type { op, set: Some(set), nl: cx.ir.newline, bsr: cx.ir.bsr })
}

} // verus!

// ---- Comparing two items ----

verus! {

// ---- DE1: how the items of a sequence compare ----

/// The characters below 256 [`compare`] reads `it` as taking part in a
/// match with: a character list's character, a set's members.
spec fn item_has(it: Item, c: u32) -> bool {
    match it {
        Item::Chars { first, rest, .. } => c == first || rest@.contains(c),
        Item::Not(set) => set.spec_contains(c),
        Item::Class { set, .. } => set.spec_contains(c),
        Item::Type { op, set: Some(s), .. } => (op is Digit || op is Space || op is Word) && s.spec_contains(c),
        _ => false,
    }
}

/// `it` is a character or a set, which [`compare`] tests character by
/// character, or `\d`'s type, whose set it tests.
spec fn item_set(it: Item) -> bool {
    it is Chars || it is Not || it is Class || dig_type(it)
}

/// An item [`item`] makes of a sequence's item node (8-bit, no UTF):
/// one character below 256, and its other case below 256 for a caseless
/// one; a negated set of one ASCII character (`OP_NOT`); a bitmap class
/// of an ASCII set, negated or of two characters or more; `.` either
/// way; or `\d`'s type ([`dig_type`]).
spec fn sshape(it: Item) -> bool {
    match it {
        Item::Chars { first, rest, hidden } => rest@.len() <= 1 && (rest@.len() == 1 ==> rest@[0] < 256) && hidden is None
            && first < 256,
        Item::Not(set) => ascii_set(set) && set.negated && count(set.ranges@, set.ranges@.len() as int) == 1,
        Item::Class { set, kind } => kind == ClassKind::Bitmap && ascii_set(set) && (set.negated || count(
            set.ranges@,
            set.ranges@.len() as int,
        ) >= 2),
        Item::Type { op, set, .. } => ((op is Any || op is AllAny) && set is None) || dig_type(it),
        Item::Prop { .. } => false,
    }
}

/// The type item [`type_item`] makes of `\d`'s set (`dig_ranges`): a type
/// the tables give, of that set, which compares as the set's characters.
spec fn dig_type(it: Item) -> bool {
    it matches Item::Type { op, set: Some(s), .. } && (op is Digit || op is Space || op is Word)
        && cg_pcre2_syntax::subset::dig_ranges(s)
}

/// [`compare`] on two items of a sequence: both characters or sets, with
/// no character below 256 in common.
spec fn sapart(a: Item, b: Item) -> bool {
    &&& item_set(a)
    &&& item_set(b)
    &&& forall|c: u32| c < 256 ==> !(#[trigger] item_has(a, c) && item_has(b, c))
}

/// `[^c]`'s node (`cg_pcre2_syntax::subset::ir_not`) compares as its
/// token, `cg_pcre2_syntax::subset::not_set`, which below 256 holds what
/// its set does, and neither may come before `$` possessively.
proof fn lemma_not_sitem(cx: &Cx, node: &Node, set: &ClassSet, it: Item)
    requires
        snode(cx, node),
        cg_pcre2_syntax::subset::ir_not(node),
        node.kind matches NodeKind::Class(s) && *s == *set,
        sclass(cx, node, set) ==> sitem(it, Tok::Class(set_chars(set))),
        sclass(cx, node, set) ==> sdoll(it, Tok::Class(set_chars(set))),
    ensures
        sitem(it, cg_pcre2_syntax::subset::ntok(*node)),
        sdoll(it, cg_pcre2_syntax::subset::ntok(*node)),
{
    broadcast use vstd::iset::lemma_iset_new;

    cg_pcre2_syntax::subset::lemma_ir_not(node);
    cg_pcre2_syntax::subset::lemma_ntok(*node);
    let c = cg_pcre2_syntax::subset::not_char(node);
    let ns = cg_pcre2_syntax::subset::not_set(c);
    assert(sclass(cx, node, set));
    assert forall|x: u32| x < 256 implies (#[trigger] tok_has(Tok::Class(ns), x) == tok_has(Tok::Class(set_chars(set)), x)) by {
        assert(set_chars(set).contains(x) == ns.contains(x));
    }
    // Neither holds one character alone: both hold 256 and 257.
    assert(set_chars(set).contains(256u32) && set_chars(set).contains(257u32)) by {
        assert(ns.contains(256u32) && ns.contains(257u32)) by {
            cg_pcre2_syntax::subset::lemma_cls_char(c);
        }
        if covers(set.ranges@, 256) {
            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], 256);
            assert(k == 0);
        }
        if covers(set.ranges@, 257) {
            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], 257);
            assert(k == 0);
        }
    }
    cg_pcre2_syntax::subset::lemma_cls_char(c);
    assert(ns.contains(256u32) && ns.contains(257u32));
    assert(!ns.contains(0x30u32) || ns.contains(256u32));
    assert(ns != cg_pcre2_syntax::subset::dig_set()) by {
        assert(!cg_pcre2_syntax::subset::dig_set().contains(256u32));
    }
    assert(set_chars(set) != cg_pcre2_syntax::subset::dig_set()) by {
        assert(!cg_pcre2_syntax::subset::dig_set().contains(256u32));
    }
    assert forall|b: u32| !(crate::compile::gseq::doll_free(b) && #[trigger] crate::compile::gseq::one_of(ns, b)) by {
        if crate::compile::gseq::one_of(ns, b) {
            assert(ns.contains(256u32) && ns.contains(257u32));
        }
    }
    assert forall|b: u32| !(crate::compile::gseq::doll_free(b) && #[trigger] crate::compile::gseq::one_of(set_chars(set), b)) by {
        if crate::compile::gseq::one_of(set_chars(set), b) {
            assert(set_chars(set).contains(256u32) && set_chars(set).contains(257u32));
        }
    }
}

/// `it` is the item of a sequence's piece of token `t`: it compares as
/// `t` does ([`apart`]).
spec fn sitem(it: Item, t: Tok) -> bool {
    &&& sshape(it)
    &&& item_set(it) == tok_set(t)
    &&& forall|c: u32| c < 256 ==> (#[trigger] tok_has(t, c) == item_has(it, c))
}

/// `$`'s item under a newline convention whose newlines are all
/// vertical spaces ([`doll_nl`]).
spec fn doll_it(it: Item) -> bool {
    it matches Item::Type { op: Op::Doll, set: None, nl, .. } && 1 <= nl <= 5
}

/// What [`compare`] answers for a sequence's item `it` before `$`
/// ([`doll_it`]): characters none of which is a vertical space, or `\d`'s
/// set read as `\d` or `\w` (`autoposstab`).
spec fn idoll(it: Item) -> bool {
    match it {
        Item::Chars { first, rest, .. } => crate::compile::gseq::doll_free(first) && forall|j: int|
            0 <= j < rest@.len() ==> crate::compile::gseq::doll_free(#[trigger] rest@[j]),
        Item::Type { op, .. } => dig_type(it) && !(op is Space),
        _ => false,
    }
}

/// `it` compares with `$` as the token `t` does
/// ([`crate::compile::gseq::doll_apart`]).
spec fn sdoll(it: Item, t: Tok) -> bool {
    idoll(it) == crate::compile::gseq::doll_apart(t)
}

/// A class of two characters or more but `\d`'s is not one `$` may
/// follow possessively.
proof fn lemma_doll_two(s: vstd::iset::ISet<u32>, a: u32, b: u32)
    requires
        a != b,
        s.contains(a),
        s.contains(b),
        s != cg_pcre2_syntax::subset::dig_set(),
    ensures
        !crate::compile::gseq::doll_apart(Tok::Class(s)),
{
    if crate::compile::gseq::doll_apart(Tok::Class(s)) {
        let c = choose|c: u32| crate::compile::gseq::doll_free(c) && #[trigger] crate::compile::gseq::one_of(s, c);
        assert(a == c && b == c);
    }
}

/// A class of one character `c` may come before `$` possessively just
/// when `c` is no vertical space.
proof fn lemma_doll_one(s: vstd::iset::ISet<u32>, c: u32)
    requires
        crate::compile::gseq::one_of(s, c),
    ensures
        crate::compile::gseq::doll_apart(Tok::Class(s)) == crate::compile::gseq::doll_free(c),
{
    broadcast use vstd::iset::lemma_iset_new;

    let d = cg_pcre2_syntax::subset::dig_set();
    assert(d.contains(0x30) && d.contains(0x31));
    if c == 0x30 {
        assert(!s.contains(0x31));
    } else {
        assert(!s.contains(0x30));
    }
    assert(s != d);
    if crate::compile::gseq::doll_apart(Tok::Class(s)) {
        let e = choose|e: u32| crate::compile::gseq::doll_free(e) && #[trigger] crate::compile::gseq::one_of(s, e);
        assert(s.contains(e));
    }
}

/// An ASCII set covers no character from 0x80 up.
proof fn lemma_ascii_high(set: &ClassSet, x: u32)
    requires
        ascii_set(set),
        x >= 0x80,
    ensures
        !covers(set.ranges@, x as int),
{
    if covers(set.ranges@, x as int) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], x as int);
    }
}

/// The item of a negated ASCII set, or of one of two characters or more
/// ([`lemma_sclass_many`]), is no class `$` may follow possessively.
proof fn lemma_sdoll_many(set: &ClassSet, r: Item)
    requires
        ascii_set(set),
        count(set.ranges@, set.ranges@.len() as int) >= 2 || set.negated,
        r is Class || r is Not,
    ensures
        sdoll(r, Tok::Class(set_chars(set))),
{
    broadcast use vstd::iset::lemma_iset_new;

    let s = set_chars(set);
    let d = cg_pcre2_syntax::subset::dig_set();
    if set.negated {
        lemma_ascii_high(set, 0x100);
        lemma_ascii_high(set, 0x101);
        assert(s.contains(0x100) && !d.contains(0x100));
        lemma_doll_two(s, 0x100, 0x101);
    } else {
        let (a, b) = lemma_two_chars(set.ranges@);
        lemma_ascii_high(set, cg_pcre2_syntax::subset::type_mark());
        assert(!s.contains(cg_pcre2_syntax::subset::type_mark()) && d.contains(cg_pcre2_syntax::subset::type_mark()));
        lemma_doll_two(s, a, b);
    }
}

/// The item of an ASCII set of one character `c`, `OP_CHAR` of it or
/// negated `OP_NOT`, compares with `$` as the set's token does.
proof fn lemma_sdoll_one(set: &ClassSet, c: u32, r: Item)
    requires
        ascii_set(set),
        !set.negated ==> set.spec_contains(c) && forall|d: u32| #[trigger] set.spec_contains(d) ==> d == c,
        !set.negated ==> (r matches Item::Chars { first, rest, .. } && first == c && rest@.len() == 0),
        set.negated ==> r == Item::Not(set),
    ensures
        sdoll(r, Tok::Class(set_chars(set))),
{
    broadcast use vstd::iset::lemma_iset_new;

    let s = set_chars(set);
    if set.negated {
        lemma_sdoll_many(set, r);
    } else {
        assert forall|d: u32| #[trigger] s.contains(d) implies d == c by {
            assert(!props_hold(set.props@, d));
            assert(set.spec_contains(d));
        }
        assert(!props_hold(set.props@, c));
        lemma_doll_one(s, c);
    }
}

/// Two items compare as their tokens do.
proof fn lemma_sapart(a: Item, b: Item, ta: Tok, tb: Tok)
    requires
        sitem(a, ta),
        sitem(b, tb),
    ensures
        sapart(a, b) == apart(ta, tb),
{
    assert forall|c: u32| c < 256 implies (#[trigger] item_has(a, c) && item_has(b, c)) == (tok_has(ta, c) && tok_has(
        tb,
        c,
    )) by {}
    if apart(ta, tb) {
        assert forall|c: u32| c < 256 implies !(#[trigger] item_has(a, c) && item_has(b, c)) by {
            assert(!(tok_has(ta, c) && tok_has(tb, c)));
        }
    }
    if sapart(a, b) {
        assert forall|c: u32| c < 256 implies !(#[trigger] tok_has(ta, c) && tok_has(tb, c)) by {
            assert(!(item_has(a, c) && item_has(b, c)));
        }
    }
}

/// A normalized list holding two characters or more covers two.
proof fn lemma_two_chars(s: Seq<(u32, u32)>) -> (r: (u32, u32))
    requires
        wf(s),
        count(s, s.len() as int) >= 2,
    ensures
        r.0 != r.1,
        covers(s, r.0 as int),
        covers(s, r.1 as int),
{
    assert(s.len() > 0);
    assert(count(s, 1) == count(s, 0) + (s[0].1 - s[0].0 + 1));
    assert(in_range(s[0], s[0].0 as int));
    if s[0].1 > s[0].0 {
        assert(in_range(s[0], s[0].0 + 1));
        (s[0].0, (s[0].0 + 1) as u32)
    } else {
        if s.len() == 1 {
            assert(false);
        }
        assert(in_range(s[1], s[1].0 as int));
        (s[0].0, s[1].0)
    }
}

/// A negated ASCII set holds 0xff.
proof fn lemma_ascii_ff(set: &ClassSet)
    requires
        ascii_set(set),
        set.negated,
    ensures
        set.spec_contains(0xff),
{
    if covers(set.ranges@, 0xff) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], 0xff);
        assert(set.ranges@[k].1 < 0x80);
    }
}

/// An `OP_NOT` item shares a character below 256 with every set item of a
/// sequence: a negated one holds 0xff, as it does, and a positive class
/// holds two characters, of which it lacks at most one.
proof fn lemma_not_meets(a: Item, b: Item)
    requires
        sshape(a),
        sshape(b),
        a is Not,
        b is Not || b is Class,
    ensures
        !sapart(a, b),
        !sapart(b, a),
{
    let sa = a->Not_0;
    let sb = match b {
        Item::Not(s) => s,
        Item::Class { set, .. } => set,
        _ => sa,
    };
    lemma_ascii_ff(sa);
    if sb.negated {
        lemma_ascii_ff(sb);
        assert(item_has(a, 0xff) && item_has(b, 0xff));
    } else {
        let (x, z) = lemma_two_chars(sb.ranges@);
        if covers(sa.ranges@, x as int) && covers(sa.ranges@, z as int) {
            lemma_one_char(sa.ranges@, x, z);
        }
        let w = if covers(sa.ranges@, x as int) { z } else { x };
        let k = choose|k: int| 0 <= k < sb.ranges@.len() && #[trigger] in_range(sb.ranges@[k], w as int);
        assert(sb.ranges@[k].1 < 0x80);
        assert(item_has(a, w) && item_has(b, w));
    }
}

/// An `OP_NOT` item shares a digit with `\d`'s type: it lacks one
/// character, the type holds ten.
proof fn lemma_not_meets_dig(a: Item, b: Item)
    requires
        sshape(a),
        a is Not,
        dig_type(b),
    ensures
        !sapart(a, b),
        !sapart(b, a),
{
    let sa = a->Not_0;
    lemma_dig_set(b->Type_set->Some_0);
    let w: u32 = if covers(sa.ranges@, 0x30) { 0x31 } else { 0x30 };
    if covers(sa.ranges@, 0x30) && covers(sa.ranges@, 0x31) {
        lemma_one_char(sa.ranges@, 0x30, 0x31);
    }
    assert(!props_hold(sa.props@, w));
    assert(item_has(a, w) && item_has(b, w));
}

/// A character list of a sequence compares with another item of one as
/// [`all_ok`] tests it: each of its characters is not the other's.
proof fn lemma_chars_apart(a: Item, b: Item, r: bool)
    requires
        sshape(a),
        sshape(b),
        a matches Item::Chars { first, rest, hidden } && r == (item_set(b) && !item_has(b, first) && forall|j: int|
            0 <= j < rest@.len() ==> !item_has(b, #[trigger] rest@[j])),
    ensures
        r == sapart(a, b),
{
    let first = a->Chars_first;
    let rest = a->Chars_rest;
    if sapart(a, b) {
        assert(!(item_has(a, first) && item_has(b, first)));
        assert forall|j: int| 0 <= j < rest@.len() implies !item_has(b, #[trigger] rest@[j]) by {
            assert(rest@.contains(rest@[j]));
            assert(!(item_has(a, rest@[j]) && item_has(b, rest@[j])));
        }
    }
    if r {
        assert forall|c: u32| c < 256 implies !(#[trigger] item_has(a, c) && item_has(b, c)) by {
            if rest@.contains(c) {
                let j = choose|j: int| 0 <= j < rest@.len() && rest@[j] == c;
                assert(!item_has(b, rest@[j]));
            }
        }
    }
}

/// Upstream's comparison of a repeated item (`base`) with the next item:
/// true when they have no character in common, by upstream's rules where
/// the items bear them out.
fn compare<'a>(base: Item<'a>, next: Item<'a>, max: u32, memo: &mut ScriptMemo) -> (r: bool)
    requires
        old(memo).wf(),
    ensures
        final(memo).wf(),
        r && item_ok(base) && item_ok(next) ==> disjoint_to(base, next, max),
        r && item_ok(base) && item_ok(next) && !(base is Type && next is Type) ==> disjoint(base, next),
        sshape(base) && sshape(next) ==> r == sapart(base, next),
        sshape(base) && doll_it(next) ==> r == idoll(base),
{
    let ghost exact = sshape(base) && sshape(next);
    // A character list on either side: test each character against the
    // other item.
    if let Item::Chars { first, rest, hidden } = base {
        let r = all_ok(first, rest, hidden, next);
        proof {
            if exact {
                lemma_chars_apart(base, next, r);
            }
        }
        return r;
    }
    if let Item::Chars { first, rest, hidden } = next {
        let r = all_ok(first, rest, hidden, base);
        proof {
            if exact {
                lemma_chars_apart(next, base, r);
                if sapart(next, base) {
                    assert forall|c: u32| c < 256 implies !(#[trigger] item_has(base, c) && item_has(next, c)) by {
                        assert(!(item_has(next, c) && item_has(base, c)));
                    }
                }
                if sapart(base, next) {
                    assert forall|c: u32| c < 256 implies !(#[trigger] item_has(next, c) && item_has(base, c)) by {
                        assert(!(item_has(base, c) && item_has(next, c)));
                    }
                }
            }
        }
        return r;
    }
    // A bitmap class on either side: compare the bitmaps.
    let (set1, other) = match (base, next) {
        (Item::Class { set, kind: ClassKind::Bitmap }, _) => (Some(set), next),
        (_, Item::Class { set, kind: ClassKind::Bitmap }) => (Some(set), base),
        _ => (None, base),
    };
    if let Some(set1) = set1 {
        let set2 = match other {
            Item::Class {
                set,
                kind: ClassKind::Bitmap | ClassKind::Wide,
            } => set,
            Item::Type {
                op: Op::Digit | Op::NotDigit | Op::Space | Op::NotSpace | Op::Word | Op::NotWord,
                set: Some(set),
                ..
            } => set,
            _ => {
                proof {
                    if exact && other is Not {
                        lemma_not_meets(other, if base is Class { base } else { next });
                    }
                }
                return false;
            },
        };
        let r = disjoint_bytes(set1, set2);
        proof {
            if exact {
                if base is Type {
                    lemma_dig_set(set2);
                }
                if next is Type {
                    lemma_dig_set(set2);
                }
                assert(item_set(base) && item_set(next));
                assert(forall|c: u32| c < 256 ==> (#[trigger] item_has(base, c) && item_has(next, c)) == (set1.spec_contains(c)
                    && set2.spec_contains(c)));
                if !r {
                    let c = choose|c: u32| c < 256 && #[trigger] set1.spec_contains(c) && set2.spec_contains(c);
                    assert(item_has(base, c) && item_has(next, c));
                }
            }
        }
        return r;
    }
    proof {
        if exact && base is Not && next is Not {
            lemma_not_meets(base, next);
        }
        if exact && base is Not && dig_type(next) {
            lemma_not_meets_dig(base, next);
        }
        if exact && next is Not && dig_type(base) {
            lemma_not_meets_dig(next, base);
        }
        if exact && dig_type(base) && dig_type(next) {
            // Two `\d` types share the digits.
            lemma_dig_set(base->Type_set->Some_0);
            lemma_dig_set(next->Type_set->Some_0);
            assert(item_has(base, 0x30) && item_has(next, 0x30));
        }
    }
    // Otherwise the tables.
    match (base, next) {
        (Item::Prop { .. }, Item::Type { op: Op::Eod, .. }) => true,
        (Item::Prop { pt: lt, prop: l }, Item::Prop { pt: rt, prop: r }) => {
            compare_props(lt, l, rt, r, memo)
        }
        // Two types: upstream's table, where the sets bear it out. The
        // tables' `ctypes` give `\d`, `\s` and `\w`, and a caller can supply
        // them; eleven entries share a character even with the default
        // tables (`\S+\h` on NBSP, `\R+\s` on LF, ...).
        (Item::Type { op: l, .. }, Item::Type { op: r, .. }) => {
            let (li, ri) = (l as usize, r as usize);
            let listed = li < AUTOPOSSTAB.len() && ri < AUTOPOSSTAB[li].len() && AUTOPOSSTAB[li][ri] != 0;
            listed && types_disjoint(base, next, max)
        },
        _ => false,
    }
}

/// Whether no character of `first`, `rest` and `hidden` can be matched by
/// `other` (each by [`char_ok`]).
fn all_ok(first: u32, rest: &[u32], hidden: Option<u32>, other: Item<'_>) -> (r: bool)
    ensures
        r && item_ok(other) ==> forall|c: u32|
            (c == first || rest@.contains(c) || hidden == Some(c)) ==> !#[trigger] conflicts(other, c),
        hidden is None && sshape(other) ==> r == (item_set(other) && !item_has(other, first) && forall|j: int|
            0 <= j < rest@.len() ==> !item_has(other, #[trigger] rest@[j])),
        hidden is None && doll_it(other) ==> r == (crate::compile::gseq::doll_free(first) && forall|j: int|
            0 <= j < rest@.len() ==> crate::compile::gseq::doll_free(#[trigger] rest@[j])),
{
    if !char_ok(first, other) {
        return false;
    }
    let mut i = 0;
    while i < rest.len()
        invariant
            i <= rest@.len(),
            doll_it(other) ==> crate::compile::gseq::doll_free(first),
            doll_it(other) ==> forall|j: int| 0 <= j < i ==> crate::compile::gseq::doll_free(#[trigger] rest@[j]),
            item_ok(other) ==> forall|j: int|
                0 <= j < i ==> !conflicts(other, #[trigger] rest@[j]),
            sshape(other) ==> item_set(other) && !item_has(other, first),
            sshape(other) ==> forall|j: int| 0 <= j < i ==> !item_has(other, #[trigger] rest@[j]),
        decreases rest@.len() - i,
    {
        if !char_ok(rest[i], other) {
            return false;
        }
        i += 1;
    }
    match hidden {
        Some(h) => char_ok(h, other),
        None => true,
    }
}

/// Whether no character below 256 is in both sets.
fn disjoint_bytes(set1: &ClassSet, set2: &ClassSet) -> (r: bool)
    ensures
        r && wf(set1.ranges@) && wf(set2.ranges@) ==> forall|c: u32|
            c < 256 ==> !(#[trigger] set1.spec_contains(c) && set2.spec_contains(c)),
        !r && wf(set1.ranges@) && wf(set2.ranges@) ==> exists|c: u32|
            c < 256 && #[trigger] set1.spec_contains(c) && set2.spec_contains(c),
{
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            wf(set1.ranges@) && wf(set2.ranges@) ==> forall|d: u32|
                d < c ==> !(#[trigger] set1.spec_contains(d) && set2.spec_contains(d)),
        decreases 256 - c,
    {
        if set1.contains(c) && set2.contains(c) {
            return false;
        }
        c += 1;
    }
    true
}

/// The types whose item is a set: `\d`, `\s`, `\w`, `\h`, `\v` and their
/// negations.
fn set_op(op: Op) -> (r: bool)
    ensures
        r == (op is Digit || op is NotDigit || op is Space || op is NotSpace || op is Word || op is NotWord
            || op is HSpace || op is NotHSpace || op is VSpace || op is NotVSpace),
{
    matches!(
        op,
        Op::Digit
            | Op::NotDigit
            | Op::Space
            | Op::NotSpace
            | Op::Word
            | Op::NotWord
            | Op::HSpace
            | Op::NotHSpace
            | Op::VSpace
            | Op::NotVSpace
    )
}

/// The types that take part in a match with newlines only: `\R`, `$`,
/// `\Z` and `$` in multiline mode.
fn line_op(op: Op) -> (r: bool)
    ensures
        r == (op is AnyNl || op is Doll || op is Eodn || op is DollM),
{
    matches!(op, Op::AnyNl | Op::Doll | Op::Eodn | Op::DollM)
}

/// Whether `c` is above `max` or outside `set`.
fn outside(set: &ClassSet, c: u32, max: u32) -> (r: bool)
    ensures
        r && wf(set.ranges@) && set.props@.len() == 0 && c <= max ==> !set.spec_contains(c),
        wf(set.ranges@) && !set.spec_contains(c) ==> r,
{
    c > max || !set.contains(c)
}

/// Whether no vertical space up to `max` is in `set`.
fn vspace_outside(set: &ClassSet, max: u32) -> (r: bool)
    ensures
        r && wf(set.ranges@) && set.props@.len() == 0 ==> forall|c: u32|
            c <= max && vspace(c) ==> !#[trigger] set.spec_contains(c),
        cg_pcre2_syntax::subset::dig_ranges(set) ==> r,
{
    proof {
        if cg_pcre2_syntax::subset::dig_ranges(set) {
            lemma_dig_set(set);
        }
    }
    outside(set, 0x0a, max) && outside(set, 0x0b, max) && outside(set, 0x0c, max) && outside(set, 0x0d, max) && outside(
        set,
        0x85,
        max,
    ) && outside(set, 0x2028, max) && outside(set, 0x2029, max)
}

/// Whether no newline up to `max` is in `set`: for `\R` (`any`) none of
/// the characters it starts with under `bsr` ([`bsr_char`]), else none of
/// the convention `nl`'s newlines ([`nl_char`]).
fn newlines_outside(set: &ClassSet, any: bool, nl: u32, bsr: u32, max: u32) -> (r: bool)
    ensures
        r && wf(set.ranges@) && set.props@.len() == 0 ==> forall|c: u32|
            c <= max && (if any {
                bsr_char(bsr, c)
            } else {
                nl_char(nl, c)
            }) ==> !#[trigger] set.spec_contains(c),
        !any && 1 <= nl <= 5 && cg_pcre2_syntax::subset::dig_ranges(set) ==> r,
{
    proof {
        if cg_pcre2_syntax::subset::dig_ranges(set) {
            lemma_dig_set(set);
        }
    }
    if any {
        if bsr == 2 {
            return outside(set, 0x0d, max) && outside(set, 0x0a, max);
        }
        return vspace_outside(set, max);
    }
    match nl {
        1 => outside(set, 0x0d, max),
        2 => outside(set, 0x0a, max),
        3 | 5 => outside(set, 0x0d, max) && outside(set, 0x0a, max),
        4 => vspace_outside(set, max),
        6 => outside(set, 0, max),
        _ => vspace_outside(set, max) && outside(set, 0, max),
    }
}

/// Whether every range ends below 256.
fn all_bytes(ranges: &[(u32, u32)]) -> (r: bool)
    ensures
        r ==> forall|c: int| c >= 256 ==> !#[trigger] covers(ranges@, c),
{
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            i <= ranges@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ranges@[j]).1 < 256,
        decreases ranges@.len() - i,
    {
        if ranges[i].1 >= 256 {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|c: int| c >= 256 implies !#[trigger] covers(ranges@, c) by {
            if covers(ranges@, c) {
                let k = choose|k: int| 0 <= k < ranges@.len() && #[trigger] in_range(ranges@[k], c);
                assert(ranges@[k].1 < 256);
            }
        }
    }
    true
}

/// Whether no character from 256 on is in a range of each list.
fn apart_high(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: bool)
    ensures
        r ==> forall|c: int| c >= 256 ==> !(#[trigger] covers(a@, c) && covers(b@, c)),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|x: int, y: int, c: int|
                0 <= x < i && 0 <= y < b@.len() && c >= 256 ==> !(#[trigger] in_range(a@[x], c) && #[trigger] in_range(
                    b@[y],
                    c,
                )),
        decreases a@.len() - i,
    {
        let mut j: usize = 0;
        while j < b.len()
            invariant
                i < a@.len(),
                j <= b@.len(),
                forall|x: int, y: int, c: int|
                    0 <= x < i && 0 <= y < b@.len() && c >= 256 ==> !(#[trigger] in_range(a@[x], c) && #[trigger] in_range(
                        b@[y],
                        c,
                    )),
                forall|y: int, c: int|
                    0 <= y < j && c >= 256 ==> !(#[trigger] in_range(a@[i as int], c) && #[trigger] in_range(b@[y], c)),
            decreases b@.len() - j,
        {
            let (a0, a1) = a[i];
            let (b0, b1) = b[j];
            let lo = if a0 > b0 { a0 } else { b0 };
            let lo = if lo > 256 { lo } else { 256 };
            let hi = if a1 < b1 { a1 } else { b1 };
            if lo <= hi {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    proof {
        assert forall|c: int| c >= 256 implies !(#[trigger] covers(a@, c) && covers(b@, c)) by {
            if covers(a@, c) && covers(b@, c) {
                let x = choose|x: int| 0 <= x < a@.len() && #[trigger] in_range(a@[x], c);
                let y = choose|y: int| 0 <= y < b@.len() && #[trigger] in_range(b@[y], c);
                assert(in_range(a@[x], c) && in_range(b@[y], c));
            }
        }
    }
    true
}

/// Whether the two lists are the same.
fn same_list(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: bool)
    ensures
        r ==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i].0 != b[i].0 || a[i].1 != b[i].1 {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// Whether no character up to `max` is in both sets: below 256 by
/// [`disjoint_bytes`], above it by the ranges.
fn sets_disjoint(a: &ClassSet, b: &ClassSet, max: u32) -> (r: bool)
    ensures
        r && wf(a.ranges@) && wf(b.ranges@) && a.props@.len() == 0 && b.props@.len() == 0 ==> forall|c: u32|
            c <= max ==> !(#[trigger] a.spec_contains(c) && b.spec_contains(c)),
        wf(a.ranges@) && wf(b.ranges@) && a.spec_contains(0x30) && b.spec_contains(0x30) ==> !r,
{
    if !disjoint_bytes(a, b) {
        return false;
    }
    if max < 256 {
        return true;
    }
    let ra = a.ranges.as_slice();
    let rb = b.ranges.as_slice();
    match (a.negated, b.negated) {
        (false, false) => apart_high(ra, rb),
        (true, false) => same_list(ra, rb) || all_bytes(rb),
        (false, true) => same_list(ra, rb) || all_bytes(ra),
        (true, true) => false,
    }
}

/// Whether `.` under the newline convention `nl` matches no character `\R`
/// starts with under `bsr`: under NEWLINE_ANY, where every vertical space
/// is a newline, and under NEWLINE_ANYCRLF with BSR_ANYCRLF.
fn dot_apart_from_bsr(nl: u32, bsr: u32) -> (r: bool)
    ensures
        r ==> forall|c: u32| !(#[trigger] dot_char(nl, c) && bsr_char(bsr, c)),
{
    nl == 4 || (nl == 5 && bsr == 2)
}

/// Whether two type items share no character up to `max`, by their sets:
/// `\z` takes part with none, `\R`, `$` and `\Z` with newlines only, `.`
/// with every character but the convention's newlines, and the set types
/// with their sets. `.` with dotall, `\C` and `\X` take part with every
/// character.
fn types_disjoint(base: Item<'_>, next: Item<'_>, max: u32) -> (out: bool)
    ensures
        out && item_ok(base) && item_ok(next) ==> disjoint_to(base, next, max),
        sshape(base) && sshape(next) && base is Type && next is Type ==> !out,
        dig_type(base) && doll_it(next) ==> out,
{
    match (base, next) {
        (Item::Type { op: l, set: ls, nl: ln, bsr: lb }, Item::Type { op: r, set: rs, nl: rn, bsr: rb }) => {
            if matches!(l, Op::Eod) || matches!(r, Op::Eod) {
                return true;
            }
            if matches!(l, Op::Any) && matches!(r, Op::AnyNl) {
                return dot_apart_from_bsr(ln, rb);
            }
            if matches!(l, Op::AnyNl) && matches!(r, Op::Any) {
                return dot_apart_from_bsr(rn, lb);
            }
            if let (Some(a), Some(b)) = (ls, rs) {
                if set_op(l) && set_op(r) {
                    proof {
                        // Two `\d` types share the digits.
                        if sshape(base) && sshape(next) {
                            lemma_dig_set(a);
                            lemma_dig_set(b);
                        }
                    }
                    return sets_disjoint(a, b, max);
                }
            }
            if let Some(a) = ls {
                if set_op(l) && line_op(r) {
                    return newlines_outside(a, matches!(r, Op::AnyNl), rn, rb, max);
                }
            }
            if let Some(b) = rs {
                if line_op(l) && set_op(r) {
                    return newlines_outside(b, matches!(l, Op::AnyNl), ln, lb, max);
                }
            }
            false
        },
        _ => false,
    }
}

/// Whether character `c` can never be matched by `other`, by upstream's
/// per-opcode rules.
fn char_ok(c: u32, other: Item<'_>) -> (r: bool)
    ensures
        r && item_ok(other) ==> !conflicts(other, c),
        sshape(other) ==> r == (item_set(other) && !item_has(other, c)),
        doll_it(other) ==> r == crate::compile::gseq::doll_free(c),
{
    proof {
        if dig_type(other) {
            lemma_dig_set(other->Type_set->Some_0);
        }
    }
    match other {
        Item::Chars { first, rest, hidden } => first != c && !in_slice(rest, c) && hidden != Some(c),
        Item::Not(set) | Item::Class { set, .. } => !set.contains(c),
        Item::Type { op, set, nl, .. } => match op {
            Op::Digit
            | Op::NotDigit
            | Op::Space
            | Op::NotSpace
            | Op::Word
            | Op::NotWord
            | Op::HSpace
            | Op::NotHSpace
            | Op::VSpace
            | Op::NotVSpace => match set {
                Some(s) => !s.contains(c),
                None => false,
            },
            // Upstream's list, the vertical spaces, whatever the BSR
            // setting: `\x0b+\R` stays as it is under BSR_ANYCRLF.
            Op::AnyNl => !in_vspace(c),
            // Upstream's list, the vertical spaces, and the convention's own
            // newlines: NUL under `NEWLINE_NUL`, which upstream's list leaves
            // out (`\x00+$` on `\0\0`).
            Op::Doll | Op::Eodn => !in_vspace(c) && !in_newline(nl, c),
            Op::Eod => true,
            Op::Any | Op::AllAny | Op::ExtUni | Op::DollM => false,
        },
        Item::Prop { pt, prop } => check_char_prop(c, pt, prop),
    }
}

/// Upstream's `check_char_prop()`: whether `c` can never match the
/// property item, by the matcher's rules (SPACE is every `\h` and `\v`
/// character and Z, as PCRE's space is). WORD is L, N, Mn and Pc, the
/// matcher's `\p{Xwd}`, where upstream has L, N and `_` (ABI-027).
fn check_char_prop(c: u32, pt: Pt, p: PropItem) -> (r: bool)
    ensures
        r && pt_of(p.prop) == Some(pt) ==> !p.spec_holds(c),
{
    let r = cg_pcre2_unicode::props(c);
    let group = r.category.group();
    let has = match (pt, p.prop) {
        (Pt::Lamp, _) => matches!(
            r.category,
            GeneralCategory::Lu | GeneralCategory::Ll | GeneralCategory::Lt
        ),
        (Pt::Gc, Property::Group(g)) => g == group,
        (Pt::Pc, Property::Category(cat)) => cat == r.category,
        (Pt::Sc, Property::Script(s)) => s == r.script,
        (Pt::Scx, Property::ScriptExtensions(s)) => s == r.script || r.in_script_extensions(s),
        (Pt::Alnum, _) => matches!(group, CategoryGroup::L | CategoryGroup::N),
        (Pt::Space | Pt::PxSpace, _) => {
            in_hspace(c) || in_vspace(c) || group == CategoryGroup::Z
        }
        // For `\w`, `\p{Xwd}` as the matcher has it: L, N, Mn and Pc.
        // Upstream's L, N and `_` leaves out the marks and the other
        // connectors, and possessifies past them (`\w+\x{300}` on
        // `a\x{300}`). For `\W`, upstream's set, which is inside the
        // matcher's: `c` can never match `\W` when it is a word character
        // either way, so cg-pcre2 possessifies no repeat upstream leaves
        // (`\x{300}+\W`).
        (Pt::Word, _) => {
            matches!(group, CategoryGroup::L | CategoryGroup::N) || if p.negated {
                c == 0x5f && matches!(r.category, GeneralCategory::Pc)
            } else {
                matches!(r.category, GeneralCategory::Mn | GeneralCategory::Pc)
            }
        },
        _ => return false,
    };
    has == p.negated
}

/// The value upstream stores with a property item (`pdata`): the category,
/// group or script number.
fn pdata(p: Property) -> u8 {
    match p {
        Property::Group(g) => g as u8,
        Property::Category(c) => c as u8,
        Property::Script(s) | Property::ScriptExtensions(s) => s as u8,
        _ => 0,
    }
}

/// Upstream's comparison of two property items through [`PROPPOSSTAB`]. Its
/// tables call some pairs disjoint that share characters (ABI-027), so
/// [`compare_props`] also asks [`props_disjoint`].
fn upstream_props(lt: Pt, l: PropItem, rt: Pt, r: PropItem) -> bool {
    let same = l.negated == r.negated;
    let lisprop = !l.negated;
    let risprop = !r.negated;
    let (ld, rd) = (pdata(l.prop), pdata(r.prop));
    let cat = |g: u8, c: u8| {
        CATPOSSTAB
            .get(usize::from(g))
            .and_then(|row| row.get(usize::from(c)))
            .is_some_and(|&v| v != 0)
    };
    let code = PROPPOSSTAB
        .get(lt as usize)
        .and_then(|row| row.get(rt as usize))
        .copied()
        .unwrap_or(0);
    let row = |n: u8, base: u8| {
        POSSPROPSTAB
            .get(usize::from(n.wrapping_sub(base)))
            .copied()
            .unwrap_or([0; 4])
    };
    match code {
        // Distinct groups of characters.
        1 => lisprop && risprop,
        // Categories of the same kind.
        2 => (ld == rd) != same,
        // The same special property, one negated.
        3 => !same,
        // Left general category, right particular category.
        4 => risprop && cat(ld, rd) == same,
        // Right general category, left particular category.
        5 => lisprop && cat(rd, ld) == same,
        // Left ALNUM, SPACE or WORD against a right general category.
        6..=8 => {
            let p = row(code, 6);
            risprop && lisprop == (rd != p[0] && rd != p[1] && (rd != p[2] || !lisprop))
        }
        // Right ALNUM, SPACE or WORD against a left general category.
        9..=11 => {
            let p = row(code, 9);
            lisprop && risprop == (ld != p[0] && ld != p[1] && (ld != p[2] || !risprop))
        }
        // Left special against a right particular category.
        12..=14 => {
            let p = row(code, 12);
            risprop && lisprop == (cat(p[0], rd) && cat(p[1], rd) && (rd != p[3] || !lisprop))
        }
        // Right special against a left particular category.
        15..=17 => {
            let p = row(code, 15);
            lisprop && risprop == (cat(p[0], ld) && cat(p[1], ld) && (ld != p[3] || !risprop))
        }
        _ => false,
    }
}


/// Whether two property items can be told apart: upstream's tables say so
/// and no character holds for both ([`props_disjoint`]). This
/// possessifies only where upstream does, and never past a character the
/// next item matches.
fn compare_props(lt: Pt, l: PropItem, rt: Pt, r: PropItem, memo: &mut ScriptMemo) -> (out: bool)
    requires
        old(memo).wf(),
    ensures
        final(memo).wf(),
        out && pt_of(l.prop) == Some(lt) && pt_of(r.prop) == Some(rt) ==> forall|c: u32|
            !(#[trigger] l.spec_holds(c) && r.spec_holds(c)),
{
    upstream_props(lt, l, rt, r) && props_disjoint(lt, l, rt, r, memo)
}

/// [`cat_holds`], in specifications.
spec fn cat_holds_spec(pt: Pt, p: PropItem, cat: GeneralCategory) -> Option<bool> {
    let group = cat.spec_group();
    match (pt, p.prop) {
        (Pt::Lamp, _) => Some((cat is Lu || cat is Ll || cat is Lt) != p.negated),
        (Pt::Gc, Property::Group(g)) => Some((g == group) != p.negated),
        (Pt::Pc, Property::Category(c)) => Some((c == cat) != p.negated),
        (Pt::Alnum, _) => Some((group is L || group is N) != p.negated),
        (Pt::Word, _) => Some((group is L || group is N || cat is Mn || cat is Pc) != p.negated),
        _ => None,
    }
}

/// Where [`cat_holds_spec`] answers, it is the property's test for every
/// character of that category.
proof fn lemma_cat_holds(pt: Pt, p: PropItem, c: u32)
    requires
        pt_of(p.prop) == Some(pt),
        cat_holds_spec(pt, p, cg_pcre2_unicode::props::spec_props(c).category) is Some,
    ensures
        p.spec_holds(c) == cat_holds_spec(pt, p, cg_pcre2_unicode::props::spec_props(c).category).unwrap(),
{
}

/// Every general category is `from_u8` of its number, which is below 30.
proof fn lemma_categories(g: GeneralCategory)
    ensures
        (g as u8) < 30,
        GeneralCategory::spec_from_u8(g as u8) == Some(g),
{
}

/// `from_u8(v)` is the category numbered `v`.
proof fn lemma_from_u8(v: u8, g: GeneralCategory)
    requires
        GeneralCategory::spec_from_u8(v) == Some(g),
    ensures
        g as u8 == v,
{
}

/// PCRE's white space, as `\p{Xsp}` and `\p{Xps}` read it.
spec fn is_space(c: u32) -> bool {
    cg_pcre2_unicode::props::spec_is_pcre_space(c) || cg_pcre2_unicode::props::spec_props(c).category.spec_group() is Z
}

/// The characters [`space_char`] lists are PCRE's spaces.
spec fn space_at(i: u32, c: u32) -> bool {
    ||| (i <= 4 && c == 0x09 + i)
    ||| (i == 5 && c == 0x20)
    ||| (i == 6 && c == 0x85)
    ||| (i == 7 && c == 0xa0)
    ||| (i == 8 && c == 0x1680)
    ||| (i == 9 && c == 0x180e)
    ||| (10 <= i <= 20 && c == 0x2000 + (i - 10))
    ||| (i == 21 && c == 0x2028)
    ||| (i == 22 && c == 0x2029)
    ||| (i == 23 && c == 0x202f)
    ||| (i == 24 && c == 0x205f)
    ||| (i == 25 && c == 0x3000)
}

/// Every PCRE space is listed.
proof fn lemma_space_listed(c: u32)
    requires
        cg_pcre2_unicode::props::spec_is_pcre_space(c),
    ensures
        exists|i: u32| i < 26 && #[trigger] space_at(i, c),
{
    if 0x09 <= c <= 0x0d {
        assert(space_at((c - 0x09) as u32, c));
    } else if c == 0x20 {
        assert(space_at(5, c));
    } else if c == 0x85 {
        assert(space_at(6, c));
    } else if c == 0xa0 {
        assert(space_at(7, c));
    } else if c == 0x1680 {
        assert(space_at(8, c));
    } else if c == 0x180e {
        assert(space_at(9, c));
    } else if 0x2000 <= c <= 0x200a {
        assert(space_at((c - 0x2000 + 10) as u32, c));
    } else if c == 0x2028 {
        assert(space_at(21, c));
    } else if c == 0x2029 {
        assert(space_at(22, c));
    } else if c == 0x202f {
        assert(space_at(23, c));
    } else if c == 0x205f {
        assert(space_at(24, c));
    } else {
        assert(space_at(25, c));
    }
}

/// For a property item whose test reads only the character's general
/// category, whether it holds for category `cat`; `None` for the others.
fn cat_holds(pt: Pt, p: PropItem, cat: GeneralCategory) -> (out: Option<bool>)
    ensures
        out == cat_holds_spec(pt, p, cat),
{
    let group = cat.group();
    let has = match (pt, p.prop) {
        (Pt::Lamp, _) => matches!(cat, GeneralCategory::Lu | GeneralCategory::Ll | GeneralCategory::Lt),
        (Pt::Gc, Property::Group(g)) => g == group,
        (Pt::Pc, Property::Category(c)) => c == cat,
        (Pt::Alnum, _) => matches!(group, CategoryGroup::L | CategoryGroup::N),
        (Pt::Word, _) => {
            matches!(group, CategoryGroup::L | CategoryGroup::N)
                || matches!(cat, GeneralCategory::Mn | GeneralCategory::Pc)
        },
        _ => return None,
    };
    Some(has != p.negated)
}

/// Whether no general category holds for both items; `None` when one of
/// them reads more than the category.
fn cats_disjoint(lt: Pt, l: PropItem, rt: Pt, r: PropItem) -> (out: Option<bool>)
    ensures
        out == Some(true) && pt_of(l.prop) == Some(lt) && pt_of(r.prop) == Some(rt) ==> forall|c: u32|
            !(#[trigger] l.spec_holds(c) && r.spec_holds(c)),
{
    let mut v: u8 = 0;
    while v < 30
        invariant
            v <= 30,
            forall|g: GeneralCategory|
                (g as u8) < v ==> cat_holds_spec(lt, l, g) is Some && cat_holds_spec(rt, r, g) is Some && !(
                    #[trigger] cat_holds_spec(lt, l, g) == Some(true) && cat_holds_spec(rt, r, g) == Some(true)),
        decreases 30 - v,
    {
        proof {
            assert forall|g: GeneralCategory| (g as u8) == v implies GeneralCategory::spec_from_u8(v) == Some(g) by {
                lemma_categories(g);
            }
        }
        if let Some(cat) = GeneralCategory::from_u8(v) {
            proof {
                lemma_from_u8(v, cat);
            }
            match (cat_holds(lt, l, cat), cat_holds(rt, r, cat)) {
                (Some(a), Some(b)) => {
                    if a && b {
                        return Some(false);
                    }
                },
                _ => return None,
            }
        }
        v += 1;
    }
    proof {
        assert forall|c: u32|
            pt_of(l.prop) == Some(lt) && pt_of(r.prop) == Some(rt) implies !(#[trigger] l.spec_holds(c) && r.spec_holds(
                c,
            )) by {
            let g = cg_pcre2_unicode::props::spec_props(c).category;
            lemma_categories(g);
            assert(cat_holds_spec(lt, l, g) is Some && cat_holds_spec(rt, r, g) is Some);
            lemma_cat_holds(lt, l, c);
            lemma_cat_holds(rt, r, c);
        }
    }
    Some(true)
}

/// The characters PCRE counts as white space beside Z (`\h` and `\v`),
/// in order; `None` past the last.
fn space_char(i: u32) -> (out: Option<u32>)
    ensures
        out matches Some(c) ==> space_at(i, c),
        i < 26 ==> out is Some,
{
    match i {
        0..=4 => Some(0x09 + i),
        5 => Some(0x20),
        6 => Some(0x85),
        7 => Some(0xa0),
        8 => Some(0x1680),
        9 => Some(0x180e),
        10..=20 => Some(0x2000 + (i - 10)),
        21 => Some(0x2028),
        22 => Some(0x2029),
        23 => Some(0x202f),
        24 => Some(0x205f),
        25 => Some(0x3000),
        _ => None,
    }
}

/// Whether the category-read item `other` holds for no character of the
/// space item (`\s`, `\p{Xsp}`, `\p{Xps}`): none of Z, and none of the
/// listed spaces' categories. With `negated`, the space item is `\S`:
/// `other` must hold only for spaces, which is Z.
fn space_disjoint(negated: bool, ot: Pt, other: PropItem) -> (out: bool)
    ensures
        out && pt_of(other.prop) == Some(ot) ==> forall|c: u32|
            (is_space(c) != negated) ==> !#[trigger] other.spec_holds(c),
{
    let mut v: u8 = 0;
    while v < 30
        invariant
            v <= 30,
            forall|g: GeneralCategory|
                (g as u8) < v ==> (#[trigger] cat_holds_spec(ot, other, g)) is Some && (cat_holds_spec(ot, other, g)
                    == Some(true) ==> (g.spec_group() is Z) == negated),
        decreases 30 - v,
    {
        proof {
            assert forall|g: GeneralCategory| (g as u8) == v implies GeneralCategory::spec_from_u8(v) == Some(g) by {
                lemma_categories(g);
            }
        }
        if let Some(cat) = GeneralCategory::from_u8(v) {
            proof {
                lemma_from_u8(v, cat);
            }
            match cat_holds(ot, other, cat) {
                Some(holds) => {
                    let z = cat.group() == CategoryGroup::Z;
                    if holds && (z != negated) {
                        return false;
                    }
                },
                None => return false,
            }
        }
        v += 1;
    }
    if negated {
        proof {
            assert forall|c: u32|
                pt_of(other.prop) == Some(ot) && (is_space(c) != negated) implies !#[trigger] other.spec_holds(c) by {
                let g = cg_pcre2_unicode::props::spec_props(c).category;
                lemma_categories(g);
                assert(cat_holds_spec(ot, other, g) is Some);
                lemma_cat_holds(ot, other, c);
            }
        }
        return true;
    }
    let mut i: u32 = 0;
    while i < 26
        invariant
            !negated,
            forall|g: GeneralCategory|
                (#[trigger] cat_holds_spec(ot, other, g)) is Some && (cat_holds_spec(ot, other, g) == Some(true)
                    ==> (g.spec_group() is Z) == negated),
            forall|j: u32, d: u32|
                j < i && #[trigger] space_at(j, d) ==> cat_holds_spec(
                    ot,
                    other,
                    cg_pcre2_unicode::props::spec_props(d).category,
                ) == Some(false),
        decreases 26 - i,
    {
        let Some(c) = space_char(i) else {
            return true;
        };
        if cat_holds(ot, other, cg_pcre2_unicode::props(c).category) != Some(false) {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|c: u32|
            pt_of(other.prop) == Some(ot) && (is_space(c) != negated) implies !#[trigger] other.spec_holds(c) by {
            let g = cg_pcre2_unicode::props::spec_props(c).category;
            lemma_categories(g);
            assert(cat_holds_spec(ot, other, g) is Some);
            lemma_cat_holds(ot, other, c);
            if cg_pcre2_unicode::props::spec_is_pcre_space(c) {
                lemma_space_listed(c);
                let j = choose|j: u32| j < 26 && #[trigger] space_at(j, c);
                assert(cat_holds_spec(ot, other, g) == Some(false));
            }
        }
    }
    true
}

/// `Script_Extensions` if `scx`, else `Script`, of script `s`.
spec fn script_prop(scx: bool, s: Script) -> Property {
    if scx {
        Property::ScriptExtensions(s)
    } else {
        Property::Script(s)
    }
}

/// No code point has both `a` and `b`.
spec fn props_apart(a: Property, b: Property) -> bool {
    forall|cp: u32|
        !(#[trigger] cg_pcre2_unicode::props::spec_has_property(cp, a)
            && cg_pcre2_unicode::props::spec_has_property(cp, b))
}

/// A script property's kind (`Script_Extensions` or `Script`) and script.
fn script_key(p: Property) -> (r: Option<(bool, Script)>)
    ensures
        r matches Some((k, s)) ==> p == script_prop(k, s),
{
    match p {
        Property::Script(s) => Some((false, s)),
        Property::ScriptExtensions(s) => Some((true, s)),
        _ => None,
    }
}

/// The answers `scripts_disjoint` gave for one repeated property against
/// the properties after it. A walk compares one repeat with each item it
/// can reach, from up to `CALL_LIMIT` frames, and `scripts_disjoint` reads
/// every record of the tables, so without this a long run of script items
/// costs that scan per frame and item; with it, once per pair.
struct ScriptMemo {
    /// The repeated property the answers are for: its kind and script.
    base: Option<(bool, Script)>,
    /// At a script's number, plus `SCRIPT_SLOTS` for `Script_Extensions`:
    /// that script and whether it shares no character with `base`.
    answers: Vec<Option<(Script, bool)>>,
}

/// One slot per `u8` script number.
const SCRIPT_SLOTS: usize = 256;

impl ScriptMemo {
    /// Every recorded `true` is a pair that shares no character.
    spec fn wf(&self) -> bool {
        forall|i: int|
            0 <= i < self.answers@.len() ==> match #[trigger] self.answers@[i] {
                Some((s, true)) => self.base matches Some((k, t)) && props_apart(
                    script_prop(k, t),
                    script_prop(i >= SCRIPT_SLOTS, s),
                ),
                _ => true,
            }
    }

    fn new() -> (r: Result<Self, CompileError>)
        ensures
            r matches Ok(m) ==> m.wf(),
            crate::compile::subset::heap_err(r),
    {
        // The slots come with the first pair asked about: most patterns
        // have no script items.
        Ok(ScriptMemo { base: None, answers: Vec::new() })
    }

    /// [`scripts_disjoint`](cg_pcre2_unicode::props::scripts_disjoint), with
    /// the answers for one `a` kept.
    fn disjoint(&mut self, a: Property, b: Property) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r ==> props_apart(a, b),
    {
        let (Some((ka, sa)), Some((kb, sb))) = (script_key(a), script_key(b)) else {
            return cg_pcre2_unicode::props::scripts_disjoint(a, b);
        };
        let same = match self.base {
            Some((k, s)) => k == ka && s == sa,
            None => false,
        };
        if !same && self.answers.is_empty() {
            self.base = Some((ka, sa));
            // Without room for the slots, every pair is asked of the tables.
            if let Ok(answers) = filled(2 * SCRIPT_SLOTS, None) {
                self.answers = answers;
            }
        } else if !same {
            self.base = Some((ka, sa));
            let mut i: usize = 0;
            let n = self.answers.len();
            while i < n
                invariant
                    n == self.answers@.len(),
                    forall|j: int| 0 <= j < i ==> #[trigger] self.answers@[j] is None,
                decreases n - i,
            {
                self.answers.set(i, None);
                i += 1;
            }
        }
        let i = usize::from(sb as u8) + if kb { SCRIPT_SLOTS } else { 0 };
        if let Some(&Some((s, d))) = self.answers.get(i) {
            if s == sb {
                return d;
            }
        }
        let d = cg_pcre2_unicode::props::scripts_disjoint(a, b);
        if i < self.answers.len() {
            self.answers.set(i, Some((sb, d)));
        }
        d
    }
}

/// Whether no character holds for both property items, decided where it
/// can be: items read only by category (all 30 categories), a space item
/// against one of those or against its own negation, a script against
/// another script or a negation of one, a script extension or `Xuc`
/// against its own negation, and two scripts or script extensions that
/// the tables say share no character (`scripts_disjoint`, through
/// `memo`). Every other pair is `false`.
fn props_disjoint(lt: Pt, l: PropItem, rt: Pt, r: PropItem, memo: &mut ScriptMemo) -> (out: bool)
    requires
        old(memo).wf(),
    ensures
        final(memo).wf(),
        out && pt_of(l.prop) == Some(lt) && pt_of(r.prop) == Some(rt) ==> forall|c: u32|
            !(#[trigger] l.spec_holds(c) && r.spec_holds(c)),
{
    let lspace = matches!(lt, Pt::Space | Pt::PxSpace);
    let rspace = matches!(rt, Pt::Space | Pt::PxSpace);
    if lspace && rspace {
        return l.negated != r.negated;
    }
    if lspace {
        return space_disjoint(l.negated, rt, r);
    }
    if rspace {
        return space_disjoint(r.negated, lt, l);
    }
    match (l.prop, r.prop) {
        // A character has one script.
        (Property::Script(a), Property::Script(b)) => match (l.negated, r.negated) {
            (false, false) => a != b,
            (false, true) | (true, false) => a == b,
            (true, true) => false,
        },
        // Its script is one of its script extensions; two scripts with a
        // character in common (`\p{Greek}` and `\p{Latin}` at U+00B7) are
        // told apart by the tables.
        (Property::Script(a), Property::ScriptExtensions(b)) => match (l.negated, r.negated) {
            (false, true) => a == b,
            (false, false) => a != b && memo.disjoint(l.prop, r.prop),
            _ => false,
        },
        (Property::ScriptExtensions(a), Property::Script(b)) => match (l.negated, r.negated) {
            (true, false) => a == b,
            (false, false) => a != b && memo.disjoint(l.prop, r.prop),
            _ => false,
        },
        // `Xuc`, which no category decides, against its own negation.
        (Property::Xuc, Property::Xuc) => l.negated != r.negated,
        (Property::ScriptExtensions(a), Property::ScriptExtensions(b)) => match (l.negated, r.negated) {
            (false, true) | (true, false) => a == b,
            (false, false) => a != b && memo.disjoint(l.prop, r.prop),
            (true, true) => false,
        },
        _ => cats_disjoint(lt, l, rt, r) == Some(true),
    }
}

} // verus!

verus! {

// ---- The pattern tree ----

/// Parent links for the nodes reachable from the root.
struct Tree {
    /// The parent of each node; `usize::MAX` for the root and for nodes
    /// the root does not reach.
    parent: Vec<usize>,
    /// For a member of a [`NodeKind::Concat`], the next member.
    next: Vec<Option<NodeId>>,
    reachable: Vec<bool>,
    /// For a member of a [`NodeKind::Concat`], its place in the sequence.
    #[allow(dead_code)]
    pos: Ghost<Seq<int>>,
}

/// The children the walk's measure counts: a sequence's or an
/// alternation's members, a group's body and a repeat's child.
spec fn kids(kind: &NodeKind) -> Seq<NodeId> {
    match kind {
        NodeKind::Concat(items) => items@,
        NodeKind::Alternation(items) => items@,
        NodeKind::Group(c) => seq![*c],
        NodeKind::Atomic(c) => seq![*c],
        NodeKind::Capture { child: c, .. } => seq![*c],
        NodeKind::Repeat(r) => seq![r.child],
        _ => Seq::empty(),
    }
}

/// `x` sits at its recorded place in the sequence `items`, and its `next`
/// link names the member after it.
spec fn linked(pos: Seq<int>, next: Seq<Option<NodeId>>, items: Seq<NodeId>, x: int) -> bool {
    let j = pos[x];
    &&& 0 <= j < items.len()
    &&& items[j].spec_index() == x
    &&& next[x] == if j + 1 < items.len() {
        Some(items[j + 1])
    } else {
        None
    }
}

/// The children of node `i` are reachable and name `i` as their parent;
/// a sequence's members are at their places.
spec fn kids_linked(
    parent: Seq<usize>,
    reachable: Seq<bool>,
    pos: Seq<int>,
    ir: &Ir,
    i: int,
) -> bool {
    let ks = kids(&ir.nodes@[i].kind);
    &&& forall|j: int|
        #![trigger ks[j]]
        0 <= j < ks.len() ==> {
            &&& parent[ks[j].spec_index() as int] == i
            &&& reachable[ks[j].spec_index() as int]
        }
    &&& (ir.nodes@[i].kind matches NodeKind::Concat(items) ==> forall|j: int|
        #![trigger items@[j]]
        0 <= j < items@.len() ==> pos[items@[j].spec_index() as int] == j)
}

/// The links agree with the arena for the nodes from `from` on: parents
/// above their children, sequences' members at their places, and every
/// child of a reachable node linked to it.
spec fn links_ok(
    parent: Seq<usize>,
    next: Seq<Option<NodeId>>,
    reachable: Seq<bool>,
    pos: Seq<int>,
    ir: &Ir,
    from: int,
) -> bool {
    let n = ir.nodes@.len();
    &&& parent.len() == n
    &&& next.len() == n
    &&& reachable.len() == n
    &&& pos.len() == n
    &&& forall|x: int|
        #![trigger parent[x]]
        0 <= x < n && parent[x] != usize::MAX ==> {
            let p = parent[x] as int;
            &&& x < p < n
            &&& from <= p
            &&& reachable[p]
            &&& reachable[x]
            &&& (ir.nodes@[p].kind matches NodeKind::Concat(items) ==> linked(
                pos,
                next,
                items@,
                x,
            ))
        }
    &&& forall|x: int|
        #![trigger next[x]]
        0 <= x < n && parent[x] == usize::MAX ==> next[x] is None
    &&& forall|k: int|
        #![trigger reachable[k]]
        from <= k < n && reachable[k] ==> kids_linked(parent, reachable, pos, ir, k)
}

/// Linking children to `i` changed each node at most once: from no parent
/// to `i`, a node below `i` that is now reachable.
spec fn grown(p0: Seq<usize>, r0: Seq<bool>, p1: Seq<usize>, r1: Seq<bool>, i: int) -> bool {
    &&& p1.len() == p0.len()
    &&& r1.len() == r0.len()
    &&& forall|x: int|
        #![trigger p1[x]]
        #![trigger p0[x]]
        #![trigger r1[x]]
        0 <= x < p0.len() ==> (p1[x] == p0[x] && r1[x] == r0[x]) || (p0[x] == usize::MAX && p1[x]
            == i && r1[x] && x < i)
}

/// Each member of `items` at its place in `pos`.
spec fn place(items: Seq<NodeId>, pos: Seq<int>) -> Seq<int> {
    Seq::new(
        pos.len(),
        |x: int|
            if exists|j: int| 0 <= j < items.len() && items[j].spec_index() == x {
                choose|j: int| 0 <= j < items.len() && items[j].spec_index() == x
            } else {
                pos[x]
            },
    )
}

proof fn lemma_grown_trans(
    p0: Seq<usize>,
    r0: Seq<bool>,
    p1: Seq<usize>,
    r1: Seq<bool>,
    p2: Seq<usize>,
    r2: Seq<bool>,
    i: int,
)
    requires
        0 <= i < usize::MAX,
        grown(p0, r0, p1, r1, i),
        grown(p1, r1, p2, r2, i),
    ensures
        grown(p0, r0, p2, r2, i),
{
    assert forall|x: int| #![trigger p2[x]] 0 <= x < p0.len() implies ((p2[x] == p0[x] && r2[x] == r0[x]) || (p0[x]
        == usize::MAX && p2[x] == i && r2[x] && x < i)) by {
        assert(x < p1.len());
        assert((p1[x] == p0[x] && r1[x] == r0[x]) || (p0[x] == usize::MAX && p1[x] == i && r1[x] && x < i));
        assert((p2[x] == p1[x] && r2[x] == r1[x]) || (p1[x] == usize::MAX && p2[x] == i && r2[x] && x < i));
    }
    assert(p2.len() == p0.len());
}

/// PW5: the nodes with no parent yet, which pay for [`Tree::new`]'s
/// links: each [`link`] gives one of them a parent.
spec fn nfree(p: Seq<usize>) -> nat
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else {
        nfree(p.drop_last()) + if p.last() == usize::MAX {
            1nat
        } else {
            0nat
        }
    }
}

/// A table with no parent set has every node free.
proof fn lemma_nfree_all(p: Seq<usize>)
    requires
        forall|x: int| 0 <= x < p.len() ==> #[trigger] p[x] == usize::MAX,
    ensures
        nfree(p) == p.len(),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_nfree_all(p.drop_last());
    }
}

/// Setting a free node's parent frees one node fewer.
proof fn lemma_nfree_update(p: Seq<usize>, c: int, v: usize)
    requires
        0 <= c < p.len(),
        p[c] == usize::MAX,
        v != usize::MAX,
    ensures
        nfree(p.update(c, v)) + 1 == nfree(p),
    decreases p.len(),
{
    let q = p.update(c, v);
    if c == p.len() - 1 {
        assert(q.drop_last() =~= p.drop_last());
    } else {
        assert(q.drop_last() =~= p.drop_last().update(c, v));
        lemma_nfree_update(p.drop_last(), c, v);
    }
}

/// Makes `c` a child of `i`: false if it is not below `i`, or already has
/// a parent.
fn link(parent: &mut Vec<usize>, reachable: &mut Vec<bool>, i: usize, c: NodeId) -> (ok: bool)
    requires
        i < usize::MAX,
        i < old(parent)@.len(),
        old(parent)@.len() == old(reachable)@.len(),
    ensures
        nfree(final(parent)@) + (if ok {
            1nat
        } else {
            0nat
        }) == nfree(old(parent)@),
        ok ==> grown(old(parent)@, old(reachable)@, final(parent)@, final(reachable)@, i as int),
        ok ==> final(parent)@[c.spec_index() as int] == i && final(reachable)@[c.spec_index() as int],
        ok ==> c.spec_index() < i && old(parent)@[c.spec_index() as int] == usize::MAX,
        c.spec_index() < i && old(parent)@[c.spec_index() as int] == usize::MAX ==> ok,
        ok ==> forall|x: int|
            #![trigger final(parent)@[x]]
            0 <= x < old(parent)@.len() && final(parent)@[x] != old(parent)@[x] ==> x == c.spec_index(),
{
    let ci = c.index();
    if ci >= i {
        return false;
    }
    let Some(p) = parent.get_mut(ci) else {
        return false;
    };
    if *p != usize::MAX {
        proof {
            assert(parent@ =~= old(parent)@);
        }
        return false;
    }
    let Some(r) = reachable.get_mut(ci) else {
        return false;
    };
    *p = i;
    *r = true;
    proof {
        assert(parent@ =~= old(parent)@.update(ci as int, i));
        lemma_nfree_update(old(parent)@, ci as int, i);
    }
    true
}

/// Makes every member of `items` a child of `i`: false if one is not below
/// `i` or already has a parent (a member named twice does). PW5: one round
/// per member it tries, each but a failed one paid by a node it frees no
/// more ([`nfree`]).
fn link_items(
    parent: &mut Vec<usize>,
    reachable: &mut Vec<bool>,
    i: usize,
    items: &[NodeId],
    Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>,
) -> (ok: bool)
    requires
        i < usize::MAX,
        i < old(parent)@.len(),
        old(parent)@.len() == old(reachable)@.len(),
    ensures
        final(s).n >= old(s).n,
        nfree(final(parent)@) + (final(s).n - old(s).n) <= nfree(old(parent)@) + if ok {
            0int
        } else {
            1int
        },
        ok ==> final(s).n == old(s).n + items@.len(),
        ok ==> grown(old(parent)@, old(reachable)@, final(parent)@, final(reachable)@, i as int),
        ok ==> forall|j: int|
            #![trigger items@[j]]
            0 <= j < items@.len() ==> {
                &&& items@[j].spec_index() < i
                &&& final(parent)@[items@[j].spec_index() as int] == i
                &&& final(reachable)@[items@[j].spec_index() as int]
                &&& old(parent)@[items@[j].spec_index() as int] == usize::MAX
            },
        ok ==> forall|j1: int, j2: int|
            0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (#[trigger] items@[
                j2
            ]).spec_index(),
        ok ==> forall|x: int|
            #![trigger final(parent)@[x]]
            0 <= x < old(parent)@.len() && final(parent)@[x] != old(parent)@[x] ==> exists|j: int|
                0 <= j < items@.len() && items@[j].spec_index() == x,
        (forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i && old(parent)@[items@[j].spec_index() as int]
            == usize::MAX) && (forall|j1: int, j2: int| 0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() < (#[trigger] items@[j2]).spec_index()) ==> ok,
{
    let ghost p0 = parent@;
    let ghost r0 = reachable@;
    let ghost fresh = (forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i && p0[items@[j].spec_index() as int]
        == usize::MAX) && (forall|j1: int, j2: int| 0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() < (#[trigger] items@[j2]).spec_index());
    let mut j: usize = 0;
    while j < items.len()
        invariant
            j <= items@.len(),
            grown(p0, r0, parent@, reachable@, i as int),
            forall|k: int|
                #![trigger items@[k]]
                0 <= k < j ==> {
                    &&& items@[k].spec_index() < i
                    &&& parent@[items@[k].spec_index() as int] == i
                    &&& reachable@[items@[k].spec_index() as int]
                    &&& p0[items@[k].spec_index() as int] == usize::MAX
                },
            forall|j1: int, j2: int|
                0 <= j1 < j2 < j ==> (#[trigger] items@[j1]).spec_index() != (#[trigger] items@[
                    j2
                ]).spec_index(),
            forall|x: int|
                #![trigger parent@[x]]
                0 <= x < p0.len() && parent@[x] != p0[x] ==> exists|k: int|
                    0 <= k < j && items@[k].spec_index() == x,
            fresh ==> forall|k: int| j <= k < items@.len() ==> parent@[(#[trigger] items@[k]).spec_index() as int] == usize::MAX,
            s.n == old(s).n + j,
            nfree(parent@) + j == nfree(p0),
        decreases items@.len() - j,
    {
        // PW5: one round per member.
        proof {
            s.n = s.n + 1;
        }
        let ghost pj = parent@;
        let ghost rj = reachable@;
        if !link(parent, reachable, i, items[j]) {
            return false;
        }
        proof {
            let c = items@[j as int].spec_index() as int;
            lemma_grown_trans(p0, r0, pj, rj, parent@, reachable@, i as int);
            assert(pj[c] == usize::MAX);
            assert forall|j1: int| 0 <= j1 < j implies items@[j1].spec_index() != c by {
                assert(pj[items@[j1].spec_index() as int] == i);
            }
            if fresh {
                assert forall|k: int| j + 1 <= k < items@.len() implies parent@[(#[trigger] items@[k]).spec_index() as int] == usize::MAX by {
                    assert(items@[j as int].spec_index() < items@[k].spec_index());
                    assert(pj[items@[k].spec_index() as int] == usize::MAX);
                }
            }
            assert forall|x: int|
                #![trigger parent@[x]]
                0 <= x < p0.len() && parent@[x] != p0[x] implies exists|k: int|
                    0 <= k < j + 1 && items@[k].spec_index() == x by {
                if parent@[x] != pj[x] {
                    assert(items@[j as int].spec_index() == x);
                } else {
                    assert(pj[x] != p0[x]);
                }
            }
        }
        j += 1;
    }
    true
}

/// The steps the walk takes from the start of node `k` to its end, at
/// most: two for the node, and each counted child's steps and one more.
spec fn cross(ir: &Ir, k: int) -> nat
    decreases k, (if 0 <= k < ir.nodes@.len() {
        kids(&ir.nodes@[k].kind).len() as int
    } else {
        0
    }) + 1,
{
    if 0 <= k < ir.nodes@.len() {
        2 + rest(ir, kids(&ir.nodes@[k].kind), 0, k)
    } else {
        2
    }
}

/// [`cross`] and one, summed over `s` from `i` on, for the members below
/// `k`.
spec fn rest(ir: &Ir, s: Seq<NodeId>, i: int, k: int) -> nat
    decreases k, s.len() - i,
{
    if 0 <= i < s.len() {
        let c = s[i].spec_index() as int;
        (if 0 <= c < k {
            cross(ir, c) + 1
        } else {
            0
        }) + rest(ir, s, i + 1, k)
    } else {
        0
    }
}

/// The steps the walk takes from the end of node `x` to the end of the
/// pattern, at most: up through the parents, across the members after `x`
/// in a sequence.
spec fn beyond(t: &Tree, ir: &Ir, x: int) -> nat
    decreases ir.nodes@.len() - x,
{
    let n = ir.nodes@.len();
    if 0 <= x < n && x < t.parent@.len() && x < t.pos@.len() {
        let p = t.parent@[x] as int;
        if x < p < n {
            match &ir.nodes@[p].kind {
                NodeKind::Concat(items) => 1 + rest(ir, items@, t.pos@[x] + 1, p) + beyond(t, ir, p),
                _ => 1 + beyond(t, ir, p),
            }
        } else {
            0
        }
    } else {
        0
    }
}

proof fn lemma_rest_ge(ir: &Ir, s: Seq<NodeId>, i: int, k: int, j: int)
    requires
        0 <= i <= j < s.len(),
        0 <= s[j].spec_index() < k,
    ensures
        rest(ir, s, i, k) >= cross(ir, s[j].spec_index() as int) + 1 + rest(ir, s, j + 1, k),
    decreases j - i,
{
    if i < j {
        lemma_rest_ge(ir, s, i + 1, k, j);
    }
}

/// The sum of [`cross`] over the first `k` nodes (PW5's `C`).
spec fn csum(ir: &Ir, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        csum(ir, k - 1) + cross(ir, k - 1)
    }
}

proof fn lemma_csum_mono(ir: &Ir, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        csum(ir, a) <= csum(ir, b),
    decreases b,
{
    if a < b {
        lemma_csum_mono(ir, a, b - 1);
    }
}

/// [`rest`] from `i` on is at most [`rest`] from the start.
proof fn lemma_rest_le(ir: &Ir, s: Seq<NodeId>, i: int, k: int)
    requires
        0 <= i,
    ensures
        rest(ir, s, i, k) <= rest(ir, s, 0, k),
    decreases i,
{
    if i > 0 {
        lemma_rest_le(ir, s, i - 1, k);
    }
}

/// From the end of node `x` the walk's steps left are at most the
/// [`cross`]es of the nodes above `x`: every parent is above its child,
/// and its step and the members after `x` are part of its own [`cross`].
proof fn lemma_beyond_le(t: &Tree, ir: &Ir, x: int)
    requires
        ir.wf(),
        t.inv(ir),
        0 <= x < ir.nodes@.len(),
    ensures
        beyond(t, ir, x) + csum(ir, x + 1) <= csum(ir, ir.nodes@.len() as int),
    decreases ir.nodes@.len() - x,
{
    let n = ir.nodes@.len() as int;
    let p = t.parent@[x] as int;
    // The arena's length is a `usize`, so no parent (`usize::MAX`) is
    // below it.
    assert(ir.nodes.len() == n);
    if t.parent@[x] != usize::MAX {
        assert(x < p < n);
        lemma_beyond_le(t, ir, p);
        lemma_csum_mono(ir, x + 1, p);
        match &ir.nodes@[p].kind {
            NodeKind::Concat(items) => {
                lemma_rest_le(ir, items@, t.pos@[x] + 1, p);
            },
            _ => {},
        }
    } else {
        lemma_csum_mono(ir, x + 1, n);
    }
}

/// Every cursor's steps left are at most the [`cross`]es of the arena.
proof fn lemma_cost_le(t: &Tree, ir: &Ir, c: Cursor)
    requires
        ir.wf(),
        t.inv(ir),
    ensures
        cost(t, ir, c) <= csum(ir, ir.nodes@.len() as int),
{
    let n = ir.nodes@.len() as int;
    match c {
        Cursor::Enter(x) => {
            let i = x.spec_index() as int;
            if i < n {
                lemma_beyond_le(t, ir, i);
            } else {
                lemma_csum_mono(ir, 1, n);
                assert(csum(ir, 0) == 0);
                assert(csum(ir, 1) == cross(ir, 0));
            }
        },
        Cursor::Leave(x) => {
            let i = x.spec_index() as int;
            if i < n {
                lemma_beyond_le(t, ir, i);
                lemma_csum_mono(ir, 0, i + 1);
            }
        },
        Cursor::Done(_) => {},
    }
}

/// Fewer calls left is `k` less weight per call. The minimum length's
/// bound (`study::MinLength`, PW5) uses it for its `kf` as well.
pub(crate) proof fn lemma_kp_mul(a: int, b: int, k: int)
    requires
        0 <= a <= b,
        k >= 1,
    ensures
        0 <= a * k <= b * k,
        a < b ==> a * k + k <= b * k,
{
    assert(0 <= a * k <= b * k) by (nonlinear_arith)
        requires
            0 <= a <= b,
            k >= 1,
    ;
    if a < b {
        assert(a * k + k <= b * k) by (nonlinear_arith)
            requires
                a + 1 <= b,
                k >= 1,
        ;
    }
}

/// A stack of frames weighs at least one per frame.
proof fn lemma_load_pos(t: &Tree, ir: &Ir, s: Seq<Frame>, b: nat)
    ensures
        s.len() > 0 ==> load(t, ir, s, b) >= 1,
{
    if s.len() > 0 {
        lemma_weigh_pos(t, ir, s.last(), b);
    }
}

/// What one call can bring to the walk's stack (PW5): a started frame's
/// steps left, at most [`csum`], times the base, and one.
spec fn kp(ir: &Ir) -> nat {
    csum(ir, ir.nodes@.len() as int) * base(ir) + 1
}

/// PW5: the most rounds [`Tree::new`] takes over `ir`'s `N` nodes: `3 N`
/// for its three tables, `N` for its pass and `2 N` for its links.
spec fn tree_bound(ir: &Ir) -> int {
    6 * (ir.nodes@.len() as int)
}

/// PW5: the members the first `k` nodes' sequences and alternations
/// name ([`items_of`]), PW5's `L` for `k` the arena's length.
spec fn isum(ir: &Ir, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        isum(ir, k - 1) + items_of(&ir.nodes@[k - 1].kind)
    }
}

/// PW5: the most rounds [`consumes`] takes over `ir`'s `N` nodes: `N`
/// for its table, `N` for its pass and `L` ([`isum`]) for its loops over
/// the lists' members.
spec fn consumes_bound(ir: &Ir) -> int {
    2 * (ir.nodes@.len() as int) + isum(ir, ir.nodes@.len() as int)
}

/// PW5: the most rounds [`Walker::new`] takes over `ir`'s `N` nodes:
/// `4 N` for its `seen` table and [`consumes_bound`], `6 N + L`.
spec fn walker_bound(ir: &Ir) -> int {
    4 * (ir.nodes@.len() as int) + consumes_bound(ir)
}

/// PW5: the most rounds building the [`Tree`], collecting the
/// candidates and building the [`Walker`] take over `ir`'s `N` nodes:
/// [`tree_bound`], `N` for [`collect`]'s pass and [`walker_bound`],
/// `13 N + L`.
spec fn prep_bound(ir: &Ir) -> int {
    tree_bound(ir) + ir.nodes@.len() as int + walker_bound(ir)
}

/// PW5: the most rounds the walks over `m` candidate repeats of `ir` take
/// in all: `CALL_LIMIT (C b + 1) + m`, for `C` the sum of the nodes'
/// [`cross`] and `b` the weight base.
spec fn possess_bound(ir: &Ir, m: int) -> int {
    CALL_LIMIT * kp(ir) + m
}

// ---- PW5's auto-possessification in the arena's length (#1168) ----
//
// In an arena where no node has two parents (`tree`, which lowering
// ensures), the walk's lists ([`kids`], the arena's own or none) are a
// forest too, so a node's [`cross`] is at most three per node up to it,
// [`csum`] at most `3 N N`, the widest list and the members the lists
// name ([`isum`]) fewer than the nodes.

/// The walk's child lists, node by node.
spec fn pks(ir: &Ir) -> spec_fn(int) -> Seq<NodeId> {
    |k: int| kids(&ir.nodes@[k].kind)
}

/// [`cross`] as a size over the walk's lists.
spec fn cross_f(ir: &Ir) -> spec_fn(int) -> int {
    |k: int| cross(ir, k) as int
}

/// PW5's auto-possessification in the arena's length (#1168): the bound
/// `prep_bound + sort_bound(m) + possess_bound` for an arena in which no
/// node has two parents, `14 N + 2 m (lg m + 2) + 1000 (3 N N (N + 1) +
/// 1) + m`.
spec fn possess_len_bound(ir: &Ir, m: int) -> int {
    let n = ir.nodes@.len() as int;
    14 * n + cg_pcre2_syntax::sort::sort_bound(m) + CALL_LIMIT * (3 * n * n * (n + 1) + 1) + m
}

/// [`rest`] over children below `k` is what `ksum` adds after `s[..i]`.
proof fn lemma_rest_ksum(ir: &Ir, s: Seq<NodeId>, i: int, k: int)
    requires
        0 <= i <= s.len(),
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).spec_index() < k,
    ensures
        rest(ir, s, i, k) + ksum(cross_f(ir), s, i) == ksum(cross_f(ir), s, s.len() as int),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_rest_ksum(ir, s, i + 1, k);
    }
}

/// Two per node, each plus one.
proof fn lemma_wsum_three(m: int)
    requires
        m >= 0,
    ensures
        wsum(|k: int| 2int, m) == 3 * m,
    decreases m,
{
    if m > 0 {
        lemma_wsum_three(m - 1);
    }
}

/// The first `m` [`cross`]es, each below `3 N`.
proof fn lemma_csum_le(ir: &Ir, m: int)
    requires
        0 <= m <= ir.nodes@.len(),
        forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cross(ir, k) < 3 * ir.nodes@.len(),
    ensures
        csum(ir, m) <= 3 * m * ir.nodes@.len(),
    decreases m,
{
    if m > 0 {
        lemma_csum_le(ir, m - 1);
        let n = ir.nodes@.len() as int;
        assert(cross(ir, m - 1) < 3 * n);
        assert(3 * (m - 1) * n + 3 * n == 3 * m * n) by (nonlinear_arith);
    }
}

/// The widest of the first `j` lists is within a bound on each.
proof fn lemma_fan_le(nodes: Seq<Node>, j: int, b: nat)
    requires
        j <= nodes.len(),
        forall|k: int| 0 <= k < j ==> items_of(&(#[trigger] nodes[k]).kind) <= b,
    ensures
        fan(nodes, j) <= b,
    decreases j,
{
    if j > 0 {
        lemma_fan_le(nodes, j - 1, b);
        assert(items_of(&nodes[j - 1].kind) <= b);
    }
}

/// The members the first `m` lists name are among their links.
proof fn lemma_isum_links(ir: &Ir, m: int)
    requires
        0 <= m <= ir.nodes@.len(),
    ensures
        isum(ir, m) <= links(ir.nodes@, m),
    decreases m,
{
    if m > 0 {
        lemma_isum_links(ir, m - 1);
    }
}

/// PW5's auto-possessification in the arena's length (#1168): for an
/// arena in which no node has two parents, its bound is within
/// [`possess_len_bound`].
proof fn lemma_possess_len(ir: &Ir, m: int)
    requires
        ir.wf(),
        cg_pcre2_syntax::ir::tree(ir.nodes@),
        m >= 0,
    ensures
        prep_bound(ir) + cg_pcre2_syntax::sort::sort_bound(m) + possess_bound(ir, m) <= possess_len_bound(ir, m),
{
    let nodes = ir.nodes@;
    let n = nodes.len() as int;
    let ks = pks(ir);
    let f = cross_f(ir);
    let w = |k: int| 2int;
    assert(cg_pcre2_syntax::ir::below_all(nodes));
    assert forall|k: int| 0 <= k < n implies #[trigger] ks(k) == cg_pcre2_syntax::ir::kids(&nodes[k].kind) || ks(k).len()
        == 0 by {}
    lemma_sub_tree(nodes, ks);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == w(k) + ksum(f, ks(k), ks(k).len() as int) by {
        assert forall|j: int| 0 <= j < ks(k).len() implies (#[trigger] ks(k)[j]).spec_index() < k by {}
        lemma_rest_ksum(ir, ks(k), 0, k);
    }
    assert(ks_sized(ks, n, f, w));
    assert(sizes_ge_n(n, f));
    lemma_wsum_three(n);
    assert forall|k: int| 0 <= k < n implies #[trigger] cross(ir, k) < 3 * n by {
        lemma_ks_size(ks, n, f, w, k);
        lemma_wsum_three(k + 1);
    }
    lemma_csum_le(ir, n);
    // The lists, their widest and their members, within the links.
    lemma_forest_links(nodes);
    assert forall|k: int| 0 <= k < n implies items_of(&(#[trigger] nodes[k]).kind) <= (n - 1) as nat by {
        lemma_links_ge(nodes, n, k);
    }
    lemma_fan_le(nodes, n, (n - 1) as nat);
    lemma_isum_links(ir, n);
    let c = csum(ir, n) as int;
    let b = base(ir) as int;
    assert(b <= n + 1);
    assert(c * b <= 3 * n * n * (n + 1)) by (nonlinear_arith)
        requires
            0 <= c <= 3 * n * n,
            0 <= b <= n + 1,
            n >= 0,
    ;
}

/// [`place`] puts each of a sequence's distinct members at its place and
/// leaves every other node where it was.
proof fn lemma_place(items: Seq<NodeId>, pos: Seq<int>)
    requires
        forall|j: int| 0 <= j < items.len() ==> (#[trigger] items[j]).spec_index() < pos.len(),
        forall|j1: int, j2: int|
            0 <= j1 < j2 < items.len() ==> (#[trigger] items[j1]).spec_index() != (#[trigger] items[
                j2
            ]).spec_index(),
    ensures
        place(items, pos).len() == pos.len(),
        forall|j: int|
            0 <= j < items.len() ==> place(items, pos)[(#[trigger] items[j]).spec_index() as int] == j,
        forall|x: int|
            0 <= x < pos.len() && (forall|j: int| 0 <= j < items.len() ==> (#[trigger] items[j]).spec_index() != x)
                ==> #[trigger] place(items, pos)[x] == pos[x],
{
    assert forall|j: int| 0 <= j < items.len() implies place(items, pos)[(
    #[trigger] items[j]).spec_index() as int] == j by {
        let x = items[j].spec_index() as int;
        assert(exists|k: int| 0 <= k < items.len() && items[k].spec_index() == x);
        let k = choose|k: int| 0 <= k < items.len() && items[k].spec_index() == x;
        if k < j {
            assert(items[k].spec_index() != items[j].spec_index());
        } else if j < k {
            assert(items[j].spec_index() != items[k].spec_index());
        }
    }
}

/// What [`lemma_link_step`] requires: the links were right from `i + 1`
/// on (`p0`, `n0`, `r0`, `pos0`), and linking node `i`'s children changed
/// only what that names (`p1`, `n1`, `r1`, `pos1`). Each of the lemma's
/// three parts is proved from this in a prover of its own: in one query
/// the three need some eighty times the rlimit they need apart
/// (verus/README.md, "Headroom").
spec fn link_step_pre(
    ir: &Ir,
    i: int,
    p0: Seq<usize>,
    n0: Seq<Option<NodeId>>,
    r0: Seq<bool>,
    pos0: Seq<int>,
    p1: Seq<usize>,
    n1: Seq<Option<NodeId>>,
    r1: Seq<bool>,
    pos1: Seq<int>,
) -> bool {
    &&& ir.wf()
    &&& 0 <= i < ir.nodes@.len()
    &&& i < usize::MAX
    &&& r0[i]
    &&& ir.nodes@.len() <= usize::MAX
    &&& links_ok(p0, n0, r0, pos0, ir, i + 1)
    &&& grown(p0, r0, p1, r1, i)
    &&& n1.len() == n0.len()
    &&& pos1.len() == pos0.len()
    &&& forall|j: int|
        #![trigger kids(&ir.nodes@[i].kind)[j]]
        0 <= j < kids(&ir.nodes@[i].kind).len() ==> p1[kids(&ir.nodes@[i].kind)[j].spec_index() as int] == i
            && r1[kids(&ir.nodes@[i].kind)[j].spec_index() as int]
    &&& ir.nodes@[i].kind matches NodeKind::Concat(items) ==> {
        &&& forall|j1: int, j2: int|
            0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (
            #[trigger] items@[j2]).spec_index()
        &&& forall|x: int|
            #![trigger p1[x]]
            0 <= x < p0.len() && p1[x] != p0[x] ==> exists|j: int|
                0 <= j < items@.len() && items@[j].spec_index() == x
        &&& pos1 == place(items@, pos0)
        &&& forall|j: int|
            0 <= j < items@.len() - 1 ==> n1[(#[trigger] items@[j]).spec_index() as int] == Some(
                items@[j + 1],
            )
        &&& forall|x: int|
            #![trigger n1[x]]
            0 <= x < n0.len() && (forall|j: int|
                0 <= j < items@.len() - 1 ==> (#[trigger] items@[j]).spec_index() != x) ==> n1[x]
                == n0[x]
    }
    &&& !(ir.nodes@[i].kind is Concat) ==> pos1 == pos0 && n1 == n0
}

/// The first part of [`lemma_link_step`]: each node with a parent keeps
/// one above it and from `i` on, its place and its next link.
#[verifier::spinoff_prover]
proof fn lemma_link_parents(
    ir: &Ir,
    i: int,
    p0: Seq<usize>,
    n0: Seq<Option<NodeId>>,
    r0: Seq<bool>,
    pos0: Seq<int>,
    p1: Seq<usize>,
    n1: Seq<Option<NodeId>>,
    r1: Seq<bool>,
    pos1: Seq<int>,
)
    requires
        link_step_pre(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1),
    ensures
        forall|x: int|
            #![trigger p1[x]]
            0 <= x < ir.nodes@.len() && p1[x] != usize::MAX ==> {
                let p = p1[x] as int;
                &&& x < p < ir.nodes@.len()
                &&& i <= p
                &&& r1[p]
                &&& r1[x]
                &&& (ir.nodes@[p].kind matches NodeKind::Concat(items) ==> linked(pos1, n1, items@, x))
            },
{
    let n = ir.nodes@.len() as int;
    assert(children_below(&ir.nodes@[i].kind, i));
    if let NodeKind::Concat(items) = &ir.nodes@[i].kind {
        lemma_place(items@, pos0);
    }
    // Nodes linked before keep their parent, place and next link.
    assert forall|x: int|
        #![trigger p1[x]]
        0 <= x < n && p1[x] != usize::MAX implies {
            let p = p1[x] as int;
            &&& x < p < n
            &&& i <= p
            &&& r1[p]
            &&& r1[x]
            &&& (ir.nodes@[p].kind matches NodeKind::Concat(items) ==> linked(pos1, n1, items@, x))
        } by {
        assert(p0[x] == p0[x]);
        if p1[x] == p0[x] && r1[x] == r0[x] {
            let p = p0[x] as int;
            assert(r1[p] == r0[p] || r1[p]) by {
                assert(0 <= p < p0.len());
                assert((p1[p] == p0[p] && r1[p] == r0[p]) || (p0[p] == usize::MAX && p1[p] == i && r1[p] && p < i));
            }
            if let NodeKind::Concat(its) = &ir.nodes@[i].kind {
                assert forall|j: int| 0 <= j < its@.len() implies (#[trigger] its@[j]).spec_index() != x by {
                    assert(its@[j].spec_index() < i);
                    assert(kids(&ir.nodes@[i].kind)[j] == its@[j]);
                    assert(p1[its@[j].spec_index() as int] == i);
                }
                assert(pos1[x] == pos0[x]);
                assert(n1[x] == n0[x]);
            }
        } else {
            assert(r1[i] == r0[i]) by {
                assert(0 <= i < p0.len());
                assert((p1[i] == p0[i] && r1[i] == r0[i]) || (p0[i] == usize::MAX && p1[i] == i && r1[i] && i < i));
            }
            if let NodeKind::Concat(its) = &ir.nodes@[i].kind {
                let j = choose|j: int| 0 <= j < its@.len() && its@[j].spec_index() == x;
                assert(pos1[x] == j);
                if j + 1 >= its@.len() {
                    assert forall|k: int| 0 <= k < its@.len() - 1 implies (#[trigger] its@[k]).spec_index() != x by {
                        assert(its@[k].spec_index() != its@[j].spec_index());
                    }
                    assert(n1[x] == n0[x]);
                    assert(n0[x] == n0[x]);
                }
            }
        }
    }
}

/// The second part of [`lemma_link_step`]: a node without a parent has
/// no next link.
#[verifier::spinoff_prover]
proof fn lemma_link_nexts(
    ir: &Ir,
    i: int,
    p0: Seq<usize>,
    n0: Seq<Option<NodeId>>,
    r0: Seq<bool>,
    pos0: Seq<int>,
    p1: Seq<usize>,
    n1: Seq<Option<NodeId>>,
    r1: Seq<bool>,
    pos1: Seq<int>,
)
    requires
        link_step_pre(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1),
    ensures
        forall|x: int| #![trigger n1[x]] 0 <= x < ir.nodes@.len() && p1[x] == usize::MAX ==> n1[x] is None,
{
    let n = ir.nodes@.len() as int;
    assert(children_below(&ir.nodes@[i].kind, i));
    if let NodeKind::Concat(items) = &ir.nodes@[i].kind {
        lemma_place(items@, pos0);
    }
    assert forall|x: int|
        #![trigger n1[x]]
        0 <= x < n && p1[x] == usize::MAX implies n1[x] is None by {
        assert(p1[x] == p1[x]);
        assert(n0[x] == n0[x]);
        if let NodeKind::Concat(its) = &ir.nodes@[i].kind {
            assert forall|j: int| 0 <= j < its@.len() - 1 implies (#[trigger] its@[j]).spec_index() != x by {
                assert(kids(&ir.nodes@[i].kind)[j] == its@[j]);
                assert(p1[its@[j].spec_index() as int] == i);
            }
        }
    }
}

/// The third part of [`lemma_link_step`]: every child of a reachable
/// node from `i` on is linked to it.
#[verifier::spinoff_prover]
proof fn lemma_link_kids(
    ir: &Ir,
    i: int,
    p0: Seq<usize>,
    n0: Seq<Option<NodeId>>,
    r0: Seq<bool>,
    pos0: Seq<int>,
    p1: Seq<usize>,
    n1: Seq<Option<NodeId>>,
    r1: Seq<bool>,
    pos1: Seq<int>,
)
    requires
        link_step_pre(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1),
    ensures
        forall|k: int|
            #![trigger r1[k]]
            i <= k < ir.nodes@.len() && r1[k] ==> kids_linked(p1, r1, pos1, ir, k),
{
    let n = ir.nodes@.len() as int;
    assert(children_below(&ir.nodes@[i].kind, i));
    if let NodeKind::Concat(items) = &ir.nodes@[i].kind {
        lemma_place(items@, pos0);
    }
    assert forall|k: int|
        #![trigger r1[k]]
        i <= k < n && r1[k] implies kids_linked(p1, r1, pos1, ir, k) by {
        if k > i {
            assert(r1[k] == r0[k]) by {
                assert(p1[k] == p1[k]);
            }
            assert(kids_linked(p0, r0, pos0, ir, k));
            let ks = kids(&ir.nodes@[k].kind);
            assert forall|j: int| #![trigger ks[j]] 0 <= j < ks.len() implies {
                &&& p1[ks[j].spec_index() as int] == k
                &&& r1[ks[j].spec_index() as int]
            } by {
                assert(children_below(&ir.nodes@[k].kind, k));
                let c = ks[j].spec_index() as int;
                assert(p0[c] == k);
                assert(0 <= c < k) by {
                    match &ir.nodes@[k].kind {
                        NodeKind::Concat(items) => assert(items@[j].spec_index() < k),
                        NodeKind::Alternation(items) => assert(items@[j].spec_index() < k),
                        _ => {},
                    }
                }
                assert(p1[c] == p1[c]);
            }
            if let NodeKind::Concat(items) = &ir.nodes@[k].kind {
                assert forall|j: int| #![trigger items@[j]] 0 <= j < items@.len() implies pos1[items@[j].spec_index() as int] == j by {
                    assert(ks[j] == items@[j]);
                    let c = items@[j].spec_index() as int;
                    assert(p0[c] == k);
                    if let NodeKind::Concat(its) = &ir.nodes@[i].kind {
                        assert forall|m: int| 0 <= m < its@.len() implies (#[trigger] its@[m]).spec_index() != c by {
                            assert(kids(&ir.nodes@[i].kind)[m] == its@[m]);
                            assert(p1[its@[m].spec_index() as int] == i);
                            assert(p1[c] == p1[c]);
                        }
                    }
                }
            }
        } else {
            let ks = kids(&ir.nodes@[i].kind);
            if let NodeKind::Concat(items) = &ir.nodes@[i].kind {
                assert forall|j: int| #![trigger items@[j]] 0 <= j < items@.len() implies pos1[items@[j].spec_index() as int] == j by {
                    assert(ks[j] == items@[j]);
                }
            }
        }
    }
}

/// Linking node `i`'s children keeps the links right, now from `i` on.
proof fn lemma_link_step(
    ir: &Ir,
    i: int,
    p0: Seq<usize>,
    n0: Seq<Option<NodeId>>,
    r0: Seq<bool>,
    pos0: Seq<int>,
    p1: Seq<usize>,
    n1: Seq<Option<NodeId>>,
    r1: Seq<bool>,
    pos1: Seq<int>,
)
    requires
        ir.wf(),
        0 <= i < ir.nodes@.len(),
        i < usize::MAX,
        r0[i],
        ir.nodes@.len() <= usize::MAX,
        links_ok(p0, n0, r0, pos0, ir, i + 1),
        grown(p0, r0, p1, r1, i),
        n1.len() == n0.len(),
        pos1.len() == pos0.len(),
        forall|j: int|
            #![trigger kids(&ir.nodes@[i].kind)[j]]
            0 <= j < kids(&ir.nodes@[i].kind).len() ==> p1[kids(&ir.nodes@[i].kind)[j].spec_index() as int] == i
                && r1[kids(&ir.nodes@[i].kind)[j].spec_index() as int],
        ir.nodes@[i].kind matches NodeKind::Concat(items) ==> {
            &&& forall|j1: int, j2: int|
                0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (
                #[trigger] items@[j2]).spec_index()
            &&& forall|x: int|
                #![trigger p1[x]]
                0 <= x < p0.len() && p1[x] != p0[x] ==> exists|j: int|
                    0 <= j < items@.len() && items@[j].spec_index() == x
            &&& pos1 == place(items@, pos0)
            &&& forall|j: int|
                0 <= j < items@.len() - 1 ==> n1[(#[trigger] items@[j]).spec_index() as int] == Some(
                    items@[j + 1],
                )
            &&& forall|x: int|
                #![trigger n1[x]]
                0 <= x < n0.len() && (forall|j: int|
                    0 <= j < items@.len() - 1 ==> (#[trigger] items@[j]).spec_index() != x) ==> n1[x]
                    == n0[x]
        },
        !(ir.nodes@[i].kind is Concat) ==> pos1 == pos0 && n1 == n0,
    ensures
        links_ok(p1, n1, r1, pos1, ir, i),
{
    lemma_link_parents(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1);
    lemma_link_nexts(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1);
    lemma_link_kids(ir, i, p0, n0, r0, pos0, p1, n1, r1, pos1);
}

/// Node `x` is a member of a sequence's root `Concat`.
spec fn in_items(ir: &Ir, x: int) -> bool {
    ir.nodes@[ir.root.spec_index() as int].kind matches NodeKind::Concat(items) && exists|j: int|
        0 <= j < items@.len() && #[trigger] items@[j].spec_index() == x
}

/// The tree of a sequence ([`ir_is_rseq`]), with the nodes from `i` on
/// linked: the root reachable, the root's members its children once it is
/// linked, a repeat's item the repeat's child once the repeat is, and
/// nothing else reachable.
#[verifier::opaque]
spec fn flat_links(ir: &Ir, parent: Seq<usize>, reachable: Seq<bool>, i: int) -> bool {
    let r = ir.root.spec_index() as int;
    &&& reachable[r]
    &&& forall|x: int|
        #![trigger parent[x]]
        0 <= x < parent.len() && parent[x] != usize::MAX ==> (in_items(ir, x) && parent[x] == r && r >= i) || (ir_rep_at(
            ir,
            x + 1,
        ) && (in_items(ir, x + 1) || x + 1 == r) && parent[x] == x + 1 && x + 1 >= i)
    &&& forall|x: int| #![trigger reachable[x]] 0 <= x < reachable.len() && reachable[x] ==> x == r || parent[x] != usize::MAX
}

/// The IR is a pattern of alternatives and groups
/// ([`cg_pcre2_syntax::subset::ir_is_cgseq`]), opaque where only that fact is
/// passed on, as [`Tree::new`] does.
#[verifier::opaque]
spec fn gseq_o(ir: &Ir) -> bool {
    cg_pcre2_syntax::subset::ir_is_cgseq(ir)
}

/// The IR is a sequence ([`ir_is_rseq`]), opaque where only that fact is
/// passed on, as [`Tree::new`] does.
#[verifier::opaque]
spec fn rseq_ir(ir: &Ir) -> bool {
    ir_is_rseq(ir)
}

/// A sequence is one by [`rseq_ir`].
proof fn lemma_rseq_ir(ir: &Ir)
    ensures
        rseq_ir(ir) == ir_is_rseq(ir),
{
    reveal(rseq_ir);
}

/// Before any node is linked, the root alone is reachable.
proof fn lemma_flat_init(ir: &Ir, parent: Seq<usize>, reachable: Seq<bool>)
    requires
        ir.wf(),
        parent.len() == ir.nodes@.len(),
        reachable.len() == ir.nodes@.len(),
        forall|x: int| 0 <= x < parent.len() ==> #[trigger] parent[x] == usize::MAX,
        forall|x: int| 0 <= x < reachable.len() ==> #[trigger] reachable[x] == (x == ir.root.spec_index()),
    ensures
        flat_links(ir, parent, reachable, ir.nodes@.len() as int),
{
    reveal(flat_links);
}

/// [`flat_links`] from `i + 1` on holds from `i` on.
proof fn lemma_flat_mono(ir: &Ir, parent: Seq<usize>, reachable: Seq<bool>, i: int)
    requires
        flat_links(ir, parent, reachable, i + 1),
    ensures
        flat_links(ir, parent, reachable, i),
{
    reveal(flat_links);
}

/// The pieces of a sequence's `Concat` are in index order.
proof fn lemma_items_mono(ir: &Ir, items: Seq<NodeId>, r: int, a: int, b: int)
    requires
        ir_pieces(ir, items, r),
        0 <= a < b < items.len(),
    ensures
        items[a].spec_index() < items[b].spec_index(),
    decreases b - a,
{
    assert(items[b - 1].spec_index() < items[b].spec_index());
    if a < b - 1 {
        lemma_items_mono(ir, items, r, a, b - 1);
    }
}

/// A repeat member's item is no member of the `Concat`.
proof fn lemma_not_item(ir: &Ir, j: int)
    requires
        ir_is_rseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        0 <= j < ir.nodes@[ir.root.spec_index() as int].kind->Concat_0@.len(),
        ir_rep_at(ir, ir.nodes@[ir.root.spec_index() as int].kind->Concat_0@[j].spec_index() as int),
    ensures
        !in_items(ir, ir.nodes@[ir.root.spec_index() as int].kind->Concat_0@[j].spec_index() - 1),
{
    let r = ir.root.spec_index() as int;
    let items = ir.nodes@[r].kind->Concat_0@;
    let x = items[j].spec_index() as int;
    if in_items(ir, x - 1) {
        let k = choose|k: int| 0 <= k < items.len() && #[trigger] items[k].spec_index() == x - 1;
        if k < j {
            if k < j - 1 {
                lemma_items_mono(ir, items, r, k, j - 1);
            }
            assert(items[j - 1].spec_index() + 1 < items[j].spec_index());
        } else if k > j {
            lemma_items_mono(ir, items, r, j, k);
        }
    }
}

/// At node `i` of a sequence, with the nodes after it linked: what it
/// links is unlinked yet, below it, and in order.
proof fn lemma_flat_pre(ir: &Ir, parent: Seq<usize>, reachable: Seq<bool>, i: int)
    requires
        ir.wf(),
        rseq_ir(ir),
        flat_links(ir, parent, reachable, i + 1),
        0 <= i < ir.nodes@.len(),
        parent.len() == ir.nodes@.len(),
        reachable.len() == ir.nodes@.len(),
        reachable[i],
    ensures
        ({
            let kind = ir.nodes@[i].kind;
            &&& !(kind is Alternation || kind is Group || kind is Atomic || kind is Capture || kind is ScanSubstring
                || kind is ScriptRun || kind is Lookaround || kind is Conditional)
            &&& kind matches NodeKind::Concat(items) ==> i == ir.root.spec_index() && (forall|j: int|
                0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < i && parent[items@[j].spec_index() as int]
                    == usize::MAX) && (forall|j1: int, j2: int|
                0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() < (#[trigger] items@[j2]).spec_index())
            &&& kind matches NodeKind::Repeat(q) ==> q.child.spec_index() < i && parent[q.child.spec_index() as int]
                == usize::MAX && ir_rep_at(ir, i) && (in_items(ir, i) || i == ir.root.spec_index())
        }),
{
    reveal(rseq_ir);
    reveal(flat_links);
    let r = ir.root.spec_index() as int;
    let kind = ir.nodes@[i].kind;
    // Every node linked is linked below the root or a repeat after `i`.
    assert(i == r || parent[i] != usize::MAX);
    if i == r {
        if let NodeKind::Concat(items) = kind {
            assert forall|j: int| 0 <= j < items@.len() implies (#[trigger] items@[j]).spec_index() < i && parent[items@[j].spec_index() as int]
                == usize::MAX by {
                let y = items@[j].spec_index() as int;
                if parent[y] != usize::MAX {
                    if ir_rep_at(ir, y + 1) && (in_items(ir, y + 1) || y + 1 == r) && y + 1 >= i + 1 {
                        if in_items(ir, y + 1) {
                            let k = choose|k: int| 0 <= k < items@.len() && #[trigger] items@[k].spec_index() == y + 1;
                            assert(items@[k].spec_index() < r);
                        }
                    }
                }
            }
            assert forall|j1: int, j2: int| 0 <= j1 < j2 < items@.len() implies (#[trigger] items@[j1]).spec_index() < (#[trigger] items@[
                j2
            ]).spec_index() by {
                lemma_items_mono(ir, items@, r, j1, j2);
            }
        }
        if kind is Repeat {
            assert(ir_rep_at(ir, r));
            let y = r - 1;
            if parent[y] != usize::MAX {
                assert(!in_items(ir, y));
            }
        }
    } else {
        if in_items(ir, i) && parent[i] == r && r >= i + 1 {
            let items = ir.nodes@[r].kind->Concat_0@;
            let j = choose|j: int| 0 <= j < items.len() && #[trigger] items[j].spec_index() == i;
            assert(ir_piece_at(ir, items[j].spec_index() as int));
            if kind is Repeat {
                assert(ir_rep_at(ir, i));
                lemma_not_item(ir, j);
            }
        } else {
            assert(ir_rep_at(ir, i + 1));
            assert(ir_sitem(&ir.nodes@[i]));
        }
    }
}

/// Linking node `i` of a sequence keeps [`flat_links`].
proof fn lemma_flat_post(ir: &Ir, p0: Seq<usize>, r0: Seq<bool>, p1: Seq<usize>, r1: Seq<bool>, i: int)
    requires
        i < usize::MAX,
        ir.wf(),
        rseq_ir(ir),
        flat_links(ir, p0, r0, i + 1),
        0 <= i < ir.nodes@.len(),
        p0.len() == ir.nodes@.len(),
        r0.len() == ir.nodes@.len(),
        grown(p0, r0, p1, r1, i),
        forall|x: int|
            #![trigger p1[x]]
            0 <= x < p0.len() && p1[x] != p0[x] ==> (i == ir.root.spec_index() && in_items(ir, x)) || (x == i - 1
                && ir_rep_at(ir, i) && (in_items(ir, i) || i == ir.root.spec_index())),
    ensures
        flat_links(ir, p1, r1, i),
{
    reveal(rseq_ir);
    reveal(flat_links);
    assert forall|x: int| #![trigger p1[x]] 0 <= x < p1.len() && p1[x] != usize::MAX implies (in_items(ir, x) && p1[x]
        == ir.root.spec_index() && ir.root.spec_index() >= i) || (ir_rep_at(ir, x + 1) && (in_items(ir, x + 1) || x + 1
        == ir.root.spec_index()) && p1[x] == x + 1 && x + 1 >= i) by {
        assert(x < p0.len());
        assert(p1[x] == p0[x] || p1[x] == i);
    }
    assert forall|x: int| #![trigger r1[x]] 0 <= x < r1.len() && r1[x] implies x == ir.root.spec_index() || p1[x] != usize::MAX by {
        assert(x < p0.len());
        assert((p1[x] == p0[x] && r1[x] == r0[x]) || (p0[x] == usize::MAX && p1[x] == i && r1[x] && x < i));
        assert(r0[x] ==> x == ir.root.spec_index() || p0[x] != usize::MAX);
    }
    assert(r1[ir.root.spec_index() as int]) by {
        let r = ir.root.spec_index() as int;
        assert((p1[r] == p0[r] && r1[r] == r0[r]) || (p0[r] == usize::MAX && p1[r] == i && r1[r] && r < i));
    }
}

impl Tree {
    spec fn inv(&self, ir: &Ir) -> bool {
        links_ok(self.parent@, self.next@, self.reachable@, self.pos@, ir, 0)
    }

    /// PW5: its rounds, at most [`tree_bound`]: one per entry of its
    /// three tables, one per node of its pass, and its links' (each
    /// member [`link_items`] tries and each [`link_next`] sets, two per
    /// node given a parent, [`nfree`]; a failed link's one more is paid
    /// by the root, which never gets one).
    #[verifier::spinoff_prover]
    fn new(ir: &Ir, Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>) -> (r: Result<Tree, CompileError>)
        requires
            ir.wf(),
        ensures
            final(s).n <= old(s).n + tree_bound(ir),
            r is Ok ==> final(s).n >= old(s).n + 4 * ir.nodes@.len(),
            r matches Ok(t) ==> t.inv(ir),
            rseq_ir(ir) ==> crate::compile::subset::heap_err(r),
            r matches Ok(t) ==> (rseq_ir(ir) ==> flat_links(ir, t.parent@, t.reachable@, 0)),
            gseq_o(ir) ==> crate::compile::subset::heap_err(r),
            r matches Ok(t) ==> t.reachable@[ir.nodes@.len() - 1],
    {
        let ghost fl = rseq_ir(ir);
        let ghost gl = gseq_o(ir);
        let n = ir.nodes.len();
        // PW5: the three tables, charged before the first is reserved.
        proof {
            s.n = s.n + 3 * (n as nat);
        }
        let mut parent = filled(n, usize::MAX)?;
        let mut next = filled(n, None)?;
        let mut reachable = filled(n, false)?;
        let ghost mut pos: Seq<int> = Seq::new(n as nat, |x: int| 0int);
        if let Some(r) = reachable.get_mut(ir.root.index()) {
            *r = true;
        } else {
            return Err(internal());
        }
        proof {
            lemma_nfree_all(parent@);
            if fl {
                lemma_flat_init(ir, parent@, reachable@);
            }
            if gl {
                reveal(gseq_o);
                gwalk::lemma_gtree(ir.nodes@);
                gwalk::lemma_glink_init(ir.nodes@, parent@);
            }
        }
        // Children have smaller indices than their parent, so one pass
        // from the root down reaches every reachable node.
        let mut i = n;
        // PW5: the links' rounds so far.
        let ghost mut lk: int = 0;
        while i > 0
            invariant
                i <= n,
                links_ok(parent@, next@, reachable@, pos, ir, i as int),
                n == ir.nodes@.len(),
                fl == rseq_ir(ir),
                fl ==> flat_links(ir, parent@, reachable@, i as int),
                gl == gseq_o(ir),
                gl ==> gwalk::gtree(ir.nodes@),
                gl ==> gwalk::links_kids(ir.nodes@, parent@),
                reachable@[n - 1],
                s.n == old(s).n + 3 * n + (n - i) + lk,
                0 <= lk,
                lk + 2 * nfree(parent@) <= 2 * n,
            decreases i,
        {
            i -= 1;
            // PW5: one round per node.
            proof {
                s.n = s.n + 1;
            }
            if !reachable.get(i).copied().unwrap_or(false) {
                proof {
                    if fl {
                        lemma_flat_mono(ir, parent@, reachable@, i as int);
                    }
                }
                continue;
            }
            let node = ir.nodes.get(i).ok_or_else(internal)?;
            let ghost p0 = parent@;
            let ghost r0 = reachable@;
            let ghost n0 = next@;
            let ghost pos0 = pos;
            proof {
                // PW5: the root, last in the arena, has no parent, which
                // pays for a failed link.
                assert(p0[n - 1] == usize::MAX);
                assert(nfree(p0) >= 1);
                if fl {
                    lemma_flat_pre(ir, parent@, reachable@, i as int);
                }
                if gl {
                    gwalk::lemma_glink_pre(ir.nodes@, parent@, i as int);
                }
            }
            assert(children_below(&ir.nodes@[i as int].kind, i as int));
            let ghost s0 = s.n;
            let ok = link_node(&mut parent, &mut reachable, i, &node.kind, Tracked(s));
            proof {
                lk = lk + (s.n - s0);
            }
            if !ok {
                return Err(internal());
            }
            proof {
                if let NodeKind::Concat(items) = &node.kind {
                    pos = place(items@, pos);
                }
                if gl {
                    gwalk::lemma_glink_kids(ir.nodes@, p0, parent@, i as int);
                }
                if fl {
                    lemma_flat_changes(ir, i as int, p0, parent@);
                    lemma_flat_post(ir, p0, r0, parent@, reachable@, i as int);
                }
                assert(reachable@[n - 1]) by {
                    assert((parent@[n - 1] == p0[n - 1] && reachable@[n - 1] == r0[n - 1]) || (p0[n - 1] == usize::MAX
                        && parent@[n - 1] == i && reachable@[n - 1] && n - 1 < i));
                }
            }
            let ghost s1 = s.n;
            if let NodeKind::Concat(items) = &node.kind {
                link_next(&mut next, items, Tracked(s));
            }
            proof {
                lk = lk + (s.n - s1);
            }
            proof {
                lemma_link_step(ir, i as int, p0, n0, r0, pos0, parent@, next@, reachable@, pos);
            }
        }
        Ok(Tree { parent, next, reachable, pos: Ghost(pos) })
    }

    fn reachable(&self, i: usize) -> (r: bool)
        ensures
            r == (i < self.reachable@.len() && self.reachable@[i as int]),
    {
        self.reachable.get(i).copied().unwrap_or(false)
    }

    fn parent(&self, id: NodeId) -> (r: Option<NodeId>)
        ensures
            r matches Some(p) ==> {
                &&& id.spec_index() < self.parent@.len()
                &&& self.parent@[id.spec_index() as int] != usize::MAX
                &&& p.spec_index() == self.parent@[id.spec_index() as int]
            },
            r is None ==> id.spec_index() >= self.parent@.len() || self.parent@[id.spec_index() as int]
                == usize::MAX,
    {
        match self.parent.get(id.index()) {
            Some(&p) if p != usize::MAX => Some(NodeId::new(p)),
            _ => None,
        }
    }

    fn next(&self, id: NodeId) -> (r: Option<NodeId>)
        ensures
            r == if id.spec_index() < self.next@.len() {
                self.next@[id.spec_index() as int]
            } else {
                None
            },
    {
        self.next.get(id.index()).copied().flatten()
    }
}

/// What linking node `i` of a sequence changed ([`link_node`]): the
/// root's members, or a repeat's item, as [`lemma_flat_post`] asks.
proof fn lemma_flat_changes(ir: &Ir, i: int, p0: Seq<usize>, p1: Seq<usize>)
    requires
        rseq_ir(ir),
        0 <= i < ir.nodes@.len(),
        p1.len() == p0.len(),
        ({
            let kind = ir.nodes@[i].kind;
            &&& !(kind is Alternation || kind is Group || kind is Atomic || kind is Capture || kind is ScanSubstring
                || kind is ScriptRun || kind is Lookaround || kind is Conditional)
            &&& kind is Concat ==> i == ir.root.spec_index()
            &&& kind is Repeat ==> ir_rep_at(ir, i) && (in_items(ir, i) || i == ir.root.spec_index())
        }),
        kid_kind(&ir.nodes@[i].kind) ==> forall|x: int|
            #![trigger p1[x]]
            0 <= x < p0.len() && p1[x] != p0[x] ==> exists|j: int|
                0 <= j < kids(&ir.nodes@[i].kind).len() && kids(&ir.nodes@[i].kind)[j].spec_index() == x,
        leaf_kind(&ir.nodes@[i].kind) ==> p1 == p0,
    ensures
        forall|x: int|
            #![trigger p1[x]]
            0 <= x < p0.len() && p1[x] != p0[x] ==> (i == ir.root.spec_index() && in_items(ir, x)) || (x == i - 1
                && ir_rep_at(ir, i) && (in_items(ir, i) || i == ir.root.spec_index())),
{
    let node = ir.nodes@[i];
    assert forall|x: int|
        #![trigger p1[x]]
        0 <= x < p0.len() && p1[x] != p0[x] implies (i == ir.root.spec_index() && in_items(ir, x)) || (x == i - 1
            && ir_rep_at(ir, i) && (in_items(ir, i) || i == ir.root.spec_index())) by {
        let j = choose|j: int| 0 <= j < kids(&node.kind).len() && kids(&node.kind)[j].spec_index() == x;
        if let NodeKind::Concat(items) = &node.kind {
            assert(items@[j].spec_index() == x);
        }
    }
}

/// A node kind whose children the walk's tree links as [`kids`] lists
/// them.
spec fn kid_kind(kind: &NodeKind) -> bool {
    kind is Concat || kind is Alternation || kind is Group || kind is Atomic || kind is Capture || kind is Repeat
}

/// A node kind with no child to link.
spec fn leaf_kind(kind: &NodeKind) -> bool {
    !(kid_kind(kind) || kind is ScanSubstring || kind is ScriptRun || kind is Lookaround || kind is Conditional)
}

/// [`Tree::new`]'s `next` links of a sequence's `items`: each item but the
/// last to the one after it, every other entry as it was. A function of
/// its own so that its loop's proof runs apart from the pairwise facts
/// about `items` in `Tree::new`'s context.
#[verifier::spinoff_prover]
fn link_next(
    next: &mut Vec<Option<NodeId>>,
    items: &Vec<NodeId>,
    Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>,
)
    requires
        forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < old(next)@.len(),
        forall|j1: int, j2: int|
            0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (#[trigger] items@[j2]).spec_index(),
    ensures
        final(s).n <= old(s).n + items@.len(),
        final(s).n + 1 >= old(s).n + items@.len(),
        final(s).n >= old(s).n,
        final(next)@.len() == old(next)@.len(),
        forall|jj: int|
            0 <= jj < items@.len() - 1 ==> final(next)@[(#[trigger] items@[jj]).spec_index() as int] == Some(items@[jj + 1]),
        forall|x: int|
            #![trigger final(next)@[x]]
            0 <= x < old(next)@.len() && (forall|jj: int|
                0 <= jj < items@.len() - 1 ==> (#[trigger] items@[jj]).spec_index() != x) ==> final(next)@[x] == old(next)@[x],
{
    let ghost n0 = next@;
    let mut j: usize = 1;
    while j < items.len()
        invariant
            1 <= j,
            next@.len() == n0.len(),
            forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < n0.len(),
            forall|j1: int, j2: int|
                0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (#[trigger] items@[j2]).spec_index(),
            forall|jj: int|
                0 <= jj < j - 1 && jj < items@.len() - 1 ==> next@[(#[trigger] items@[jj]).spec_index() as int]
                    == Some(items@[jj + 1]),
            forall|x: int|
                #![trigger next@[x]]
                0 <= x < n0.len() && (forall|jj: int|
                    0 <= jj < j - 1 && jj < items@.len() - 1 ==> (#[trigger] items@[jj]).spec_index() != x)
                    ==> next@[x] == n0[x],
            j <= items@.len() || j == 1,
            s.n + 1 == old(s).n + j,
        decreases items.len() - j,
    {
        // PW5: one round per member after the first.
        proof {
            s.n = s.n + 1;
        }
        if let (Some(a), Some(b)) = (items.get(j - 1), items.get(j)) {
            if let Some(slot) = next.get_mut(a.index()) {
                *slot = Some(*b);
            }
        }
        j += 1;
    }
}

/// Links the children of node `i`, of kind `kind`, to it ([`link`],
/// [`link_items`], [`link_conditional`]): false if one is not below it or
/// already linked, or a sequence or alternation names one twice.
#[verifier::spinoff_prover]
fn link_node(
    parent: &mut Vec<usize>,
    reachable: &mut Vec<bool>,
    i: usize,
    kind: &NodeKind,
    Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>,
) -> (ok: bool)
    requires
        i < usize::MAX,
        i < old(parent)@.len(),
        old(parent)@.len() == old(reachable)@.len(),
    ensures
        final(s).n >= old(s).n,
        nfree(final(parent)@) + (final(s).n - old(s).n) <= nfree(old(parent)@) + if ok {
            0int
        } else {
            1int
        },
        ok ==> (kind matches NodeKind::Concat(items) ==> final(s).n == old(s).n + items@.len()),
        ok ==> grown(old(parent)@, old(reachable)@, final(parent)@, final(reachable)@, i as int),
        ok ==> forall|j: int|
            #![trigger kids(kind)[j]]
            0 <= j < kids(kind).len() ==> final(parent)@[kids(kind)[j].spec_index() as int] == i && final(reachable)@[kids(
                kind,
            )[j].spec_index() as int],
        ok && kid_kind(kind) ==> forall|x: int|
            #![trigger final(parent)@[x]]
            0 <= x < old(parent)@.len() && final(parent)@[x] != old(parent)@[x] ==> exists|j: int|
                0 <= j < kids(kind).len() && kids(kind)[j].spec_index() == x,
        ok && leaf_kind(kind) ==> final(parent)@ == old(parent)@ && final(reachable)@ == old(reachable)@,
        ok ==> (kind matches NodeKind::Concat(items) ==> forall|j1: int, j2: int|
            0 <= j1 < j2 < items@.len() ==> (#[trigger] items@[j1]).spec_index() != (#[trigger] items@[j2]).spec_index()),
        (kid_kind(kind) || leaf_kind(kind)) && (forall|j: int|
            0 <= j < kids(kind).len() ==> (#[trigger] kids(kind)[j]).spec_index() < i && old(parent)@[kids(kind)[j].spec_index() as int]
                == usize::MAX) && (forall|j1: int, j2: int|
            0 <= j1 < j2 < kids(kind).len() ==> (#[trigger] kids(kind)[j1]).spec_index() < (#[trigger] kids(kind)[j2]).spec_index())
            ==> ok,
{
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => link_items(
            parent,
            reachable,
            i,
            items.as_slice(),
            Tracked(s),
        ),
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => {
            let ok = link(parent, reachable, i, *child);
            proof {
                if kid_kind(kind) {
                    assert(kids(kind)[0] == *child);
                }
            }
            ok
        },
        NodeKind::Lookaround(l) => link(parent, reachable, i, l.child),
        NodeKind::Repeat(r) => {
            let ok = link(parent, reachable, i, r.child);
            proof {
                assert(kids(kind)[0] == r.child);
            }
            ok
        },
        NodeKind::Conditional(c) => link_conditional(parent, reachable, i, c),
        _ => true,
    }
}

/// Links a conditional's children to `i`: the callout and assertion of
/// an assertion condition, then the branches.
fn link_conditional(
    parent: &mut Vec<usize>,
    reachable: &mut Vec<bool>,
    i: usize,
    c: &cg_pcre2_syntax::ir::Conditional,
) -> (ok: bool)
    requires
        i < usize::MAX,
        i < old(parent)@.len(),
        old(parent)@.len() == old(reachable)@.len(),
    ensures
        nfree(final(parent)@) <= nfree(old(parent)@),
        ok ==> grown(old(parent)@, old(reachable)@, final(parent)@, final(reachable)@, i as int),
{
    let ghost p0 = parent@;
    let ghost r0 = reachable@;
    if let Condition::Assertion { callout, assertion } = &c.cond {
        if let Some(id) = callout {
            if !link(parent, reachable, i, *id) {
                return false;
            }
        }
        let ghost (p1, r1) = (parent@, reachable@);
        if !link(parent, reachable, i, *assertion) {
            return false;
        }
        proof {
            lemma_grown_trans(p0, r0, p1, r1, parent@, reachable@, i as int);
        }
    }
    let ghost (p1, r1) = (parent@, reachable@);
    if !link(parent, reachable, i, c.yes) {
        return false;
    }
    proof {
        lemma_grown_trans(p0, r0, p1, r1, parent@, reachable@, i as int);
    }
    if let Some(no) = c.no {
        let ghost (p1, r1) = (parent@, reachable@);
        if !link(parent, reachable, i, no) {
            return false;
        }
        proof {
            lemma_grown_trans(p0, r0, p1, r1, parent@, reachable@, i as int);
        }
    }
    true
}

fn heap() -> (r: CompileError)
    ensures
        r.code == crate::codes::ERROR_HEAP_FAILED,
{
    CompileError { code: crate::codes::ERROR_HEAP_FAILED, offset: 0 }
}

} // verus!

verus! {

/// Whether node `id` is `(*ACCEPT)`.
fn is_accept(ir: &Ir, id: NodeId) -> bool {
    matches!(
        ir.get(id).map(|n: &Node| &n.kind),
        Some(NodeKind::Verb(v)) if v.kind == cg_pcre2_syntax::ir::VerbKind::Accept
    )
}

/// The answer recorded for `id` so far, false for one not yet reached.
fn got(out: &Vec<bool>, id: NodeId) -> bool {
    out.get(id.index()).copied().unwrap_or(false)
}

/// For each node, whether upstream's compiler counts it as matching at
/// least one character (`matched_char` and the group return value of
/// `compile_branch()`): a character item, a group or two-branch
/// conditional each of whose branches has such an item before any
/// `(*ACCEPT)`, or such an item repeated at least once. Upstream marks an
/// unlimited repeat of a group that fails this test (`OP_SBRA`).
///
/// PW5: its rounds, at most [`consumes_bound`]: one per entry of its
/// table, one per node of its pass and one per member a sequence's or an
/// alternation's loop looks at, at most [`isum`] in all.
#[verifier::spinoff_prover]
fn consumes(ir: &Ir, Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>) -> (r: Result<Vec<bool>, CompileError>)
    ensures
        final(s).n <= old(s).n + consumes_bound(ir),
        r is Ok ==> final(s).n >= old(s).n + 2 * ir.nodes@.len(),
        crate::compile::subset::heap_err(r),
{
    // PW5: the table, charged before it is reserved.
    proof {
        s.n = s.n + ir.nodes@.len();
    }
    let mut out: Vec<bool> = Vec::new();
    if crate::vm::verify::vec_try_reserve_exact(&mut out, ir.nodes.len()).is_err() {
        return Err(heap());
    }
    let mut k: usize = 0;
    // PW5: the members' rounds so far.
    let ghost mut mk: int = 0;
    while k < ir.nodes.len()
        invariant
            k <= ir.nodes@.len(),
            out@.len() == k,
            crate::budget::spec_capacity(&out) >= ir.nodes@.len(),
            s.n == old(s).n + ir.nodes@.len() + k + mk,
            0 <= mk <= isum(ir, k as int),
        decreases ir.nodes.len() - k,
    {
        // PW5: one round per node.
        proof {
            s.n = s.n + 1;
        }
        let ghost s0: int = s.n as int;
        let node = &ir.nodes[k];
        let value = if is_char_item(&node.kind) {
            true
        } else {
            match &node.kind {
                NodeKind::Concat(items) => {
                    let mut found = false;
                    let mut j: usize = 0;
                    while j < items.len()
                        invariant
                            j <= items@.len(),
                            s.n == s0 + j,
                        decreases items.len() - j,
                    {
                        // PW5: one round per member.
                        proof {
                            s.n = s.n + 1;
                        }
                        let item = items[j];
                        if got(&out, item) {
                            found = true;
                            break;
                        }
                        // A quantified (*ACCEPT) is a group around the verb
                        // (as upstream wraps it), so only a bare one ends the
                        // branch here.
                        if is_accept(ir, item) {
                            break;
                        }
                        j += 1;
                    }
                    found
                },
                NodeKind::Alternation(items) => {
                    let mut all = true;
                    let mut j: usize = 0;
                    while j < items.len()
                        invariant
                            j <= items@.len(),
                            s.n == s0 + j,
                        decreases items.len() - j,
                    {
                        // PW5: one round per member.
                        proof {
                            s.n = s.n + 1;
                        }
                        if !got(&out, items[j]) {
                            all = false;
                            break;
                        }
                        j += 1;
                    }
                    all
                },
                NodeKind::Group(c)
                | NodeKind::Atomic(c)
                | NodeKind::Capture { child: c, .. }
                | NodeKind::ScriptRun { child: c, .. } => got(&out, *c),
                NodeKind::Conditional(c) => match c.no {
                    Some(no) => got(&out, no) && got(&out, c.yes),
                    None => false,
                },
                NodeKind::Repeat(r) => r.min > 0 && got(&out, r.child),
                _ => false,
            }
        };
        proof {
            assert(s0 <= s.n <= s0 + items_of(&ir.nodes@[k as int].kind));
            mk = mk + (s.n - s0);
        }
        crate::budget::push_within(&mut out, value);
        k += 1;
    }
    Ok(out)
}

// ---- The walk ----

/// Where a frame of the walk stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cursor {
    /// At the start of a node.
    Enter(NodeId),
    /// Just after a node.
    Leave(NodeId),
    /// Finished, with this result (after its sub-frames succeed).
    Done(bool),
}

/// One `compare_opcodes()` call.
#[derive(Clone, Copy, Debug)]
struct Frame {
    cursor: Cursor,
    /// Upstream's `entered_a_group`: the walk entered a group after the
    /// repeat, so an atomic group or assertion it ends cannot be relied on.
    entered: bool,
    started: bool,
}

impl Frame {
    fn new(cursor: Cursor, entered: bool) -> (r: Frame)
        ensures
            r == (Frame { cursor, entered, started: false }),
    {
        Frame { cursor, entered, started: false }
    }
}

/// What [`Walker::advance`] gives: whether to go on (`None`) or the
/// answer, the states done after it, and the piece a sequence's walk
/// stands before.
type Advanced = (Result<Option<bool>, CompileError>, Ghost<Set<(Spot, bool)>>, Ghost<int>);

/// What starting a frame did ([`Walker::begin`]).
#[derive(PartialEq, Eq)]
enum Begin {
    /// A frame had started at its state: it is dropped.
    Seen,
    /// No call is left.
    Limit,
    /// It started, spending a call.
    Started,
}

/// A sequence's walk of one repeat, for its proof ([`Walker::wflat`]):
/// whether the walk is one (`on`), the calls and generation before it,
/// the repeat, its piece, its item's token and the walk's answer.
// Ghost, as [`Spot`].
#[allow(dead_code)]
struct Fl {
    on: bool,
    c0: int,
    g0: int,
    id: NodeId,
    t: int,
    bt: Tok,
    goal: bool,
}

/// What one step of a frame decided.
enum Step {
    /// Keep walking from the frame's (updated) cursor.
    Go,
    /// The frame succeeded.
    True,
    /// The repeat cannot be possessified.
    False,
}

/// The steps left from a cursor: [`cross`] and [`beyond`] for the start of
/// a node, [`beyond`] for its end.
spec fn cost(t: &Tree, ir: &Ir, c: Cursor) -> nat {
    match c {
        Cursor::Enter(x) => cross(ir, x.spec_index() as int) + beyond(t, ir, x.spec_index() as int),
        Cursor::Leave(x) => beyond(t, ir, x.spec_index() as int),
        Cursor::Done(_) => 0,
    }
}

/// A frame's weight: one before it starts; once started, its steps left
/// times `b`, which is more than the frames one step can spawn, and one.
spec fn weigh(t: &Tree, ir: &Ir, f: Frame, b: nat) -> nat {
    if f.started {
        cost(t, ir, f.cursor) * b + 1
    } else {
        1
    }
}

/// The weight of a stack of frames.
spec fn load(t: &Tree, ir: &Ir, s: Seq<Frame>, b: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        load(t, ir, s.drop_last(), b) + weigh(t, ir, s.last(), b)
    }
}

proof fn lemma_load_update(t: &Tree, ir: &Ir, s: Seq<Frame>, b: nat, f: Frame)
    requires
        s.len() > 0,
    ensures
        load(t, ir, s.update(s.len() - 1, f), b) == load(t, ir, s, b) - weigh(t, ir, s.last(), b)
            + weigh(t, ir, f, b),
{
    assert(s.update(s.len() - 1, f).drop_last() =~= s.drop_last());
}

/// A frame weighs at least one, and one before it starts.
proof fn lemma_weigh_pos(t: &Tree, ir: &Ir, f: Frame, b: nat)
    ensures
        weigh(t, ir, f, b) >= 1,
        !f.started ==> weigh(t, ir, f, b) == 1,
{
}

proof fn lemma_load_push(t: &Tree, ir: &Ir, s: Seq<Frame>, b: nat, f: Frame)
    ensures
        load(t, ir, s.push(f), b) == load(t, ir, s, b) + weigh(t, ir, f, b),
{
    assert(s.push(f).drop_last() =~= s);
}

/// A cursor names a node of the arena, and the start of a node a
/// reachable one.
spec fn placed(t: &Tree, ir: &Ir, c: Cursor) -> bool {
    match c {
        Cursor::Enter(x) => x.spec_index() < ir.nodes@.len() && t.reachable@[x.spec_index() as int],
        Cursor::Leave(x) => x.spec_index() < ir.nodes@.len(),
        Cursor::Done(_) => true,
    }
}

/// Child `j` (of those [`kids`] counts) of a reachable node `x`: below
/// `x`, linked to it, reachable, and its end one step from what follows.
proof fn lemma_kid(t: &Tree, ir: &Ir, x: int, j: int)
    requires
        ir.wf(),
        t.inv(ir),
        0 <= x < ir.nodes@.len(),
        t.reachable@[x],
        0 <= j < kids(&ir.nodes@[x].kind).len(),
    ensures
        ({
            let c = kids(&ir.nodes@[x].kind)[j].spec_index() as int;
            &&& 0 <= c < x
            &&& t.parent@[c] == x
            &&& t.reachable@[c]
            &&& beyond(t, ir, c) == 1 + (match &ir.nodes@[x].kind {
                NodeKind::Concat(items) => rest(ir, items@, j + 1, x),
                _ => 0,
            }) + beyond(t, ir, x)
        }),
{
    let ks = kids(&ir.nodes@[x].kind);
    assert(children_below(&ir.nodes@[x].kind, x));
    assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, x));
    let c = ks[j].spec_index() as int;
    assert(t.parent@[c] == x && t.reachable@[c]);
    assert(c < x) by {
        match &ir.nodes@[x].kind {
            NodeKind::Concat(items) => assert(items@[j].spec_index() < x),
            NodeKind::Alternation(items) => assert(items@[j].spec_index() < x),
            _ => {},
        }
    }
    if let NodeKind::Concat(items) = &ir.nodes@[x].kind {
        assert(t.pos@[items@[j].spec_index() as int] == j);
    }
}

/// The end of a node with a parent is at least one step further from the
/// end of the pattern than the parent's end.
proof fn lemma_up(t: &Tree, ir: &Ir, x: int)
    requires
        t.inv(ir),
        0 <= x < ir.nodes@.len(),
        t.parent@[x] != usize::MAX,
    ensures
        x < t.parent@[x] < ir.nodes@.len(),
        t.reachable@[t.parent@[x] as int],
        t.reachable@[x],
        beyond(t, ir, x) >= 1 + beyond(t, ir, t.parent@[x] as int),
{
}

/// The member after `x` in its sequence: one step from the end of `x`.
proof fn lemma_next(t: &Tree, ir: &Ir, x: int, nx: NodeId)
    requires
        ir.wf(),
        t.inv(ir),
        0 <= x < ir.nodes@.len(),
        t.parent@[x] != usize::MAX,
        ir.nodes@[t.parent@[x] as int].kind is Concat,
        t.next@[x] == Some(nx),
    ensures
        nx.spec_index() < ir.nodes@.len(),
        t.reachable@[nx.spec_index() as int],
        cross(ir, nx.spec_index() as int) + beyond(t, ir, nx.spec_index() as int) + 1 == beyond(
            t,
            ir,
            x,
        ),
{
    let p = t.parent@[x] as int;
    if let NodeKind::Concat(items) = &ir.nodes@[p].kind {
        assert(linked(t.pos@, t.next@, items@, x));
        let j = t.pos@[x];
        assert(j + 1 < items@.len());
        assert(nx == items@[j + 1]);
        assert(children_below(&ir.nodes@[p].kind, p));
        assert(nx.spec_index() < p);
        assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, p));
        assert(kids(&ir.nodes@[p].kind)[j + 1] == nx);
        assert(t.parent@[nx.spec_index() as int] == p);
        assert(t.pos@[items@[j + 1].spec_index() as int] == j + 1);
    }
}

// ---- AP1: the walk covers what can follow the repeat ----

/// A cursor in specifications, by node index.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
enum Spot {
    Enter(int),
    Leave(int),
    Done(bool),
}

spec fn spot(c: Cursor) -> Spot {
    match c {
        Cursor::Enter(x) => Spot::Enter(x.spec_index() as int),
        Cursor::Leave(x) => Spot::Leave(x.spec_index() as int),
        Cursor::Done(b) => Spot::Done(b),
    }
}

/// Where a frame stands: its cursor and `entered`.
spec fn state(f: Frame) -> (Spot, bool) {
    (spot(f.cursor), f.entered)
}

/// What the walk does from a state, where it does not give up:
/// - `Stop`: nothing after it can be reached by backtracking into the
///   repeat (an item that always consumes a character, an atomic end
///   reached without entering a group, the end of the pattern);
/// - `Compare`: the base is compared with node `m`'s item, and when the
///   node may match nothing, the walk goes on at the state given;
/// - `To`: the walk goes on at every state listed.
// Ghost, as [`Spot`].
#[allow(dead_code)]
enum Next {
    Stop,
    Compare(int, bool, Spot, bool),
    To(Seq<(Spot, bool)>),
}

/// The nodes [`is_char_item`] accepts.
spec fn char_kind(kind: &NodeKind) -> bool {
    match kind {
        NodeKind::Literal(_)
        | NodeKind::CaselessLiteral(_)
        | NodeKind::Class(_)
        | NodeKind::Property(_)
        | NodeKind::AnyChar
        | NodeKind::AnyNotNewline
        | NodeKind::AnyCodeUnit
        | NodeKind::AnyNewline
        | NodeKind::ExtendedGrapheme => true,
        _ => false,
    }
}

/// A group's body.
spec fn body(kind: &NodeKind) -> NodeId {
    match kind {
        NodeKind::Group(c) => *c,
        NodeKind::Atomic(c) => *c,
        NodeKind::Capture { child: c, .. } => *c,
        _ => arbitrary(),
    }
}

/// A group body's branches: an alternation's members, or the body.
spec fn branches(ir: &Ir, child: NodeId) -> Seq<NodeId> {
    match &ir.nodes@[child.spec_index() as int].kind {
        NodeKind::Alternation(items) => items@,
        _ => seq![child],
    }
}

/// Entering group `g` from a frame with `entered` `e`: every branch, the
/// last in this frame and the others in their own, all now in a group.
spec fn group_entry(ir: &Ir, g: int, e: bool) -> Seq<(Spot, bool)> {
    let child = body(&ir.nodes@[g].kind);
    let bs = branches(ir, child);
    if bs.len() == 0 {
        seq![(Spot::Leave(child.spec_index() as int), e)]
    } else {
        seq![(Spot::Enter(bs.last().spec_index() as int), true)] + Seq::new(
            (bs.len() - 1) as nat,
            |j: int| (Spot::Enter(bs[j].spec_index() as int), true),
        )
    }
}

/// The start of node `x`.
spec fn enter_next(ir: &Ir, x: int, e: bool) -> Next {
    match &ir.nodes@[x].kind {
        NodeKind::Empty | NodeKind::Callout(_) => Next::To(seq![(Spot::Leave(x), e)]),
        NodeKind::Concat(items) => if items@.len() > 0 {
            Next::To(seq![(Spot::Enter(items@[0].spec_index() as int), e)])
        } else {
            Next::To(seq![(Spot::Leave(x), e)])
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_) => Next::To(group_entry(ir, x, e)),
        NodeKind::Repeat(r) => {
            let c = r.child.spec_index() as int;
            if char_kind(&ir.nodes@[c].kind) {
                if r.max == Some(0u32) {
                    Next::To(seq![(Spot::Leave(x), e)])
                } else {
                    Next::Compare(c, r.min == 0, Spot::Leave(x), e)
                }
            } else if r.greed == Greed::Possessive {
                if r.min == 0 {
                    // What follows the group too, in its own frame
                    // (ABI-029): upstream stops at `OP_ONCE`'s end.
                    Next::To(group_entry(ir, c, true).push((Spot::Leave(x), e)))
                } else {
                    Next::To(group_entry(ir, c, true))
                }
            } else if r.min == 0 {
                // What follows the group, in its own frame.
                Next::To(group_entry(ir, c, e).push((Spot::Leave(x), e)))
            } else {
                Next::To(group_entry(ir, c, e))
            }
        },
        _ => Next::Compare(x, false, Spot::Leave(x), e),
    }
}

/// `OP_KET`, then on from `after`.
spec fn ket_next(after: int, atomic: bool, e: bool) -> Next {
    if atomic {
        Next::Stop
    } else {
        Next::To(seq![(Spot::Leave(after), e)])
    }
}

/// The end of group `g`.
spec fn close_next(ir: &Ir, t: &Tree, g: int, e: bool) -> Next {
    let atomic = ir.nodes@[g].kind is Atomic;
    let q = t.parent@[g];
    if q != usize::MAX && ir.nodes@[q as int].kind is Repeat {
        let r = ir.nodes@[q as int].kind->Repeat_0;
        match r.max {
            Some(max) => if max == 0 {
                ket_next(q as int, atomic, e)
            } else if atomic {
                Next::Stop
            } else {
                // The next copy, and what follows the last.
                let then = if r.greed == Greed::Possessive {
                    (Spot::Done(!e), e)
                } else {
                    (Spot::Leave(q as int), e)
                };
                if max >= 2 {
                    Next::To(seq![then, (Spot::Enter(g), e)])
                } else {
                    Next::To(seq![then])
                }
            },
            None => ket_next(q as int, false, e),
        }
    } else {
        ket_next(g, atomic, e)
    }
}

/// The end of a group upstream's rules pass over.
spec fn other_next(ir: &Ir, t: &Tree, g: int, e: bool) -> Next {
    let q = t.parent@[g];
    if q != usize::MAX && ir.nodes@[q as int].kind is Repeat {
        let r = ir.nodes@[q as int].kind->Repeat_0;
        if r.greed == Greed::Possessive {
            Next::Stop
        } else {
            Next::To(seq![(Spot::Leave(q as int), e)])
        }
    } else {
        Next::To(seq![(Spot::Leave(g), e)])
    }
}

/// The end of node `x`.
spec fn leave_next(ir: &Ir, t: &Tree, x: int, e: bool) -> Next {
    let p = t.parent@[x];
    if p == usize::MAX {
        Next::Stop
    } else {
        let p = p as int;
        match &ir.nodes@[p].kind {
            NodeKind::Concat(_) => match t.next@[x] {
                Some(n) => Next::To(seq![(Spot::Enter(n.spec_index() as int), e)]),
                None => Next::To(seq![(Spot::Leave(p), e)]),
            },
            NodeKind::Alternation(_) => Next::To(seq![(Spot::Leave(p), e)]),
            NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_) => close_next(ir, t, p, e),
            NodeKind::ScanSubstring { .. } | NodeKind::Conditional(_) => other_next(ir, t, p, e),
            NodeKind::ScriptRun { atomic, .. } => if *atomic {
                Next::Stop
            } else {
                other_next(ir, t, p, e)
            },
            _ => Next::Stop,
        }
    }
}

/// What the walk does from state `(s, e)`.
#[verifier::opaque]
spec fn next(ir: &Ir, t: &Tree, s: Spot, e: bool) -> Next {
    match s {
        Spot::Enter(x) => enter_next(ir, x, e),
        Spot::Leave(x) => leave_next(ir, t, x, e),
        Spot::Done(_) => Next::Stop,
    }
}

/// One step of the walk, from `u` to `v`.
spec fn succ(ir: &Ir, t: &Tree, u: (Spot, bool), v: (Spot, bool)) -> bool {
    match next(ir, t, u.0, u.1) {
        Next::Stop => false,
        Next::Compare(_, empty, s, e) => empty && v == (s, e),
        Next::To(ts) => ts.contains(v),
    }
}

/// A run of the walk: each state one step on from the one before.
spec fn path(ir: &Ir, t: &Tree, p: Seq<(Spot, bool)>) -> bool {
    p.len() > 0 && forall|i: int| 0 <= i < p.len() - 1 ==> #[trigger] succ(ir, t, p[i], p[i + 1])
}

/// `nx` compares the base with node `m`.
spec fn compares(nx: Next, m: int) -> bool {
    match nx {
        Next::Compare(mm, _, _, _) => mm == m,
        _ => false,
    }
}

/// Node `m` can come first after the repeat `x`: the walk from the
/// repeat's end reaches a comparison with it.
spec fn follows(ir: &Ir, t: &Tree, x: int, m: int) -> bool {
    exists|p: Seq<(Spot, bool)>|
        #[trigger] path(ir, t, p) && p[0] == (Spot::Leave(x), false) && compares(next(ir, t, p.last().0, p.last().1), m)
}

/// The base passes [`compare`] with `it`: disjoint up to `max`, unless a
/// set is not normalized.
spec fn passed(base: Item, it: Item, max: u32) -> bool {
    item_ok(base) && item_ok(it) ==> disjoint_to(base, it, max)
}

/// The base was compared with node `m`'s item and passed.
spec fn cleared(ir: &Ir, width: Width, base: Item, m: int) -> bool {
    exists|it: Item| #[trigger] describes(ir, width, &ir.nodes@[m], it) && passed(base, it, max_of(ir, width))
}

/// A state is done or held by a frame on the stack.
spec fn known(done: Set<(Spot, bool)>, stack: Seq<Frame>, v: (Spot, bool)) -> bool {
    done.contains(v) || exists|i: int| 0 <= i < stack.len() && #[trigger] state(stack[i]) == v
}

/// A state's step was taken and passed: its comparison cleared, and every
/// state it goes on to known.
spec fn ok_from(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    d: (Spot, bool),
    done: Set<(Spot, bool)>,
    stack: Seq<Frame>,
) -> bool {
    match next(ir, t, d.0, d.1) {
        Next::Stop => true,
        Next::Compare(m, empty, s, e) => cleared(ir, width, base, m) && (empty ==> known(done, stack, (s, e))),
        Next::To(ts) => forall|j: int| 0 <= j < ts.len() ==> known(done, stack, #[trigger] ts[j]),
    }
}

/// `new` is `old` with its top frame's cursor moved (still started) and
/// frames that have not started pushed, and every state in `ts` is held by
/// one of those, and each of those stands at a state of `ts`.
spec fn extends(old: Seq<Frame>, new: Seq<Frame>, ts: Seq<(Spot, bool)>) -> bool {
    &&& old.len() > 0
    &&& new.len() >= old.len()
    &&& forall|i: int| 0 <= i < old.len() - 1 ==> #[trigger] new[i] == old[i]
    &&& new[old.len() - 1].started
    &&& forall|i: int| old.len() <= i < new.len() ==> !(#[trigger] new[i]).started
    &&& forall|j: int| 0 <= j < ts.len() ==> held(new, old.len() - 1, #[trigger] ts[j])
    &&& forall|i: int| old.len() - 1 <= i < new.len() ==> ts.contains(state(#[trigger] new[i]))
}

/// A frame at or above `lo` stands at `v`.
spec fn held(stack: Seq<Frame>, lo: int, v: (Spot, bool)) -> bool {
    exists|i: int| lo <= i < stack.len() && #[trigger] state(stack[i]) == v
}

/// A frame that started is at `v`.
spec fn started_at(stack: Seq<Frame>, v: (Spot, bool)) -> bool {
    exists|i: int| 0 <= i < stack.len() && stack[i].started && #[trigger] state(stack[i]) == v
}

/// A frame started at `(s, e)` for the current repeat (`generation`).
spec fn stamped(seen: Seq<u32>, generation: u32, s: Spot, e: bool) -> bool {
    let k = slot(s, e);
    0 <= k < seen.len() && seen[k] == generation
}

/// The `seen` slot of a state; -1 for none.
spec fn slot(s: Spot, e: bool) -> int {
    let b: int = if e { 1 } else { 0 };
    match s {
        Spot::Enter(x) => 4 * x + b,
        Spot::Leave(x) => 4 * x + 2 + b,
        Spot::Done(_) => -1,
    }
}

proof fn lemma_slot(s: Spot, e: bool, s2: Spot, e2: bool)
    requires
        slot(s, e) == slot(s2, e2),
        slot(s, e) >= 0,
        s matches Spot::Enter(x) ==> x >= 0,
        s matches Spot::Leave(x) ==> x >= 0,
        s2 matches Spot::Enter(x) ==> x >= 0,
        s2 matches Spot::Leave(x) ==> x >= 0,
    ensures
        s == s2 && e == e2,
{
}

/// The step `r` from the top frame of `w` passed, by `nx`, and left
/// `stack`.
spec fn result_ok(w: &Walker, stack: Seq<Frame>, r: Result<Step, CompileError>, nx: Next) -> bool {
    &&& r matches Ok(Step::True) ==> match nx {
        Next::Stop => true,
        Next::Compare(m, empty, _, _) => !empty && w.cleared(m),
        Next::To(_) => false,
    }
    &&& r matches Ok(Step::Go) ==> match nx {
        Next::Stop => false,
        Next::Compare(m, empty, s, e) => empty && w.cleared(m) && extends(w.stack@, stack, seq![(s, e)]),
        Next::To(ts) => extends(w.stack@, stack, ts),
    }
}

/// `extends` asks only that each state be held somewhere.
proof fn lemma_extends_sub(old: Seq<Frame>, new: Seq<Frame>, a: Seq<(Spot, bool)>, b: Seq<(Spot, bool)>)
    requires
        extends(old, new, a),
        forall|j: int| 0 <= j < b.len() ==> a.contains(#[trigger] b[j]),
        forall|j: int| 0 <= j < a.len() ==> b.contains(#[trigger] a[j]),
    ensures
        extends(old, new, b),
{
    assert forall|j: int| 0 <= j < b.len() implies held(new, old.len() - 1, #[trigger] b[j]) by {
        let k = choose|k: int| 0 <= k < a.len() && a[k] == b[j];
        assert(held(new, old.len() - 1, a[k]));
    }
    assert forall|i: int| old.len() - 1 <= i < new.len() implies b.contains(state(#[trigger] new[i])) by {
        let k = choose|k: int| 0 <= k < a.len() && a[k] == state(new[i]);
    }
}

/// `extends` reads only the frames below the top and the stack's height.
proof fn lemma_extends_top(a: Seq<Frame>, b: Seq<Frame>, c: Seq<Frame>, ts: Seq<(Spot, bool)>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() - 1 ==> #[trigger] b[i] == a[i],
        extends(b, c, ts),
    ensures
        extends(a, c, ts),
{
}

/// A frame pushed that has not started.
proof fn lemma_extends_push(old: Seq<Frame>, new: Seq<Frame>, ts: Seq<(Spot, bool)>, f: Frame)
    requires
        extends(old, new, ts),
        !f.started,
    ensures
        extends(old, new.push(f), ts.push(state(f))),
{
    let n2 = new.push(f);
    assert forall|j: int| 0 <= j < ts.push(state(f)).len() implies held(n2, old.len() - 1, #[trigger] ts.push(state(f))[j]) by {
        if j < ts.len() {
            assert(held(new, old.len() - 1, ts[j]));
            let i = choose|i: int| old.len() - 1 <= i < new.len() && #[trigger] state(new[i]) == ts[j];
            assert(n2[i] == new[i]);
        } else {
            assert(n2[new.len() as int] == f);
        }
    }
    assert forall|i: int| 0 <= i < old.len() - 1 implies #[trigger] n2[i] == old[i] by {
        assert(n2[i] == new[i]);
    }
    assert forall|i: int| old.len() <= i < n2.len() implies !(#[trigger] n2[i]).started by {
        if i < new.len() {
            assert(n2[i] == new[i]);
        }
    }
    let t2 = ts.push(state(f));
    assert forall|i: int| old.len() - 1 <= i < n2.len() implies t2.contains(state(#[trigger] n2[i])) by {
        if i < new.len() {
            assert(n2[i] == new[i]);
            let k = choose|k: int| 0 <= k < ts.len() && ts[k] == state(new[i]);
            assert(t2[k] == ts[k]);
        } else {
            assert(t2[ts.len() as int] == state(f));
        }
    }
}

/// Every state `a` knows, `b` knows: a step taken stays passed.
proof fn lemma_ok_from_mono(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    d: (Spot, bool),
    da: Set<(Spot, bool)>,
    sa: Seq<Frame>,
    db: Set<(Spot, bool)>,
    sb: Seq<Frame>,
)
    requires
        ok_from(ir, t, width, base, d, da, sa),
        forall|v: (Spot, bool)| known(da, sa, v) ==> known(db, sb, v),
    ensures
        ok_from(ir, t, width, base, d, db, sb),
{
    match next(ir, t, d.0, d.1) {
        Next::Stop => {},
        Next::Compare(m, empty, s, e) => {
            if empty {
                assert(known(da, sa, (s, e)));
            }
        },
        Next::To(ts) => {
            assert forall|j: int| 0 <= j < ts.len() implies known(db, sb, #[trigger] ts[j]) by {
                assert(known(da, sa, ts[j]));
            }
        },
    }
}

/// Every state done passes against `db` and `sb` when they know what `da`
/// and `sa` know.
proof fn lemma_all_mono(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    da: Set<(Spot, bool)>,
    sa: Seq<Frame>,
    db: Set<(Spot, bool)>,
    sb: Seq<Frame>,
)
    requires
        forall|d: (Spot, bool)| #[trigger] da.contains(d) ==> ok_from(ir, t, width, base, d, da, sa),
        forall|v: (Spot, bool)| known(da, sa, v) ==> known(db, sb, v),
    ensures
        forall|d: (Spot, bool)| #[trigger] da.contains(d) ==> ok_from(ir, t, width, base, d, db, sb),
{
    assert forall|d: (Spot, bool)| #[trigger] da.contains(d) implies ok_from(ir, t, width, base, d, db, sb) by {
        lemma_ok_from_mono(ir, t, width, base, d, da, sa, db, sb);
    }
}

/// Two stacks whose frames stand at the same states know the same.
proof fn lemma_known_same(done: Set<(Spot, bool)>, a: Seq<Frame>, b: Seq<Frame>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] state(a[i]) == state(b[i]),
    ensures
        forall|v: (Spot, bool)| known(done, a, v) ==> known(done, b, v),
{
    assert forall|v: (Spot, bool)| known(done, a, v) implies known(done, b, v) by {
        if !done.contains(v) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] state(a[i]) == v;
            assert(state(b[i]) == v);
        }
    }
}

/// Popping a frame whose state is known without it.
proof fn lemma_known_pop(done: Set<(Spot, bool)>, s: Seq<Frame>, t: (Spot, bool))
    requires
        s.len() > 0,
        t == state(s.last()),
        known(done, s.drop_last(), t),
    ensures
        forall|v: (Spot, bool)| known(done, s, v) ==> known(done, s.drop_last(), v),
{
    assert forall|v: (Spot, bool)| known(done, s, v) implies known(done, s.drop_last(), v) by {
        if !done.contains(v) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] state(s[i]) == v;
            if i < s.len() - 1 {
                assert(state(s.drop_last()[i]) == v);
            }
        }
    }
}

/// Popping a frame whose state is done.
proof fn lemma_started_pop(done: Set<(Spot, bool)>, s: Seq<Frame>)
    requires
        s.len() > 0,
        done.contains(state(s.last())),
    ensures
        forall|v: (Spot, bool)| started_at(s, v) ==> done.contains(v) || started_at(s.drop_last(), v),
{
    assert forall|v: (Spot, bool)| started_at(s, v) implies done.contains(v) || started_at(s.drop_last(), v) by {
        let i = choose|i: int| 0 <= i < s.len() && s[i].started && #[trigger] state(s[i]) == v;
        if i < s.len() - 1 {
            assert(s.drop_last()[i] == s[i]);
        }
    }
}

/// The states `done` holds are closed under the walk's steps: a run
/// that starts in it stays in it.
proof fn lemma_path(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    done: Set<(Spot, bool)>,
    p: Seq<(Spot, bool)>,
    k: int,
)
    requires
        path(ir, t, p),
        done.contains(p[0]),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, Seq::<Frame>::empty()),
        0 <= k < p.len(),
    ensures
        done.contains(p[k]),
    decreases k,
{
    if k > 0 {
        lemma_path(ir, t, width, base, done, p, k - 1);
        let u = p[k - 1];
        let v = p[(k - 1) + 1];
        assert(succ(ir, t, u, v));
        assert(v == p[k]);
        assert(ok_from(ir, t, width, base, u, done, Seq::<Frame>::empty()));
        match next(ir, t, u.0, u.1) {
            Next::Stop => {},
            Next::Compare(m, empty, s, e) => {
                assert(known(done, Seq::<Frame>::empty(), (s, e)));
            },
            Next::To(ts) => {
                let j = choose|j: int| 0 <= j < ts.len() && ts[j] == v;
                assert(known(done, Seq::<Frame>::empty(), ts[j]));
            },
        }
    }
}

/// What AP1 asks of the walk, for the repeat at `x` with item `base`:
/// every node that can come first after it was compared with the base and
/// passed. With [`describes`], each such node's characters, up to the
/// mode's largest, are outside the base's (see [`lemma_cleared`]).
spec fn walk_ok(ir: &Ir, t: &Tree, width: Width, base: Item, x: int) -> bool {
    forall|m: int| #[trigger] follows(ir, t, x, m) ==> cleared(ir, width, base, m)
}

/// `s1` is `s0` with its top frame, which had not started, started.
spec fn top_started(s0: Seq<Frame>, s1: Seq<Frame>) -> bool {
    &&& s0.len() > 0
    &&& s1 == s0.update(s0.len() - 1, s1.last())
    &&& state(s1.last()) == state(s0.last())
    &&& !s0.last().started
    &&& s1.last().started
}

/// Starting the top frame keeps every state known, and every done state's
/// step passed.
#[verifier::spinoff_prover]
proof fn lemma_start_top(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    done: Set<(Spot, bool)>,
    s0: Seq<Frame>,
    s1: Seq<Frame>,
)
    requires
        top_started(s0, s1),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, s0),
    ensures
        forall|v: (Spot, bool)| known(done, s0, v) ==> known(done, s1, v),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, s1),
{
    assert forall|i: int| 0 <= i < s0.len() implies #[trigger] state(s1[i]) == state(s0[i]) by {}
    lemma_known_same(done, s0, s1);
    lemma_all_mono(ir, t, width, base, done, s0, done, s1);
}

/// Popping a top frame whose state is done keeps every state known, every
/// done state's step passed, and every stamped state done or started.
#[verifier::spinoff_prover]
proof fn lemma_true_pop(
    ir: &Ir,
    t: &Tree,
    width: Width,
    base: Item,
    done: Set<(Spot, bool)>,
    s: Seq<Frame>,
    seen: Seq<u32>,
    g: u32,
)
    requires
        s.len() > 0,
        done.contains(state(s.last())),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, s),
        forall|x: Spot, e: bool| #[trigger] stamped(seen, g, x, e) ==> done.contains((x, e)) || started_at(s, (x, e)),
    ensures
        forall|v: (Spot, bool)| known(done, s, v) ==> known(done, s.drop_last(), v),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, s.drop_last()),
        forall|x: Spot, e: bool| #[trigger]
            stamped(seen, g, x, e) ==> done.contains((x, e)) || started_at(s.drop_last(), (x, e)),
{
    lemma_known_pop(done, s, state(s.last()));
    lemma_all_mono(ir, t, width, base, done, s, done, s.drop_last());
    lemma_started_pop(done, s);
}

/// A frame starting at a state already stamped is dropped (`seen_before`):
/// the frame stamped it, so with every stamped state done or started in
/// `s0`, the state is done or started below it, and every stamped state is
/// done or started with the frame gone.
#[verifier::spinoff_prover]
proof fn lemma_seen_drop(done: Set<(Spot, bool)>, s0: Seq<Frame>, s1: Seq<Frame>, seen: Seq<u32>, g: u32)
    requires
        top_started(s0, s1),
        stamped(seen, g, state(s1.last()).0, state(s1.last()).1),
        forall|s: Spot, e: bool| #[trigger] stamped(seen, g, s, e) ==> done.contains((s, e)) || started_at(s0, (s, e)),
    ensures
        known(done, s1.drop_last(), state(s1.last())),
        forall|s: Spot, e: bool| #[trigger] stamped(seen, g, s, e) ==> done.contains((s, e)) || started_at(s1.drop_last(), (s, e)),
{
    let n = s0.len() as int;
    let t = state(s1.last());
    if !done.contains(t) {
        let i = choose|i: int| 0 <= i < s0.len() && s0[i].started && #[trigger] state(s0[i]) == t;
        assert(i < n - 1);
        assert(s1.drop_last()[i] == s0[i]);
    }
    assert forall|s: Spot, e: bool| #[trigger] stamped(seen, g, s, e) implies done.contains((s, e))
        || started_at(s1.drop_last(), (s, e)) by {
        if !done.contains((s, e)) {
            let i = choose|i: int| 0 <= i < s0.len() && s0[i].started && #[trigger] state(s0[i]) == (s, e);
            assert(i < n - 1);
            assert(s1.drop_last()[i] == s0[i]);
        }
    }
}

/// A frame starting at a state not yet stamped stamps it (`seen_before`):
/// every stamped state is done or started, the new one by the frame.
#[verifier::spinoff_prover]
proof fn lemma_seen_start(
    done: Set<(Spot, bool)>,
    s0: Seq<Frame>,
    s1: Seq<Frame>,
    seen0: Seq<u32>,
    g0: u32,
    seen: Seq<u32>,
    g: u32,
)
    requires
        top_started(s0, s1),
        forall|s: Spot, e: bool| #[trigger] stamped(seen0, g0, s, e) ==> done.contains((s, e)) || started_at(s0, (s, e)),
        forall|s: Spot, e: bool| #[trigger]
            stamped(seen, g, s, e) ==> stamped(seen0, g0, s, e) || (s, e) == state(s1.last()),
    ensures
        forall|s: Spot, e: bool| #[trigger] stamped(seen, g, s, e) ==> done.contains((s, e)) || started_at(s1, (s, e)),
{
    let n = s0.len() as int;
    assert forall|s: Spot, e: bool| #[trigger] stamped(seen, g, s, e) implies done.contains((s, e)) || started_at(s1, (s, e)) by {
        if (s, e) == state(s1.last()) {
            assert(s1[n - 1].started && state(s1[n - 1]) == (s, e));
        } else {
            assert(stamped(seen0, g0, s, e));
            if !done.contains((s, e)) {
                let i = choose|i: int| 0 <= i < s0.len() && s0[i].started && #[trigger] state(s0[i]) == (s, e);
                assert(i < n - 1);
                assert(s1[i].started && state(s1[i]) == (s, e));
            }
        }
    }
}

/// A walk from `x`'s end that emptied its stack, every state it took done
/// and passed, is [`walk_ok`].
#[verifier::spinoff_prover]
proof fn lemma_walk_ok(ir: &Ir, t: &Tree, width: Width, base: Item, x: int, done: Set<(Spot, bool)>)
    requires
        done.contains((Spot::Leave(x), false)),
        forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> ok_from(ir, t, width, base, d, done, Seq::<Frame>::empty()),
    ensures
        walk_ok(ir, t, width, base, x),
{
    assert forall|m: int| #[trigger] follows(ir, t, x, m) implies cleared(ir, width, base, m) by {
        let p = choose|p: Seq<(Spot, bool)>|
            #[trigger] path(ir, t, p) && p[0] == (Spot::Leave(x), false) && compares(next(ir, t, p.last().0, p.last().1), m);
        lemma_path(ir, t, width, base, done, p, p.len() - 1);
        assert(ok_from(ir, t, width, base, p.last(), done, Seq::<Frame>::empty()));
    }
}

/// A walk that ended with every frame passed: each state it reached is
/// done, so every node that can come first after the repeat `x` cleared
/// the comparison.
proof fn lemma_walk_done(ir: &Ir, t: &Tree, width: Width, b: Item, done: Set<(Spot, bool)>, x: int)
    requires
        known(done, Seq::<Frame>::empty(), (Spot::Leave(x), false)),
        forall|d: (Spot, bool)| #[trigger]
            done.contains(d) ==> ok_from(ir, t, width, b, d, done, Seq::<Frame>::empty()),
    ensures
        walk_ok(ir, t, width, b, x),
{
    let from = (Spot::Leave(x), false);
    assert forall|m: int| #[trigger] follows(ir, t, x, m) implies cleared(ir, width, b, m) by {
        let p = choose|p: Seq<(Spot, bool)>|
            #[trigger] path(ir, t, p) && p[0] == from && compares(next(ir, t, p.last().0, p.last().1), m);
        let v = p.last();
        assert(done.contains(from));
        lemma_path(ir, t, width, b, done, p, p.len() - 1);
        assert(ok_from(ir, t, width, b, v, done, Seq::<Frame>::empty()));
    }
}

/// What a cleared comparison means for the node's characters.
proof fn lemma_cleared(ir: &Ir, width: Width, base: Item, m: int, c: u32)
    requires
        cleared(ir, width, base, m),
        node_sets_wf(&ir.nodes@[m]),
        item_ok(base),
        c <= max_of(ir, width),
        node_first(ir, &ir.nodes@[m], c),
    ensures
        !conflicts(base, c),
{
    let it = choose|it: Item| #[trigger] describes(ir, width, &ir.nodes@[m], it) && passed(base, it, max_of(ir, width));
    assert(conflicts(it, c));
}

// ---- DE1: the walk of a repeat of a sequence ----

/// The token of the item node `x - 1` as a repeat at `x` repeats it
/// ([`rep_tok`]).
#[verifier::opaque]
spec fn child_tok(ir: &Ir, x: int) -> Tok {
    cg_pcre2_syntax::subset::rep_tok(tok_of(ir.nodes@[x - 1].kind), ir.nodes@[x - 1].options.compile)
}

/// An item compares as a repeat's item of its token does
/// ([`cg_pcre2_syntax::subset::rep_tok`]): a character written caselessly
/// has the same character.
proof fn lemma_sitem_rep(it: Item, t: Tok, c: u32)
    requires
        sitem(it, t),
    ensures
        sitem(it, cg_pcre2_syntax::subset::rep_tok(t, c)),
        sdoll(it, t) ==> sdoll(it, cg_pcre2_syntax::subset::rep_tok(t, c)),
{
    assert forall|x: u32| x < 256 implies (#[trigger] tok_has(cg_pcre2_syntax::subset::rep_tok(t, c), x) == item_has(it, x)) by {
        assert(tok_has(t, x) == item_has(it, x));
    }
}

/// The answer of the walk of a repeat of `bt`, piece `t` of a sequence.
#[verifier::opaque]
spec fn walk_goal(ir: &Ir, bt: Tok, greedy: bool, t: int) -> bool {
    walk_from(ir_rseq_toks(ir), bt, greedy, t + 1)
}

/// Piece `t` of a sequence is a repeat auto-possessification examines
/// (`cand`), and it chooses it when `goal`.
#[verifier::opaque]
spec fn pres(ir: &Ir, t: int, cand: bool, goal: bool) -> bool {
    let ts = ir_rseq_toks(ir);
    &&& 0 <= t < ts.len()
    &&& rep_cand(ts[t]) == cand
    &&& chosen_at(ts, t) == (cand && goal)
}

/// Node `x` is piece `t` of the sequence `ir` is ([`ir_is_rseq`]): a
/// `Concat` root's item `t`, or the root itself, as piece 0.
spec fn at_piece(ir: &Ir, x: int, t: int) -> bool {
    match &ir.nodes@[ir.root.spec_index() as int].kind {
        NodeKind::Concat(items) => 0 <= t < items@.len() && items@[t].spec_index() == x,
        NodeKind::Empty => false,
        _ => t == 0 && x == ir.root.spec_index(),
    }
}

/// The cursor `c` stands before piece `i` of the sequence `ir` is: just
/// after piece `i - 1`, at the start of piece `i`, or after the last at
/// the end of the root.
spec fn at_pos(ir: &Ir, c: Cursor, i: int) -> bool {
    match &ir.nodes@[ir.root.spec_index() as int].kind {
        NodeKind::Concat(items) => {
            ||| (1 <= i <= items@.len() && c == Cursor::Leave(items@[i - 1]))
            ||| (0 <= i < items@.len() && c == Cursor::Enter(items@[i]))
            ||| (i == items@.len() && c == Cursor::Leave(ir.root))
        },
        NodeKind::Empty => false,
        _ => i == 1 && c == Cursor::Leave(ir.root),
    }
}

/// A node kind a piece of a sequence has: an item's, or a repeat.
spec fn piece_kind(kind: &NodeKind) -> bool {
    kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Repeat
}

/// The item a repeat token repeats.
spec fn rep_tok(t: Tok) -> Tok {
    match t {
        Tok::Rep(b, _, _, _) => *b,
        _ => Tok::Other,
    }
}

/// Piece `t` of `ts` is a repeat auto-possessification examines
/// ([`candidate`]): not possessive already and not of a fixed count.
spec fn rep_cand(t: Tok) -> bool {
    t matches Tok::Rep(_, min, max, g) && g != Greed::Possessive && max != Some(min) && max != Some(0u32)
}

/// No frame is recorded past generation `g`.
#[verifier::opaque]
spec fn seen_le(seen: Seq<u32>, g: u32) -> bool {
    forall|i: int| 0 <= i < seen.len() ==> #[trigger] seen[i] <= g
}

/// Nothing is stamped with a generation past the bound.
proof fn lemma_seen_fresh(seen: Seq<u32>, g: u32, h: u32)
    requires
        seen_le(seen, g),
        g < h,
    ensures
        forall|s: Spot, e: bool| !#[trigger] stamped(seen, h, s, e),
{
    reveal(seen_le);
}

/// A later generation bounds what an earlier one did.
proof fn lemma_seen_le_grow(seen: Seq<u32>, g: u32, h: u32)
    requires
        seen_le(seen, g),
        g <= h,
    ensures
        seen_le(seen, h),
{
    reveal(seen_le);
}

/// What the walk of the repeat `id`, piece `t` of a sequence, keeps: its
/// base is the item of token `bt`, and `goal` is the walk's answer.
#[verifier::opaque]
spec fn pkeep_of(ir: &Ir, width: Width, tree: &Tree, base: Option<(Item, bool)>, id: NodeId, t: int, bt: Tok, goal: bool) -> bool {
    &&& flat_of(ir, width, tree)
    &&& at_piece(ir, id.spec_index() as int, t)
    &&& base matches Some((it, g)) && sitem(it, bt) && goal == walk_goal(ir, bt, g, t)
}

/// The pattern `ir` is a sequence ([`ir_is_rseq`]) of the 8-bit library
/// (`width`) outside UTF, a caseless node no class, and the tree `t`
/// reaches its root.
#[verifier::opaque]
spec fn flat_of(ir: &Ir, width: Width, t: &Tree) -> bool {
    &&& ir_is_rseq(ir)
    &&& width == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
    &&& ir.nodes@.len() < usize::MAX
    &&& t.reachable@[ir.root.spec_index() as int]
}

impl<'a, 'c> Walker<'a, 'c> {
    /// The walker's pattern is a sequence ([`flat_of`]).
    spec fn flat(&self) -> bool {
        flat_of(self.ir, self.cx.width, &self.tree)
    }

    /// The repeat's walk on a sequence stands before piece `i`, in one
    /// started frame, its base the item of token `bt`.
    #[verifier::opaque]
    spec fn fready(&self, i: int, bt: Tok) -> bool {
        &&& self.flat()
        &&& self.stack@.len() == 1
        &&& self.stack@[0].started
        &&& !self.stack@[0].entered
        &&& at_pos(self.ir, self.stack@[0].cursor, i)
        &&& self.base matches Some((it, _)) && sitem(it, bt)
    }

    /// What the walk from before piece `i` decides ([`walk_from`]).
    #[verifier::opaque]
    spec fn fwalk(&self, i: int, bt: Tok) -> bool {
        walk_from(ir_rseq_toks(self.ir), bt, self.base matches Some((_, g)) && g, i)
    }

    /// The walk stands as `fl` says, if it says: before piece `i`, the
    /// base the item of `bt`.
    #[verifier::opaque]
    spec fn fpre(&self, fl: Option<(int, Tok)>) -> bool {
        fl matches Some((i, bt)) && self.fready(i, bt)
    }

    /// [`Walker::fstep`] from `old`, for the walk `fl` describes.
    #[verifier::opaque]
    spec fn fpost(&self, old: &Self, r: Result<Step, CompileError>, fl: Option<(int, Tok)>) -> bool {
        match fl {
            Some((i, bt)) => self.fstep(old, r, i, bt),
            None => true,
        }
    }

    /// One step of a sequence's walk from before piece `i`: it passes the
    /// walk's answer on, or stands before piece `i` or `i + 1` with the
    /// same answer.
    #[verifier::opaque]
    spec fn fstep(&self, old: &Self, r: Result<Step, CompileError>, i: int, bt: Tok) -> bool {
        &&& r is Ok
        &&& r matches Ok(Step::True) ==> old.fwalk(i, bt) && self.stack@ == old.stack@
        &&& r matches Ok(Step::False) ==> !old.fwalk(i, bt)
        &&& r matches Ok(Step::Go) ==> (self.fready(i, bt) && self.fwalk(i, bt) == old.fwalk(i, bt)) || (self.fready(
            i + 1,
            bt,
        ) && self.fwalk(i + 1, bt) == old.fwalk(i, bt))
    }
}

// ---- DE1: the walk of a repeat of a pattern of alternatives and groups ----

/// A walk of a repeat of a pattern of alternatives and groups, for its
/// proof ([`Walker::wg`]): whether the walk is one (`on`), the calls left
/// before it, the generation before it, the repeat, its item's token, its
/// greed and the walk's answer.
// Ghost, as [`Spot`].
#[allow(dead_code)]
struct Gs {
    on: bool,
    c0: int,
    g0: int,
    id: NodeId,
    bt: Tok,
    greedy: bool,
    goal: bool,
}

/// A state of such a walk: valid, and its walk passes if the answer is
/// true.
spec fn gfine(nodes: Seq<Node>, gs: Gs, s: Spot) -> bool {
    &&& gwalk::gvalid(nodes, s)
    &&& gs.goal ==> crate::compile::gseq::gwalk(gwalk::gel(nodes), gs.bt, gs.greedy, gwalk::gpos(nodes, s))
}

/// Auto-possessification chooses the repeat `x` of such a pattern
/// ([`crate::compile::gseq::gchosen_at`] of its element).
spec fn gdec(ir: &Ir, x: int) -> bool {
    &&& ir.nodes@[x].kind is Repeat
    &&& crate::compile::gseq::gchosen_at(cg_pcre2_syntax::subset::ir_cgtoks(ir), gwalk::spos(ir.nodes@, x) - 1)
}

/// How many of the first `k` of `seen`'s slots are stamped with `g`.
spec fn gcount(seen: Seq<u32>, g: u32, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        gcount(seen, g, k - 1) + if seen[k - 1] == g {
            1int
        } else {
            0int
        }
    }
}

/// At most `k` of `k` slots are stamped.
proof fn lemma_gcount_bound(seen: Seq<u32>, g: u32, k: int)
    requires
        0 <= k,
    ensures
        0 <= gcount(seen, g, k) <= k,
    decreases k,
{
    if k > 0 {
        lemma_gcount_bound(seen, g, k - 1);
    }
}

/// Stamping a slot not stamped yet adds one.
proof fn lemma_gcount_set(seen: Seq<u32>, g: u32, i: int, k: int)
    requires
        0 <= i < k <= seen.len(),
        seen[i] != g,
    ensures
        gcount(seen.update(i, g), g, k) == gcount(seen, g, k) + 1,
    decreases k,
{
    if k - 1 > i {
        lemma_gcount_set(seen, g, i, k - 1);
    } else {
        lemma_gcount_same(seen, seen.update(i, g), g, i);
    }
}

/// Two records that agree on the first `k` slots count alike.
proof fn lemma_gcount_same(a: Seq<u32>, b: Seq<u32>, g: u32, k: int)
    requires
        0 <= k <= a.len(),
        k <= b.len(),
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
    ensures
        gcount(a, g, k) == gcount(b, g, k),
    decreases k,
{
    if k > 0 {
        lemma_gcount_same(a, b, g, k - 1);
    }
}

/// No slot is stamped with a generation past every slot's.
proof fn lemma_gcount_zero(seen: Seq<u32>, g: u32, k: int)
    requires
        0 <= k <= seen.len(),
        forall|i: int| 0 <= i < seen.len() ==> #[trigger] seen[i] < g,
    ensures
        gcount(seen, g, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_gcount_zero(seen, g, k - 1);
    }
}

impl<'a, 'c> Walker<'a, 'c> {
    /// The walker's pattern is a pattern of alternatives and groups its
    /// tree links ([`gwalk::glinked`]), in the 8-bit library outside UTF, a
    /// caseless node no class, under the default tables' `ctypes`, every
    /// `$` under a newline convention of vertical spaces.
    spec fn gm(&self) -> bool {
        &&& gwalk::glinked(self.ir, &self.tree)
        &&& dflt(self.cx)
        &&& doll_nl(self.ir)
        &&& !self.ir.facts.has_recursion
        &&& self.cx.width == Width::W8
        &&& self.ir.options.compile & UTF == 0
        &&& forall|k: int| 0 <= k < self.ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(self.ir, k)
    }

    /// The walk of a repeat of such a pattern (`gt`, its item's token)
    /// stands at a valid state ([`gwalk::gvalid`]), its base the item of
    /// that token.
    spec fn gpre(&self, gt: Option<Tok>) -> bool {
        &&& gt matches Some(bt) && (self.base matches Some((it, _)) && sitem(it, bt) && sdoll(it, bt))
        &&& self.gm()
        &&& self.stack@.len() > 0
        &&& gwalk::gvalid(self.ir.nodes@, spot(self.stack@.last().cursor))
    }

    /// A step from `old` of such a walk fails only for want of memory, and
    /// gives up exactly when [`gwalk::gok`] says.
    spec fn gpost(&self, old: &Self, r: Result<Step, CompileError>, gt: Option<Tok>) -> bool {
        gt matches Some(bt) ==> {
            &&& crate::compile::subset::heap_err(r)
            &&& r is Ok ==> ((r matches Ok(Step::False)) == !gwalk::gok(
                old.ir,
                &old.tree,
                bt,
                old.base matches Some((_, g)) && g,
                spot(old.stack@.last().cursor),
            ))
        }
    }

    /// What [`Walker::gpre`] says of a walk at the start of node `id`:
    /// no alternation; a repeat's child is the node just before it, an
    /// optional group's group or an item which [`item`] reads exactly
    /// ([`snode`]); any other node no sequence, group or repeat is such an
    /// item.
    proof fn lemma_genter_facts(&self, gt: Option<Tok>, id: NodeId)
        requires
            self.inv(),
            self.gpre(gt),
            self.stack@.last().cursor == Cursor::Enter(id),
        ensures
            id.spec_index() < self.ir.nodes@.len(),
            !(self.ir.nodes@[id.spec_index() as int].kind is Alternation),
            self.ir.nodes@[id.spec_index() as int].kind matches NodeKind::Repeat(r) ==> {
                &&& r.child.spec_index() == id.spec_index() - 1
                &&& cg_pcre2_syntax::subset::igopt_at(self.ir.nodes@, id.spec_index() as int) || {
                    &&& snode(self.cx, &self.ir.nodes@[r.child.spec_index() as int])
                    &&& char_kind(&self.ir.nodes@[r.child.spec_index() as int].kind)
                    &&& r.max != Some(0u32)
                }
            },
            !(self.ir.nodes@[id.spec_index() as int].kind is Repeat) && !(self.ir.nodes@[id.spec_index() as int].kind is Concat)
                && !(self.ir.nodes@[id.spec_index() as int].kind is Group) && !(self.ir.nodes@[id.spec_index() as int].kind is Capture)
                && !(self.ir.nodes@[id.spec_index() as int].kind is Assertion) ==> snode(self.cx, &self.ir.nodes@[id.spec_index() as int]),
            self.ir.nodes@[id.spec_index() as int].kind is Assertion ==> cg_pcre2_syntax::subset::ir_anc(&self.ir.nodes@[id.spec_index() as int]),
    {
        let nodes = self.ir.nodes@;
        let y = id.spec_index() as int;
        gwalk::lemma_gkind(nodes, y);
        if let NodeKind::Repeat(r) = nodes[y].kind {
            assert(cg_pcre2_syntax::subset::case_node(self.ir, y - 1));
        }
        assert(cg_pcre2_syntax::subset::case_node(self.ir, y));
    }

    /// A comparison on such a walk of the base with `next`, the item of
    /// token `nt`, gives up exactly when [`gwalk::gok`] (`ok`) says.
    proof fn lemma_gcompared(&self, old: &Self, r: Result<Step, CompileError>, gt: Option<Tok>, next: Item, nt: Tok, ok: bool)
        requires
            old.gpre(gt),
            sitem(next, nt),
            ok == apart(gt->Some_0, nt),
            ok == gwalk::gok(old.ir, &old.tree, gt->Some_0, old.base matches Some((_, g)) && g, spot(old.stack@.last().cursor)),
            match old.base {
                Some((b, _)) => sshape(b) && sshape(next) ==> {
                    &&& r is Ok
                    &&& (r matches Ok(Step::False)) == !sapart(b, next)
                },
                None => true,
            },
        ensures
            self.gpost(old, r, gt),
    {
        let b = old.base->Some_0.0;
        lemma_sapart(b, next, gt->Some_0, nt);
    }


    /// What [`Walker::prepare`] gives such a walk for the repeat `id`:
    /// none for one auto-possessification does not examine, else its
    /// base, the item of its item's token, and its greed; failing only for
    /// want of memory, its record of frames as it was.
    spec fn gprep(&self, old: &Self, id: NodeId, r: Result<Option<(Item<'a>, bool)>, CompileError>) -> bool {
        let nodes = old.ir.nodes@;
        let x = id.spec_index() as int;
        old.gm() && x < nodes.len() && nodes[x].kind is Repeat && !cg_pcre2_syntax::subset::igopt_at(nodes, x) && old.generation < u32::MAX ==> {
            &&& crate::compile::subset::heap_err(r)
            &&& self.seen == old.seen
            &&& r matches Ok(None) ==> !rep_cand(cg_pcre2_syntax::subset::inode_tok(nodes, x)) && self.generation == old.generation
            &&& r matches Ok(Some(b)) ==> {
                &&& rep_cand(cg_pcre2_syntax::subset::inode_tok(nodes, x))
                &&& sitem(b.0, gwalk::child_tok_of(nodes, x))
                &&& sdoll(b.0, gwalk::child_tok_of(nodes, x))
                &&& b.1 == (nodes[x].kind->Repeat_0.greed == Greed::Greedy)
                &&& self.generation == old.generation + 1
            }
        }
    }

    /// What [`Walker::possessable`] needs of the walker for a repeat `id`
    /// of an item of such a pattern: calls to spare for each of its slots.
    spec fn gppre(&self, id: NodeId) -> bool {
        &&& self.inv()
        &&& self.gm()
        &&& id.spec_index() < self.ir.nodes@.len()
        &&& self.ir.nodes@[id.spec_index() as int].kind is Repeat
        &&& !cg_pcre2_syntax::subset::igopt_at(self.ir.nodes@, id.spec_index() as int)
        &&& self.calls_left > 4 * self.ir.nodes@.len()
        &&& self.generation < u32::MAX
        &&& self.seen@.len() == 4 * self.ir.nodes@.len()
    }

    /// What [`Walker::possessable`] decides for such a repeat: whether
    /// auto-possessification chooses it ([`gdec`]), at the cost of at
    /// most one call a slot, failing only for want of memory.
    spec fn gppost(&self, old: &Self, r: Result<bool, CompileError>, id: NodeId) -> bool {
        &&& crate::compile::subset::heap_err(r)
        &&& r is Ok ==> {
            &&& r == Ok::<bool, CompileError>(gdec(old.ir, id.spec_index() as int))
            &&& self.calls_left >= old.calls_left - 4 * old.ir.nodes@.len()
            &&& self.generation <= old.generation + 1
            &&& self.seen@.len() == old.seen@.len()
        }
    }

    /// The walk's loop state for such a repeat ([`Gs`]): the walk's
    /// answer is [`gwalk`] from the repeat's end; every frame stands at a
    /// valid state whose walk passes if the answer is true; every state
    /// done passed its step; and each call spent stamped a slot.
    #[verifier::opaque]
    spec fn wg(&self, gs: Gs, done: Set<(Spot, bool)>) -> bool {
        let nodes = self.ir.nodes@;
        gs.on ==> {
            &&& self.gm()
            &&& self.generation == gs.g0 + 1
            &&& self.base matches Some((it, g)) && sitem(it, gs.bt) && sdoll(it, gs.bt) && g == gs.greedy
            &&& gs.goal == crate::compile::gseq::gwalk(gwalk::gel(nodes), gs.bt, gs.greedy, gwalk::gend(nodes, gs.id.spec_index() as int))
            &&& forall|i: int| 0 <= i < self.stack@.len() ==> gfine(nodes, gs, spot((#[trigger] self.stack@[i]).cursor))
            &&& forall|d: (Spot, bool)| #[trigger] done.contains(d) ==> gwalk::gvalid(nodes, d.0) && gwalk::gok(self.ir, &self.tree, gs.bt, gs.greedy, d.0)
            &&& self.calls_left as int + gcount(self.seen@, self.generation, self.seen@.len() as int) == gs.c0
            &&& self.seen@.len() == 4 * nodes.len()
            &&& gs.c0 > 4 * nodes.len()
        }
    }


    /// Such a walk set up for the repeat `id` ([`Walker::prepare`]): its
    /// one frame after the repeat, nothing done, no slot stamped yet.
    proof fn lemma_wg_init(&self, first: &Self, gs: Gs)
        requires
            first.gppre(gs.id),
            gs.on,
            self.ir == first.ir && self.tree == first.tree && self.cx == first.cx,
            self.base matches Some((it, g)) && sitem(it, gs.bt) && sdoll(it, gs.bt) && g == gs.greedy,
            self.stack@ == seq![Frame { cursor: Cursor::Leave(gs.id), entered: false, started: false }],
            self.generation == first.generation + 1,
            self.seen == first.seen,
            self.calls_left == first.calls_left,
            gs.c0 == first.calls_left,
            gs.g0 == first.generation,
            gs.goal == crate::compile::gseq::gwalk(
                gwalk::gel(self.ir.nodes@),
                gs.bt,
                gs.greedy,
                gwalk::gend(self.ir.nodes@, gs.id.spec_index() as int),
            ),
        ensures
            self.wg(gs, Set::empty()),
    {
        reveal(Walker::wg);
        reveal(seen_le);
        let nodes = self.ir.nodes@;
        gwalk::lemma_gdec(nodes, gs.id.spec_index() as int);
        assert(self.stack@[0] == Frame { cursor: Cursor::Leave(gs.id), entered: false, started: false });
        lemma_gcount_zero(self.seen@, self.generation, self.seen@.len() as int);
    }

    /// What [`Walker::wg`] says of the calls spent: at most one a slot.
    proof fn lemma_wg_calls(&self, gs: Gs, done: Set<(Spot, bool)>)
        requires
            self.wg(gs, done),
            gs.on,
        ensures
            self.calls_left >= gs.c0 - 4 * self.ir.nodes@.len(),
            self.generation == gs.g0 + 1,
            self.seen@.len() == 4 * self.ir.nodes@.len(),
            gs.goal == crate::compile::gseq::gwalk(
                gwalk::gel(self.ir.nodes@),
                gs.bt,
                gs.greedy,
                gwalk::gend(self.ir.nodes@, gs.id.spec_index() as int),
            ),
    {
        reveal(Walker::wg);
        lemma_gcount_bound(self.seen@, self.generation, self.seen@.len() as int);
    }

    /// [`Walker::wg`] with the top frame popped, the rest as it was.
    proof fn lemma_wg_pop(&self, w0: &Self, gs: Gs, done: Set<(Spot, bool)>)
        requires
            w0.wg(gs, done),
            w0.stack@.len() > 0,
            self.stack@ == w0.stack@.drop_last(),
            self.ir == w0.ir && self.tree == w0.tree && self.cx == w0.cx && self.base == w0.base,
            self.calls_left == w0.calls_left && self.seen == w0.seen && self.generation == w0.generation,
        ensures
            self.wg(gs, done),
    {
        reveal(Walker::wg);
        if gs.on {
            assert forall|i: int| 0 <= i < self.stack@.len() implies gfine(self.ir.nodes@, gs, spot((#[trigger] self.stack@[i]).cursor)) by {
                assert(self.stack@[i] == w0.stack@[i]);
            }
        }
    }

    /// The top frame of such a walk stands at a valid state, from which
    /// the walk passes if the answer is true.
    proof fn lemma_wg_top(&self, gs: Gs, done: Set<(Spot, bool)>)
        requires
            self.wg(gs, done),
            gs.on,
            self.stack@.len() > 0,
        ensures
            gfine(self.ir.nodes@, gs, spot(self.stack@.last().cursor)),
            self.gpre(Some(gs.bt)),
            self.seen@.len() == 4 * self.ir.nodes@.len(),
            gs.greedy == (self.base matches Some((_, g)) && g),
    {
        reveal(Walker::wg);
        assert(self.stack@.last() == self.stack@[self.stack@.len() - 1]);
    }

    /// Starting the top frame of such a walk: its state's slot stamped,
    /// one call spent, which leaves one at least.
    proof fn lemma_wg_start(&self, w0: &Self, gs: Gs, done: Set<(Spot, bool)>)
        requires
            w0.wg(gs, done),
            gs.on,
            w0.stack@.len() > 0,
            self.stack@.len() == w0.stack@.len(),
            forall|i: int| 0 <= i < self.stack@.len() ==> #[trigger] state(self.stack@[i]) == state(w0.stack@[i]),
            self.ir == w0.ir && self.tree == w0.tree && self.cx == w0.cx && self.base == w0.base,
            self.generation == w0.generation,
            self.seen@ == w0.seen@.update(slot(spot(w0.stack@.last().cursor), w0.stack@.last().entered), w0.generation),
            w0.seen@[slot(spot(w0.stack@.last().cursor), w0.stack@.last().entered)] != w0.generation,
            self.calls_left == (if w0.calls_left > 0 { w0.calls_left - 1 } else { 0 }),
        ensures
            self.wg(gs, done),
            self.calls_left > 0,
    {
        reveal(Walker::wg);
        let nodes = self.ir.nodes@;
        let k = slot(spot(w0.stack@.last().cursor), w0.stack@.last().entered);
        assert(w0.stack@.last() == w0.stack@[w0.stack@.len() - 1]);
        assert(0 <= k < w0.seen@.len());
        lemma_gcount_set(w0.seen@, w0.generation, k, w0.seen@.len() as int);
        lemma_gcount_bound(self.seen@, self.generation, self.seen@.len() as int);
        assert forall|i: int| 0 <= i < self.stack@.len() implies gfine(nodes, gs, spot((#[trigger] self.stack@[i]).cursor)) by {
            assert(state(self.stack@[i]) == state(w0.stack@[i]));
            assert(gfine(nodes, gs, spot(w0.stack@[i].cursor)));
        }
    }

    /// A step of such a walk that went on: the states it went on to,
    /// held by the new frames, are valid and pass if the answer is true;
    /// the state it left passed and is done.
    proof fn lemma_wg_go(&self, w1: &Self, gs: Gs, done: Set<(Spot, bool)>, r: Result<Step, CompileError>)
        requires
            w1.wg(gs, done),
            gs.on,
            w1.stack@.len() > 0,
            r matches Ok(Step::Go),
            self.gpost(w1, r, Some(gs.bt)),
            result_ok(w1, self.stack@, r, w1.top_next()),
            self.same(w1),
        ensures
            self.wg(gs, done.insert(state(w1.stack@.last()))),
    {
        reveal(Walker::wg);
        let nodes = self.ir.nodes@;
        let s0 = w1.stack@;
        let n = s0.len() as int;
        let top = state(s0.last());
        assert(s0.last() == s0[n - 1]);
        assert(gfine(nodes, gs, top.0));
        gwalk::lemma_gstep(self.ir, &self.tree, gs.bt, gs.greedy, top.0, top.1);
        let ts = match w1.top_next() {
            Next::Compare(_, _, s, e) => seq![(s, e)],
            Next::To(ts) => ts,
            Next::Stop => Seq::empty(),
        };
        assert(extends(s0, self.stack@, ts));
        assert forall|i: int| 0 <= i < self.stack@.len() implies gfine(nodes, gs, spot((#[trigger] self.stack@[i]).cursor)) by {
            if i < n - 1 {
                assert(self.stack@[i] == s0[i]);
                assert(gfine(nodes, gs, spot(s0[i].cursor)));
            } else {
                let v = state(self.stack@[i]);
                assert(ts.contains(v));
                assert(succ(self.ir, &self.tree, top, v));
            }
        }
        let d2 = done.insert(top);
        assert forall|d: (Spot, bool)| #[trigger] d2.contains(d) implies gwalk::gvalid(nodes, d.0) && gwalk::gok(self.ir, &self.tree, gs.bt, gs.greedy, d.0) by {
            if d != top {
                assert(done.contains(d));
            }
        }
    }

    /// A step of such a walk that passed and popped its frame.
    proof fn lemma_wg_true(&self, w1: &Self, gs: Gs, done: Set<(Spot, bool)>, r: Result<Step, CompileError>)
        requires
            w1.wg(gs, done),
            gs.on,
            w1.stack@.len() > 0,
            r matches Ok(Step::True),
            self.gpost(w1, r, Some(gs.bt)),
            self.stack@ == w1.stack@.drop_last(),
            self.same(w1),
        ensures
            self.wg(gs, done.insert(state(w1.stack@.last()))),
    {
        reveal(Walker::wg);
        let nodes = self.ir.nodes@;
        let s0 = w1.stack@;
        let top = state(s0.last());
        assert(s0.last() == s0[s0.len() - 1]);
        assert(gfine(nodes, gs, top.0));
        assert forall|i: int| 0 <= i < self.stack@.len() implies gfine(nodes, gs, spot((#[trigger] self.stack@[i]).cursor)) by {
            assert(self.stack@[i] == s0[i]);
        }
        let d2 = done.insert(top);
        assert forall|d: (Spot, bool)| #[trigger] d2.contains(d) implies gwalk::gvalid(nodes, d.0) && gwalk::gok(self.ir, &self.tree, gs.bt, gs.greedy, d.0) by {
            if d != top {
                assert(done.contains(d));
            }
        }
    }

    /// A step of such a walk that gave up: the answer is false.
    proof fn lemma_wg_false(&self, w1: &Self, gs: Gs, done: Set<(Spot, bool)>, r: Result<Step, CompileError>)
        requires
            w1.wg(gs, done),
            gs.on,
            w1.stack@.len() > 0,
            r matches Ok(Step::False),
            self.gpost(w1, r, Some(gs.bt)),
        ensures
            !gs.goal,
    {
        reveal(Walker::wg);
        let s0 = w1.stack@;
        let top = state(s0.last());
        assert(s0.last() == s0[s0.len() - 1]);
        assert(gfine(w1.ir.nodes@, gs, top.0));
        gwalk::lemma_gstep(w1.ir, &w1.tree, gs.bt, gs.greedy, top.0, top.1);
    }

    /// Such a walk with no frame left: every state done, and closed under
    /// the walk's steps, so the answer is true.
    proof fn lemma_wg_end(&self, gs: Gs, base: (Item<'a>, bool), done: Set<(Spot, bool)>, from: (Spot, bool))
        requires
            self.wg(gs, done),
            gs.on,
            self.wloop(base, done, from),
            self.stack@.len() == 0,
            from == (Spot::Leave(gs.id.spec_index() as int), false),
        ensures
            gs.goal,
    {
        reveal(Walker::wg);
        assert(self.stack@ =~= Seq::<Frame>::empty());
        assert(done.contains(from));
        gwalk::lemma_gdone(self.ir, &self.tree, self.cx.width, base.0, gs.bt, gs.greedy, done, from);
    }
}

/// Piece `i` of a sequence's `Concat` is in the tree as the root's member
/// `i`: the root is its parent, and its next is member `i + 1`.
proof fn lemma_flat_links(t: &Tree, ir: &Ir, i: int)
    requires
        ir.wf(),
        ir.nodes@.len() < usize::MAX,
        t.inv(ir),
        ir_is_rseq(ir),
        t.reachable@[ir.root.spec_index() as int],
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        0 <= i < ir.nodes@[ir.root.spec_index() as int].kind->Concat_0@.len(),
    ensures
        ({
            let items = ir.nodes@[ir.root.spec_index() as int].kind->Concat_0@;
            let x = items[i].spec_index() as int;
            &&& t.parent@[x] == ir.root.spec_index()
            &&& t.next@[x] == if i + 1 < items.len() { Some(items[i + 1]) } else { None::<NodeId> }
            &&& t.parent@[ir.root.spec_index() as int] == usize::MAX
        }),
{
    let r = ir.root.spec_index() as int;
    let items = ir.nodes@[r].kind->Concat_0@;
    let x = items[i].spec_index() as int;
    assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, r));
    assert(kids(&ir.nodes@[r].kind)[i] == items[i]);
    assert(t.parent@[x] == r);
    assert(t.pos@[x] == i);
    assert(t.parent@[x] != usize::MAX);
    assert(t.parent@[x] as int == r);
    assert(links_ok(t.parent@, t.next@, t.reachable@, t.pos@, ir, 0));
    assert(linked(t.pos@, t.next@, items, x));
    if t.parent@[r] != usize::MAX {
        assert(r < t.parent@[r] < ir.nodes@.len());
    }
}

/// The root of a sequence has no parent in the tree.
proof fn lemma_flat_root(t: &Tree, ir: &Ir)
    requires
        ir.wf(),
        t.inv(ir),
    ensures
        t.parent@[ir.root.spec_index() as int] == usize::MAX,
{
    let r = ir.root.spec_index() as int;
    if t.parent@[r] != usize::MAX {
        assert(r < t.parent@[r] < ir.nodes@.len());
    }
}

/// Upstream's re-walks (#2264). A frame dropped as seen starts where an
/// earlier frame of the walk started; upstream's unmemoised
/// `compare_opcodes()` walks it again and spends on it what the earlier
/// frame's walk spent, its own re-walks included. `extra` adds those
/// calls up, so that upstream's budget is spent when this walk's calls
/// and `extra` reach [`CALL_LIMIT`]. Every count saturates; a cost not
/// known (a frame still on the stack, or one whose record did not fit)
/// counts as nothing, so `extra` never exceeds upstream's re-walks.
struct Rewalk {
    /// The calls upstream spends again that this walk does not.
    extra: u32,
    /// The calls this walk started and `extra`.
    clock: u32,
    /// `seen`'s slots.
    slots: usize,
    /// By `seen`'s slot: what the first walk from that state took on the
    /// clock, once its frame passed; 0 until then. Empty until a frame
    /// above the bottom of a walk's stack starts (#2277).
    cost: Vec<u32>,
    /// The started frames above the bottom of the stack: their depth,
    /// slot and clock at their start.
    open: Vec<(usize, usize, u32)>,
}

/// `seen`'s slot of a frame starting at `cursor` (`Walker::seen_before`).
fn rewalk_slot(cursor: Cursor, entered: bool) -> Option<usize> {
    let slot = match cursor {
        Cursor::Enter(id) => id.index().checked_mul(4),
        Cursor::Leave(id) => match id.index().checked_mul(4) {
            Some(i) => i.checked_add(2),
            None => None,
        },
        Cursor::Done(_) => return None,
    };
    match slot {
        Some(i) => i.checked_add(if entered { 1 } else { 0 }),
        None => None,
    }
}

impl Rewalk {
    /// A record for `slots` states. Its table comes with the first frame
    /// that can pass before its walk ends ([`Rewalk::started`]).
    fn new(slots: usize) -> (r: Rewalk)
        ensures
            r.extra == 0,
    {
        Rewalk { extra: 0, clock: 0, slots, cost: Vec::new(), open: Vec::new() }
    }

    /// A walk of a repeat begins: no frame of it has started.
    fn reset(&mut self)
        ensures
            final(self).extra == old(self).extra,
    {
        self.open.clear();
    }

    /// A frame at `depth` of the stack started at `slot`, spending a call.
    /// The bottom frame (`depth` 0) is on the stack until its walk ends,
    /// and a later walk starts its slot again before it can drop a frame
    /// there as seen, so its cost is never read: it is not recorded, and
    /// a walk that never goes above it (a sequence's) needs no table.
    /// Fails only when the table does not fit.
    fn started(&mut self, depth: usize, slot: Option<usize>) -> (r: Result<(), CompileError>)
        ensures
            final(self).extra == old(self).extra,
            r matches Err(e) ==> e.code == crate::codes::ERROR_HEAP_FAILED,
    {
        let at = self.clock;
        self.clock = self.clock.saturating_add(1);
        if let Some(i) = slot {
            if depth > 0 && self.cost.is_empty() {
                self.cost = filled(self.slots, 0u32)?;
            }
            if i < self.cost.len() {
                self.cost.set(i, 0);
                if depth > 0 {
                    let _ = try_push(&mut self.open, (depth, i, at));
                }
            }
        }
        Ok(())
    }

    /// A frame was dropped as seen at `slot`: upstream walks it again.
    fn seen(&mut self, slot: Option<usize>) {
        if let Some(i) = slot {
            if i < self.cost.len() {
                let c = self.cost[i];
                self.extra = self.extra.saturating_add(c);
                self.clock = self.clock.saturating_add(c);
            }
        }
    }

    /// The stack is `depth` frames deep: every started frame above it
    /// passed, and its first walk's cost is recorded.
    fn close(&mut self, depth: usize)
        ensures
            final(self).extra == old(self).extra,
    {
        while !self.open.is_empty()
            invariant
                self.extra == old(self).extra,
            decreases self.open.len(),
        {
            let n = self.open.len();
            let (d, i, at) = self.open[n - 1];
            if d < depth {
                break;
            }
            self.open.pop();
            if i < self.cost.len() {
                self.cost.set(i, self.clock.saturating_sub(at));
            }
        }
    }
}

struct Walker<'a, 'c> {
    cx: &'c Cx<'a>,
    ir: &'a Ir,
    tree: Tree,
    /// Calls left of upstream's `rec_limit`.
    calls_left: u32,
    /// For each node, whether it always matches a character, as upstream's
    /// compiler decides it ([`consumes`]).
    consumes: Vec<bool>,
    /// The repeat being examined: its item and whether it is greedy.
    base: Option<(Item<'a>, bool)>,
    /// Frames started for the current repeat, by cursor and `entered`
    /// (stamped with `generation`): a frame that starts where another
    /// started gives the same answer, so it is not run again. This is what
    /// ends the walk around a repeated group's copies.
    seen: Vec<u32>,
    generation: u32,
    stack: Vec<Frame>,
    /// `scripts_disjoint`'s answers for the current repeat.
    scripts: ScriptMemo,
}

impl<'a, 'c> Walker<'a, 'c> {
    /// The arena is well formed, the tree agrees with it, every frame
    /// stands in it, and no frame is recorded past the current repeat.
    spec fn inv(&self) -> bool {
        &&& self.ir.wf()
        &&& self.tree.inv(self.ir)
        &&& forall|i: int|
            0 <= i < self.stack@.len() ==> placed(&self.tree, self.ir, (#[trigger] self.stack@[i]).cursor)
        &&& self.cx.ir == self.ir
        &&& seen_le(self.seen@, self.generation)
        &&& self.scripts.wf()
    }

    /// The base was compared with node `m`'s item and passed.
    spec fn cleared(&self, m: int) -> bool {
        match self.base {
            Some((b, _)) => cleared(self.ir, self.cx.width, b, m),
            None => false,
        }
    }

    /// What the walk does from the top frame.
    spec fn top_next(&self) -> Next {
        let f = self.stack@.last();
        next(self.ir, &self.tree, spot(f.cursor), f.entered)
    }

    /// The weight of the stack.
    spec fn load(&self) -> nat {
        load(&self.tree, self.ir, self.stack@, base(self.ir))
    }

    /// The cost of the top frame's cursor.
    spec fn top_cost(&self) -> nat {
        cost(&self.tree, self.ir, self.stack@.last().cursor)
    }

    /// What a step keeps: the arena and tree, the calls left, the repeat,
    /// the context and the record of frames started.
    spec fn same(&self, old: &Self) -> bool {
        &&& self.ir == old.ir
        &&& self.tree == old.tree
        &&& self.calls_left == old.calls_left
        &&& self.base == old.base
        &&& self.cx == old.cx
        &&& self.seen == old.seen
        &&& self.generation == old.generation
    }

    /// The outcome of a step: the invariant and what [`Walker::same`]
    /// keeps; `Go` lowers the weight by at least `m`, `True` leaves the
    /// stack alone.
    spec fn moved(&self, old: &Self, r: Result<Step, CompileError>, m: nat) -> bool {
        &&& self.inv()
        &&& self.same(old)
        &&& (r matches Ok(Step::Go) ==> self.load() + m <= old.load())
        &&& (r matches Ok(Step::True) ==> self.stack@ == old.stack@)
    }

    /// The top frame is started and stands in the arena.
    spec fn ready(&self) -> bool {
        &&& self.inv()
        &&& self.stack@.len() > 0
        &&& self.stack@.last().started
    }

    /// A step from `old` that passed: the top frame's state is done, and
    /// every state it goes on to is held by a frame.
    proof fn lemma_took(
        &self,
        old: &Self,
        r: Result<Step, CompileError>,
        done: Set<(Spot, bool)>,
        b: Item,
        width: Width,
    )
        requires
            old.ready(),
            self.moved(old, r, 1),
            result_ok(old, self.stack@, r, old.top_next()),
            r matches Ok(Step::Go) || r matches Ok(Step::True),
            old.base matches Some((bb, _)) && bb == b,
            width == old.cx.width,
            forall|d: (Spot, bool)| #[trigger]
                done.contains(d) ==> ok_from(old.ir, &old.tree, width, b, d, done, old.stack@),
            forall|s: Spot, e: bool| #[trigger]
                stamped(old.seen@, old.generation, s, e) ==> done.contains((s, e)) || started_at(old.stack@, (s, e)),
        ensures
            ({
                let d2 = done.insert(state(old.stack@.last()));
                &&& forall|v: (Spot, bool)| known(done, old.stack@, v) ==> known(d2, self.stack@, v)
                &&& forall|d: (Spot, bool)| #[trigger]
                    d2.contains(d) ==> ok_from(self.ir, &self.tree, width, b, d, d2, self.stack@)
                &&& forall|s: Spot, e: bool| #[trigger]
                    stamped(self.seen@, self.generation, s, e) ==> d2.contains((s, e)) || started_at(self.stack@, (s, e))
            }),
    {
        let s0 = old.stack@;
        let s1 = self.stack@;
        let n = s0.len() as int;
        let t = state(s0.last());
        let d2 = done.insert(t);
        if r matches Ok(Step::Go) {
            let ts = match old.top_next() {
                Next::Compare(_, _, s, e) => seq![(s, e)],
                Next::To(ts) => ts,
                Next::Stop => Seq::empty(),
            };
            assert(extends(s0, s1, ts));
            assert forall|v: (Spot, bool)| known(done, s0, v) implies known(d2, s1, v) by {
                if !done.contains(v) {
                    let i = choose|i: int| 0 <= i < s0.len() && #[trigger] state(s0[i]) == v;
                    if i < n - 1 {
                        assert(s1[i] == s0[i]);
                    }
                }
            }
            lemma_all_mono(self.ir, &self.tree, width, b, done, s0, d2, s1);
            assert(ok_from(self.ir, &self.tree, width, b, t, d2, s1)) by {
                match old.top_next() {
                    Next::Compare(m, empty, s, e) => {
                        if empty {
                            assert(ts[0] == (s, e));
                            assert(held(s1, n - 1, ts[0]));
                            let i = choose|i: int| n - 1 <= i < s1.len() && #[trigger] state(s1[i]) == ts[0];
                            assert(state(s1[i]) == (s, e));
                        }
                    },
                    Next::To(ts) => {
                        assert forall|j: int| 0 <= j < ts.len() implies known(d2, s1, #[trigger] ts[j]) by {
                            assert(held(s1, n - 1, ts[j]));
                            let i = choose|i: int| n - 1 <= i < s1.len() && #[trigger] state(s1[i]) == ts[j];
                        }
                    },
                    Next::Stop => {},
                }
            }
            assert forall|s: Spot, e: bool| #[trigger] stamped(self.seen@, self.generation, s, e) implies d2.contains((s, e)) || started_at(
                s1,
                (s, e),
            ) by {
                assert(stamped(old.seen@, old.generation, s, e));
                if !done.contains((s, e)) {
                    let i = choose|i: int| 0 <= i < s0.len() && s0[i].started && #[trigger] state(s0[i]) == (s, e);
                    if i < n - 1 {
                        assert(s1[i] == s0[i]);
                    }
                }
            }
        } else {
            assert(s1 == s0);
            lemma_all_mono(self.ir, &self.tree, width, b, done, s0, d2, s1);
            assert(ok_from(self.ir, &self.tree, width, b, t, d2, s1));
            assert forall|s: Spot, e: bool| #[trigger] stamped(self.seen@, self.generation, s, e) implies d2.contains((s, e)) || started_at(
                s1,
                (s, e),
            ) by {
                assert(stamped(old.seen@, old.generation, s, e));
            }
        }
    }

    /// The repeat `id` is piece `t` of the sequence the walker's pattern
    /// is, with calls to spare.
    #[verifier::opaque]
    spec fn ppre(&self, id: NodeId, t: int) -> bool {
        &&& self.inv()
        &&& self.flat()
        &&& at_piece(self.ir, id.spec_index() as int, t)
        &&& self.calls_left >= 2
        &&& self.generation < u32::MAX
    }

    /// What [`Walker::possessable`] decides for piece `t` of a sequence:
    /// whether auto-possessification chooses it ([`chosen_at`]), at the
    /// cost of a call and a generation for a repeat it examines, failing
    /// only for want of memory.
    #[verifier::opaque]
    spec fn ppost(&self, old: &Self, r: Result<bool, CompileError>, t: int) -> bool {
        let ts = ir_rseq_toks(old.ir);
        let k: int = if rep_cand(ts[t]) { 1 } else { 0 };
        &&& crate::compile::subset::heap_err(r)
        &&& (r is Ok ==> r == Ok::<bool, CompileError>(chosen_at(ts, t)) && self.calls_left == old.calls_left - k
            && self.generation == old.generation + k)
    }

    /// Where a sequence's walk of the repeat `id` is, from `first` (the
    /// walker before it): its frame not started yet; standing before piece
    /// `fi`, the answer still `goal`; or done, the answer true.
    #[verifier::opaque]
    spec fn pstate(&self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool) -> bool {
        &&& self.generation == g0 + 1
        &&& {
            ||| (self.stack@ == seq![Frame { cursor: Cursor::Leave(id), entered: false, started: false }] && done
                == Set::<(Spot, bool)>::empty() && self.calls_left == c0)
            ||| (self.fready(fi, bt) && self.fwalk(fi, bt) == goal && self.calls_left == c0 - 1)
            ||| (self.stack@.len() == 0 && goal && self.calls_left == c0 - 1)
        }
    }

    /// What the walk of the repeat `id`, piece `t` of a sequence, keeps: its
    /// base is the item of token `bt`, and `goal` is the walk's answer.
    spec fn pkeep(&self, id: NodeId, t: int, bt: Tok, goal: bool) -> bool {
        pkeep_of(self.ir, self.cx.width, &self.tree, self.base, id, t, bt, goal)
    }

    /// [`Walker::ppre`] places the repeat in the arena.
    proof fn lemma_ppre_in(&self, id: NodeId, t: int)
        requires
            self.ppre(id, t),
        ensures
            id.spec_index() < self.ir.nodes@.len(),
    {
        reveal(Walker::ppre);
        reveal(flat_of);
        Self::lemma_piece_tok(self.ir, id.spec_index() as int, t);
    }

    proof fn lemma_pstate_cases(&self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool)
        requires
            self.pstate(c0, g0, id, done, fi, bt, goal),
        ensures
            self.generation == g0 + 1,
            self.stack@.len() == 0 ==> goal && self.calls_left == c0 - 1,
            self.stack@.len() > 0 && !self.stack@.last().started ==> self.stack@ == seq![
                Frame { cursor: Cursor::Leave(id), entered: false, started: false },
            ] && done == Set::<(Spot, bool)>::empty() && self.calls_left == c0,
            self.stack@.len() > 0 && self.stack@.last().started ==> self.fready(fi, bt) && self.fwalk(fi, bt) == goal
                && self.calls_left == c0 - 1,
    {
        reveal(Walker::pstate);
        reveal(Walker::fready);
        if self.stack@.len() == 1 {
            assert(self.stack@.last() == self.stack@[0]);
        }
    }

    /// A sequence's walk with no frame left is done, its answer true.
    proof fn lemma_pend(&self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool)
        requires
            self.pstate(c0, g0, id, done, fi, bt, goal),
        ensures
            self.stack@.len() == 0 ==> goal && self.calls_left == c0 - 1,
            self.generation == g0 + 1,
    {
        reveal(Walker::pstate);
        reveal(Walker::fready);
    }

    /// A sequence's walk whose frame has not started is at its start.
    proof fn lemma_punstarted(&self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool)
        requires
            self.pstate(c0, g0, id, done, fi, bt, goal),
        ensures
            self.stack@.len() > 0 && !self.stack@.last().started ==> self.stack@ == seq![
                Frame { cursor: Cursor::Leave(id), entered: false, started: false },
            ] && done == Set::<(Spot, bool)>::empty() && self.calls_left == c0,
            self.generation == g0 + 1,
    {
        reveal(Walker::pstate);
        reveal(Walker::fready);
        if self.stack@.len() == 1 {
            assert(self.stack@.last() == self.stack@[0]);
        }
    }

    /// [`Walker::pstate`] depends on the stack's view, not its `Vec`.
    proof fn lemma_pstate_same(&self, w0: &Self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool)
        requires
            w0.pstate(c0, g0, id, done, fi, bt, goal),
            self.same(w0),
            self.stack@ == w0.stack@,
            self.scripts == w0.scripts,
        ensures
            self.pstate(c0, g0, id, done, fi, bt, goal),
    {
        reveal(Walker::pstate);
        reveal(Walker::fready);
        reveal(Walker::fwalk);
    }

    /// Piece `t` of a sequence is node `x` and its token.
    proof fn lemma_piece_tok(ir: &Ir, x: int, t: int)
        requires
            ir.wf(),
            ir_is_rseq(ir),
            at_piece(ir, x, t),
        ensures
            0 <= t < ir_rseq_toks(ir).len(),
            ir_rseq_toks(ir)[t] == node_tok(ir, x),
            ir_piece_at(ir, x),
            0 <= x < ir.nodes@.len(),
    {
        let r = ir.root.spec_index() as int;
        if let NodeKind::Concat(items) = &ir.nodes@[r].kind {
            assert(items@[t].spec_index() == x);
            assert(ir_piece_at(ir, items@[t].spec_index() as int));
        }
    }

    /// The walk of the repeat `id`, piece `t`, starts: its frame is
    /// before piece `t + 1`, the answer the walk's from there.
    proof fn lemma_pstarted(&self, c0: int, g0: int, id: NodeId, t: int, bt: Tok, goal: bool)
        requires
            self.stack@ == seq![Frame { cursor: Cursor::Leave(id), entered: false, started: true }],
            self.calls_left == c0 - 1,
            self.generation == g0 + 1,
            self.pkeep(id, t, bt, goal),
        ensures
            self.pstate(c0, g0, id, Set::empty(), t + 1, bt, goal),
    {
        reveal(pkeep_of);
        reveal(walk_goal);
        reveal(flat_of);
        reveal(Walker::pstate);
        let r = self.ir.root.spec_index() as int;
        if let NodeKind::Concat(items) = &self.ir.nodes@[r].kind {
            NodeId::lemma_index(items@[t], id.spec_index() as usize);
            NodeId::lemma_index(id, id.spec_index() as usize);
        } else {
            NodeId::lemma_index(self.ir.root, id.spec_index() as usize);
            NodeId::lemma_index(id, id.spec_index() as usize);
        }
        reveal(Walker::fready);
        reveal(Walker::fwalk);
    }

    /// A step of a sequence's walk keeps [`Walker::pstate`], or ends the
    /// walk with its answer: `fi2` is where it stands after.
    proof fn lemma_pstep(
        &self,
        w1: &Self,
        c0: int,
        g0: int,
        id: NodeId,
        done: Set<(Spot, bool)>,
        fi: int,
        bt: Tok,
        goal: bool,
        r: Result<Step, CompileError>,
    )
        requires
            w1.pstate(c0, g0, id, done, fi, bt, goal),
            w1.stack@.len() > 0 && w1.stack@.last().started,
            w1.fpre(Some((fi, bt))) ==> self.fpost(w1, r, Some((fi, bt))),
            self.calls_left == w1.calls_left && self.generation == w1.generation,
        ensures
            r is Ok,
            r matches Ok(Step::False) ==> !goal,
            r matches Ok(Step::True) ==> goal && self.stack@ == w1.stack@ && self.stack@.len() == 1,
            self.calls_left == c0 - 1,
            self.generation == g0 + 1,
    {
        reveal(Walker::pstate);
        reveal(Walker::fready);
        reveal(Walker::fpre);
        reveal(Walker::fpost);
        reveal(Walker::fstep);
        if r matches Ok(Step::True) {
            reveal(Walker::fready);
        }
    }

    /// A step of a sequence's walk that goes on keeps [`Walker::pstate`]:
    /// `fi2` is where it stands after.
    proof fn lemma_pgo(
        &self,
        w1: &Self,
        c0: int,
        g0: int,
        id: NodeId,
        done: Set<(Spot, bool)>,
        done2: Set<(Spot, bool)>,
        fi: int,
        bt: Tok,
        goal: bool,
        r: Result<Step, CompileError>,
    ) -> (fi2: int)
        requires
            w1.pstate(c0, g0, id, done, fi, bt, goal),
            w1.stack@.len() > 0 && w1.stack@.last().started,
            w1.fpre(Some((fi, bt))) ==> self.fpost(w1, r, Some((fi, bt))),
            self.calls_left == w1.calls_left && self.generation == w1.generation,
            r matches Ok(Step::Go),
        ensures
            self.pstate(c0, g0, id, done2, fi2, bt, goal),
    {
        reveal(Walker::fready);
        reveal(Walker::fpre);
        reveal(Walker::fpost);
        reveal(Walker::fstep);
        reveal(Walker::pstate);
        if self.fready(fi, bt) && self.fwalk(fi, bt) == goal {
            fi
        } else {
            fi + 1
        }
    }

    /// A sequence's walk whose frame passed: done, the answer true.
    proof fn lemma_pdone(&self, c0: int, g0: int, id: NodeId, done: Set<(Spot, bool)>, fi: int, bt: Tok, goal: bool)
        requires
            self.stack@.len() == 0,
            goal,
            self.calls_left == c0 - 1,
            self.generation == g0 + 1,
        ensures
            self.pstate(c0, g0, id, done, fi, bt, goal),
    {
        reveal(Walker::pstate);
    }

    /// [`candidate`] on piece `t` of a sequence, node `x`: none for a
    /// piece auto-possessification does not examine, which it does not
    /// choose; else the item of the repeated item's token, and what
    /// follows decides ([`chosen_at`]).
    proof fn lemma_pcand(&self, id: NodeId, t: int, node: &Node, out: Option<(Item, bool)>)
        requires
            self.ppre(id, t),
            *node == self.ir.nodes@[id.spec_index() as int],
            cand_post(self.cx, node, out),
        ensures
            match out {
                Some((it, g)) => sitem(it, child_tok(self.ir, id.spec_index() as int)) && pres(
                    self.ir,
                    t,
                    true,
                    walk_goal(self.ir, child_tok(self.ir, id.spec_index() as int), g, t),
                ),
                None => pres(self.ir, t, false, false),
            },
            self.inv(),
            self.flat(),
            at_piece(self.ir, id.spec_index() as int, t),
            self.calls_left >= 2,
            self.generation < u32::MAX,
    {
        reveal(Walker::ppre);
        reveal(flat_of);
        let x = id.spec_index() as int;
        Self::lemma_piece_tok(self.ir, x, t);
        reveal(pres);
        reveal(walk_goal);
        reveal(child_tok);
        if node.kind is Repeat {
            assert(ir_rep_at(self.ir, x));
            assert(cg_pcre2_syntax::subset::case_node(self.ir, x - 1));
            if let Some((it, g)) = out {
                let child = self.ir.nodes@[x - 1];
                lemma_sitem_rep(it, tok_of(child.kind), child.options.compile);
            }
        }
    }

    /// [`Walker::ppre`] from its parts.
    proof fn lemma_mk_ppre(&self, id: NodeId, t: int)
        requires
            self.inv(),
            self.flat(),
            at_piece(self.ir, id.spec_index() as int, t),
            self.calls_left >= 2,
            self.generation < u32::MAX,
        ensures
            self.ppre(id, t),
    {
        reveal(Walker::ppre);
    }

    /// What [`Walker::ppost`] says.
    proof fn lemma_ppost_facts(&self, old: &Self, r: Result<bool, CompileError>, t: int)
        requires
            self.ppost(old, r, t),
        ensures
            crate::compile::subset::heap_err(r),
            r is Ok ==> r == Ok::<bool, CompileError>(chosen_at(ir_rseq_toks(old.ir), t)) && self.calls_left
                == old.calls_left - (if rep_cand(ir_rseq_toks(old.ir)[t]) { 1int } else { 0int }) && self.generation
                == old.generation + (if rep_cand(ir_rseq_toks(old.ir)[t]) { 1int } else { 0int }),
    {
        reveal(Walker::ppost);
    }

    /// [`Walker::ppost`] from what the walk found.
    proof fn lemma_ppost(&self, first: &Self, t: int, r: Result<bool, CompileError>, cand: bool, goal: bool)
        requires
            pres(first.ir, t, cand, goal),
            crate::compile::subset::heap_err(r),
            r is Ok ==> r == Ok::<bool, CompileError>(cand && goal) && self.calls_left == first.calls_left - (if cand { 1int } else { 0int })
                && self.generation == first.generation + (if cand { 1int } else { 0int }),
        ensures
            self.ppost(first, r, t),
    {
        reveal(Walker::ppost);
        reveal(pres);
    }

    /// The walk of the repeat `id`, piece `t`, before its frame starts.
    proof fn lemma_pinit(&self, c0: int, g0: int, id: NodeId, t: int, bt: Tok, goal: bool)
        requires
            self.stack@ == seq![Frame { cursor: Cursor::Leave(id), entered: false, started: false }],
            self.calls_left == c0,
            self.generation == g0 + 1,
            self.flat(),
            at_piece(self.ir, id.spec_index() as int, t),
            self.base matches Some((it, g)) && sitem(it, bt) && goal == walk_goal(self.ir, bt, g, t),
        ensures
            self.pstate(c0, g0, id, Set::empty(), t + 1, bt, goal),
            self.pkeep(id, t, bt, goal),
    {
        reveal(Walker::pstate);
        reveal(pkeep_of);
    }

    /// A sequence's walk cannot find its first frame's state stamped: no
    /// state is done, and no frame has started.
    proof fn lemma_pfresh(w0: &Self, done: Set<(Spot, bool)>, t: (Spot, bool), id: NodeId)
        requires
            w0.stack@ == seq![Frame { cursor: Cursor::Leave(id), entered: false, started: false }],
            done == Set::<(Spot, bool)>::empty(),
            forall|s: Spot, e: bool| #[trigger]
                stamped(w0.seen@, w0.generation, s, e) ==> done.contains((s, e)) || started_at(w0.stack@, (s, e)),
            stamped(w0.seen@, w0.generation, t.0, t.1),
        ensures
            false,
    {
        assert(done.contains((t.0, t.1)) || started_at(w0.stack@, (t.0, t.1)));
    }

    /// PW5: its rounds, at most [`walker_bound`]: one per entry of its
    /// `seen` table and [`consumes`]'s.
    fn new(cx: &'c Cx<'a>, tree: Tree, Tracked(s): Tracked<&mut cg_pcre2_syntax::sort::Steps>) -> (r: Result<
        Walker<'a, 'c>,
        CompileError,
    >)
        requires
            cx.ir.wf(),
            tree.inv(cx.ir),
        ensures
            final(s).n <= old(s).n + walker_bound(cx.ir),
            r is Ok ==> final(s).n >= old(s).n + 6 * cx.ir.nodes@.len(),
            r matches Ok(w) ==> w.inv() && w.ir == cx.ir,
            r matches Ok(w) ==> w.tree == tree && w.cx == cx && w.calls_left == CALL_LIMIT && w.generation == 0,
            r matches Ok(w) ==> w.seen@.len() == 4 * cx.ir.nodes@.len(),
            cx.ir.nodes@.len() < 0x4000_0000 ==> crate::compile::subset::heap_err(r),
    {
        let ir = cx.ir;
        // PW5: the `seen` table, charged before it is reserved.
        proof {
            s.n = s.n + 4 * ir.nodes@.len();
        }
        let slots = ir.nodes.len().checked_mul(4).ok_or_else(internal)?;
        let seen = filled(slots, 0u32)?;
        proof {
            reveal(seen_le);
        }
        Ok(Walker {
            cx,
            ir,
            tree,
            calls_left: CALL_LIMIT,
            consumes: consumes(ir, Tracked(s))?,
            base: None,
            seen,
            generation: 0,
            stack: Vec::new(),
            scripts: ScriptMemo::new()?,
        })
    }

    fn node(&self, id: NodeId) -> (r: Result<&'a Node, CompileError>)
        ensures
            r matches Ok(n) ==> id.spec_index() < self.ir.nodes@.len() && *n == self.ir.nodes@[id.spec_index() as int],
            id.spec_index() < self.ir.nodes@.len() ==> r is Ok,
    {
        self.ir.get(id).ok_or_else(internal)
    }

    /// What [`Walker::prepare`] gives a sequence's walk of the repeat `id`,
    /// piece `t` (`ft`): none for a repeat it does not examine, else its
    /// base and the walk's first state; failing only for want of memory.
    spec fn pprep(&self, old: &Self, id: NodeId, ft: Option<int>, r: Result<Option<(Item<'a>, bool)>, CompileError>) -> bool {
        match ft {
            Some(t) => old.ppre(id, t) ==> {
                &&& crate::compile::subset::heap_err(r)
                &&& old.calls_left >= 2
                &&& match r {
                    Ok(None) => pres(old.ir, t, false, false) && self.calls_left == old.calls_left && self.generation
                        == old.generation,
                    Ok(Some(base)) => {
                        let bt = child_tok(old.ir, id.spec_index() as int);
                        let goal = walk_goal(old.ir, bt, base.1, t);
                        &&& pres(old.ir, t, true, goal)
                        &&& self.pkeep(id, t, bt, goal)
                        &&& self.pstate(old.calls_left as int, old.generation as int, id, Set::empty(), t + 1, bt, goal)
                    },
                    Err(_) => true,
                }
            },
            None => true,
        }
    }

    /// Sets the walk up for the repeat `id`: its base, a new generation and
    /// one frame after it; `None` for a node [`candidate`] refuses.
    fn prepare(&mut self, id: NodeId, Ghost(ft): Ghost<Option<int>>) -> (r: Result<Option<(Item<'a>, bool)>, CompileError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).cx == old(self).cx,
            final(self).calls_left == old(self).calls_left,
            r matches Ok(Some(base)) ==> {
                &&& final(self).base == Some(base)
                &&& final(self).stack@ == seq![Frame { cursor: Cursor::Leave(id), entered: false, started: false }]
                &&& forall|s: Spot, e: bool| !#[trigger] stamped(final(self).seen@, final(self).generation, s, e)
            },
            final(self).pprep(old(self), id, ft, r),
            final(self).gprep(old(self), id, r),
    {
        let ghost w0 = *self;
        let ghost c0: int = self.calls_left as int;
        let ghost g0: int = self.generation as int;
        let ghost tt: int = match ft {
            Some(t) => t,
            None => 0,
        };
        let ghost on = ft is Some && self.ppre(id, tt);
        let ghost x = id.spec_index() as int;
        proof {
            if on {
                self.lemma_ppre_in(id, tt);
            }
        }
        let node = self.node(id)?;
        let cand = candidate(self.cx, node);
        proof {
            if on {
                self.lemma_pcand(id, tt, node, cand);
            }
            if w0.gm() && x < self.ir.nodes@.len() && self.ir.nodes@[x].kind is Repeat {
                gwalk::lemma_gkind(self.ir.nodes@, x);
                assert(cg_pcre2_syntax::subset::case_node(self.ir, x - 1));
                if let Some((it, g)) = cand {
                    let ch = self.ir.nodes@[x - 1];
                    lemma_sitem_rep(it, cg_pcre2_syntax::subset::ntok(ch), ch.options.compile);
                }
            }
        }
        let Some(base) = cand else {
            return Ok(None);
        };
        let ghost bt = child_tok(self.ir, x);
        let ghost goal = walk_goal(self.ir, bt, base.1, tt);
        self.base = Some(base);
        let ghost g_old = self.generation;
        self.generation = self.generation.checked_add(1).ok_or_else(internal)?;
        proof {
            lemma_seen_le_grow(self.seen@, g_old, self.generation);
            lemma_seen_fresh(self.seen@, g_old, self.generation);
        }
        self.stack.clear();
        try_push(&mut self.stack, Frame::new(Cursor::Leave(id), false))?;
        proof {
            assert(self.stack@ =~= seq![Frame { cursor: Cursor::Leave(id), entered: false, started: false }]);
            if on {
                self.lemma_pinit(c0, g0, id, tt, bt, goal);
            }
        }
        Ok(Some(base))
    }

    /// [`Walker::ppost`] of a failure for want of memory.
    proof fn lemma_ppost_err(&self, first: &Self, t: int, r: Result<bool, CompileError>)
        requires
            crate::compile::subset::heap_err(r),
            r is Err,
        ensures
            self.ppost(first, r, t),
    {
        reveal(Walker::ppost);
    }

    /// The walk's loop state ([`Walker::possessable`]): the invariant, the
    /// repeat's base, and the record of states done and stamped.
    spec fn wloop(&self, base: (Item<'a>, bool), done: Set<(Spot, bool)>, from: (Spot, bool)) -> bool {
        &&& self.inv()
        &&& self.base == Some(base)
        &&& known(done, self.stack@, from)
        &&& forall|d: (Spot, bool)| #[trigger]
            done.contains(d) ==> ok_from(self.ir, &self.tree, self.cx.width, base.0, d, done, self.stack@)
        &&& forall|s: Spot, e: bool| #[trigger]
            stamped(self.seen@, self.generation, s, e) ==> done.contains((s, e)) || started_at(self.stack@, (s, e))
    }

    /// A sequence's walk as `fl` describes it, when `fl.on`: before piece
    /// `fi`, its answer `fl.goal` (`Walker::pstate`, `Walker::pkeep`).
    spec fn wflat(&self, fl: Fl, done: Set<(Spot, bool)>, fi: int) -> bool {
        fl.on ==> {
            &&& fl.c0 >= 2
            &&& self.pstate(fl.c0, fl.g0, fl.id, done, fi, fl.bt, fl.goal)
            &&& self.pkeep(fl.id, fl.t, fl.bt, fl.goal)
        }
    }

    /// Starts the top frame (`compare_opcodes()`'s entry): drops it if a
    /// frame already started at its state (`Seen`), else spends a call
    /// (`Limit` when none is left).
    #[verifier::spinoff_prover]
    fn begin(
        &mut self,
        Ghost(base): Ghost<(Item<'a>, bool)>,
        Ghost(done): Ghost<Set<(Spot, bool)>>,
        Ghost(from): Ghost<(Spot, bool)>,
        Ghost(fl): Ghost<Fl>,
        Ghost(fi): Ghost<int>,
        Ghost(gs): Ghost<Gs>,
    ) -> (r: Begin)
        requires
            old(self).wloop(base, done, from),
            old(self).stack@.len() > 0,
            !old(self).stack@.last().started,
            old(self).wflat(fl, done, fi),
            gs.on ==> old(self).wg(gs, done),
        ensures
            gs.on && r == Begin::Seen ==> final(self).wg(gs, done),
            gs.on && r == Begin::Started ==> final(self).wg(gs, done),
            gs.on ==> r != Begin::Limit,
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).cx == old(self).cx,
            r == Begin::Seen ==> final(self).wloop(base, done, from) && final(self).calls_left == old(self).calls_left
                && final(self).load() < old(self).load(),
            r == Begin::Started ==> final(self).wloop(base, done, from) && final(self).calls_left < old(self).calls_left
                && final(self).stack@.len() > 0 && final(self).stack@.last().started,
            r == Begin::Started ==> final(self).wflat(fl, done, fl.t + 1),
            fl.on ==> r == Begin::Started,
            r == Begin::Started ==> final(self).calls_left + 1 == old(self).calls_left && final(self).load() <= old(self).load()
                + csum(old(self).ir, old(self).ir.nodes@.len() as int) * super::measure::base(old(self).ir),
            final(self).calls_left <= old(self).calls_left,
    {
        let ghost w0 = *self;
        let ghost b = base.0;
        let ghost width = self.cx.width;
        proof {
            if fl.on {
                w0.lemma_punstarted(fl.c0, fl.g0, fl.id, done, fi, fl.bt, fl.goal);
            }
            if gs.on {
                w0.lemma_wg_top(gs, done);
            }
        }
        let top = match self.top() {
            Ok(t) => t,
            Err(_) => return Begin::Seen,
        };
        top.started = true;
        let (cursor, entered) = (top.cursor, top.entered);
        let ghost s1 = self.stack@;
        proof {
            lemma_load_update(&self.tree, self.ir, w0.stack@, super::measure::base(self.ir), self.stack@.last());
            let n = w0.stack@.len() as int;
            assert forall|i: int| 0 <= i < n implies #[trigger] state(s1[i]) == state(w0.stack@[i])
                && (w0.stack@[i].started ==> s1[i].started) by {}
            assert(s1[n - 1].started);
            lemma_known_same(done, w0.stack@, s1);
            lemma_all_mono(self.ir, &self.tree, width, b, done, w0.stack@, done, s1);
            // PW5: starting the frame adds its steps left, at most `csum`,
            // times the base.
            lemma_weigh_pos(&self.tree, self.ir, w0.stack@.last(), super::measure::base(self.ir));
            lemma_cost_le(&self.tree, self.ir, cursor);
            let cs = csum(self.ir, self.ir.nodes@.len() as int);
            let c = cost(&self.tree, self.ir, cursor);
            let bb = super::measure::base(self.ir);
            assert(c * bb <= cs * bb) by (nonlinear_arith)
                requires
                    c <= cs,
            ;
        }
        let ghost t = state(s1.last());
        if self.seen_before(cursor, entered) {
            self.stack.pop();
            proof {
                if fl.on {
                    Self::lemma_pfresh(&w0, done, t, fl.id);
                }
                let n = w0.stack@.len() as int;
                assert(self.stack@ =~= s1.drop_last());
                assert(s1.drop_last() =~= w0.stack@.drop_last());
                // An earlier frame started here: it is done or still on the
                // stack, below this one.
                assert(stamped(w0.seen@, w0.generation, t.0, t.1));
                if !done.contains(t) {
                    let i = choose|i: int|
                        0 <= i < w0.stack@.len() && w0.stack@[i].started && #[trigger] state(w0.stack@[i]) == t;
                    assert(i < n - 1);
                    assert(self.stack@[i] == w0.stack@[i]);
                }
                lemma_known_pop(done, s1, t);
                lemma_all_mono(self.ir, &self.tree, width, b, done, s1, done, self.stack@);
                assert forall|s: Spot, e: bool| #[trigger] stamped(self.seen@, self.generation, s, e) implies done.contains((s, e))
                    || started_at(self.stack@, (s, e)) by {
                    assert(stamped(w0.seen@, w0.generation, s, e));
                    if !done.contains((s, e)) {
                        let i = choose|i: int|
                            0 <= i < w0.stack@.len() && w0.stack@[i].started && #[trigger] state(w0.stack@[i]) == (s, e);
                        assert(i < n - 1);
                        assert(self.stack@[i] == w0.stack@[i]);
                    }
                }
                if gs.on {
                    self.lemma_wg_pop(&w0, gs, done);
                }
            }
            return Begin::Seen;
        }
        proof {
            let n = w0.stack@.len() as int;
            assert forall|s: Spot, e: bool| #[trigger] stamped(self.seen@, self.generation, s, e) implies done.contains((s, e))
                || started_at(self.stack@, (s, e)) by {
                if (s, e) == t {
                    assert(self.stack@[n - 1].started && state(self.stack@[n - 1]) == t);
                } else {
                    assert(stamped(w0.seen@, w0.generation, s, e));
                    if !done.contains((s, e)) {
                        let i = choose|i: int|
                            0 <= i < w0.stack@.len() && w0.stack@[i].started && #[trigger] state(w0.stack@[i]) == (s, e);
                        assert(self.stack@[i].started && state(self.stack@[i]) == (s, e));
                    }
                }
            }
        }
        // `if (--(*rec_limit) <= 0) return FALSE;`
        self.calls_left = self.calls_left.saturating_sub(1);
        proof {
            if gs.on {
                self.lemma_wg_start(&w0, gs, done);
            }
        }
        if self.calls_left == 0 {
            return Begin::Limit;
        }
        proof {
            if fl.on {
                assert(self.stack@ =~= seq![Frame { cursor: Cursor::Leave(fl.id), entered: false, started: true }]);
                self.lemma_pstarted(fl.c0, fl.g0, fl.id, fl.t, fl.bt, fl.goal);
            }
        }
        Begin::Started
    }

    /// One step of the top frame, which has started: `None` to go on (its
    /// cursor moved, or it passed and is popped), `Some(false)` when the
    /// repeat cannot be possessive. `done` grows by the state passed, and
    /// a sequence's walk stands before piece `fi2`.
    #[verifier::spinoff_prover]
    fn advance(
        &mut self,
        Ghost(base): Ghost<(Item<'a>, bool)>,
        Ghost(done): Ghost<Set<(Spot, bool)>>,
        Ghost(from): Ghost<(Spot, bool)>,
        Ghost(fl): Ghost<Fl>,
        Ghost(fi): Ghost<int>,
        Ghost(gs): Ghost<Gs>,
    ) -> (res: Advanced)
        requires
            old(self).wloop(base, done, from),
            old(self).stack@.len() > 0,
            old(self).stack@.last().started,
            old(self).wflat(fl, done, fi),
            gs.on ==> old(self).wg(gs, done),
        ensures
            gs.on && (res.0 matches Ok(None)) ==> final(self).wg(gs, res.1@),
            gs.on ==> crate::compile::subset::heap_err(res.0) && (res.0 matches Ok(Some(_)) ==> !gs.goal),
            gs.on ==> final(self).calls_left == old(self).calls_left && final(self).generation == old(self).generation
                && final(self).seen == old(self).seen,
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).cx == old(self).cx,
            res.0 matches Ok(None) ==> final(self).wloop(base, res.1@, from) && final(self).calls_left == old(self).calls_left
                && final(self).load() < old(self).load() && final(self).wflat(fl, res.1@, res.2@),
            res.0 matches Ok(Some(b)) ==> !b,
            fl.on ==> res.0 is Ok && (res.0 matches Ok(Some(_)) ==> !fl.goal && final(self).calls_left == fl.c0 - 1
                && final(self).generation == fl.g0 + 1),
            final(self).calls_left == old(self).calls_left,
    {
        let ghost b = base.0;
        let ghost width = self.cx.width;
        let ghost mut done2 = done;
        let ghost mut fi2 = fi;
        let ghost w1 = *self;
        let ghost gt: Option<Tok> = if gs.on {
            Some(gs.bt)
        } else {
            None
        };
        proof {
            if gs.on {
                w1.lemma_wg_top(gs, done);
            }
        }
        let step = self.step(Ghost(Some((fi, fl.bt))), Ghost(gt));
        proof {
            if gs.on {
                if step matches Ok(Step::Go) {
                    self.lemma_wg_go(&w1, gs, done, step);
                }
                if step matches Ok(Step::False) {
                    self.lemma_wg_false(&w1, gs, done, step);
                }
            }
            if step is Ok && !(step matches Ok(Step::False)) {
                self.lemma_took(&w1, step, done, b, width);
                done2 = done.insert(state(w1.stack@.last()));
            }
            if fl.on {
                self.lemma_pstep(&w1, fl.c0, fl.g0, fl.id, done, fi, fl.bt, fl.goal, step);
            }
        }
        let s = match step {
            Ok(s) => s,
            Err(e) => return (Err(e), Ghost(done2), Ghost(fi2)),
        };
        match s {
            Step::Go => {
                proof {
                    if fl.on {
                        fi2 = self.lemma_pgo(&w1, fl.c0, fl.g0, fl.id, done, done2, fi, fl.bt, fl.goal, step);
                    }
                }
            },
            Step::True => {
                self.stack.pop();
                proof {
                    assert(self.stack@ =~= w1.stack@.drop_last());
                    lemma_known_pop(done2, w1.stack@, state(w1.stack@.last()));
                    lemma_all_mono(self.ir, &self.tree, width, b, done2, w1.stack@, done2, self.stack@);
                    lemma_started_pop(done2, w1.stack@);
                    assert forall|s: Spot, e: bool| #[trigger] stamped(self.seen@, self.generation, s, e) implies done2.contains((s, e))
                        || started_at(self.stack@, (s, e)) by {
                        assert(stamped(w1.seen@, w1.generation, s, e));
                    }
                    if fl.on {
                        self.lemma_pdone(fl.c0, fl.g0, fl.id, done2, fi, fl.bt, fl.goal);
                    }
                    if gs.on {
                        self.lemma_wg_true(&w1, gs, done, step);
                    }
                }
            },
            Step::False => return (Ok(Some(false)), Ghost(done2), Ghost(fi2)),
        }
        (Ok(None), Ghost(done2), Ghost(fi2))
    }

    /// Whether the repeat `id` can be made possessive. The walk's rounds
    /// come back with the answer (PW5): one per frame started, dropped as
    /// seen or stepped, at most `kp` per call spent and one. `rw` adds,
    /// when a frame is dropped as seen (two paths of the walk met), the
    /// calls the first walk from its state took, which upstream's
    /// unmemoised `compare_opcodes()` spends again (#2240, #2264); a
    /// sequence's walk never drops one.
    #[verifier::spinoff_prover]
    fn possessable(&mut self, id: NodeId, Ghost(ft): Ghost<Option<int>>, Ghost(gm): Ghost<bool>, rw: &mut Rewalk) -> (res: (
        Result<bool, CompileError>,
        Ghost<int>,
    ))
        requires
            old(self).inv(),
        ensures
            (ft matches Some(t) && old(self).ppre(id, t)) ==> final(rw).extra == old(rw).extra,
            match ft {
                Some(t) => old(self).ppre(id, t) ==> final(self).ppost(old(self), res.0, t),
                None => true,
            },
            gm && old(self).gppre(id) ==> final(self).gppost(old(self), res.0, id),
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).cx == old(self).cx,
            res.0 == Ok::<bool, CompileError>(true) ==> (final(self).base matches Some((b, _)) && walk_ok(
                final(self).ir,
                &final(self).tree,
                final(self).cx.width,
                b,
                id.spec_index() as int,
            )),
            0 <= res.1@,
            final(self).calls_left <= old(self).calls_left,
            res.1@ + final(self).calls_left * kp(old(self).ir) <= old(self).calls_left * kp(old(self).ir) + 1,
    {
        rw.reset();
        let ghost first = *self;
        let ghost k: int = kp(self.ir) as int;
        // The rounds taken.
        let ghost mut iters: int = 0;
        proof {
            lemma_kp_mul(self.calls_left as int, self.calls_left as int, k);
        }
        let ghost c0: int = self.calls_left as int;
        let ghost g0: int = self.generation as int;
        let ghost tt: int = match ft {
            Some(t) => t,
            None => 0,
        };
        let ghost on = ft is Some && self.ppre(id, tt);
        let ghost gon = gm && self.gppre(id);
        let ghost x = id.spec_index() as int;
        let prep = self.prepare(id, Ghost(ft));
        proof {
            if gon {
                gwalk::lemma_gdec(first.ir.nodes@, x);
            }
        }
        // The base is read by the proof alone; the walk reads it from `self`.
        #[allow(unused_variables)]
        let base = match prep {
            Ok(Some(base)) => base,
            Ok(None) => {
                proof {
                    if on {
                        self.lemma_ppost(&first, tt, Ok(false), false, false);
                    }
                }
                return (Ok(false), Ghost(iters));
            },
            Err(e) => {
                proof {
                    if on {
                        self.lemma_ppost_err(&first, tt, Err(e));
                    }
                }
                return (Err(e), Ghost(iters));
            },
        };
        proof {
            let f0 = self.stack@[0];
            assert(self.stack@ =~= Seq::<Frame>::empty().push(f0));
            lemma_load_push(&self.tree, self.ir, Seq::<Frame>::empty(), super::measure::base(self.ir), f0);
            lemma_weigh_pos(&self.tree, self.ir, f0, super::measure::base(self.ir));
            assert(self.load() == 1);
        }
        let ghost bt = child_tok(self.ir, x);
        let ghost goal = walk_goal(self.ir, bt, base.1, tt);
        let ghost mut fi: int = tt + 1;
        // The states whose step was taken and passed. Each state a frame
        // starts at is stamped in `seen`, and a stamped state is done or
        // held by a started frame, so a frame dropped as seen loses
        // nothing.
        let ghost from = (Spot::Leave(id.spec_index() as int), false);
        let ghost mut done: Set<(Spot, bool)> = Set::empty();
        let ghost b = base.0;
        let ghost width = self.cx.width;
        proof {
            assert(state(self.stack@[0]) == from);
        }
        // A frame's start spends a call or is dropped as seen; a step
        // lowers the weight of the stack.
        let ghost fl = Fl { on, c0, g0, id, t: tt, bt, goal };
        let ghost gbt = gwalk::child_tok_of(self.ir.nodes@, x);
        let ghost gs = Gs {
            on: gon,
            c0,
            g0,
            id,
            bt: gbt,
            greedy: base.1,
            goal: crate::compile::gseq::gwalk(gwalk::gel(self.ir.nodes@), gbt, base.1, gwalk::gend(self.ir.nodes@, x)),
        };
        proof {
            if gon {
                self.lemma_wg_init(&first, gs);
            }
        }
        loop
            invariant
                self.wloop(base, done, from),
                self.ir == old(self).ir,
                self.tree == old(self).tree,
                self.cx == old(self).cx,
                width == self.cx.width,
                b == base.0,
                self.wflat(fl, done, fi),
                gs.on == gon,
                gon ==> self.wg(gs, done),
                k == kp(self.ir),
                k >= 1,
                0 <= iters,
                self.calls_left <= c0,
                iters + self.calls_left * k + self.load() <= c0 * k + 1,
                on ==> rw.extra == old(rw).extra,
            decreases self.calls_left, self.load(),
        {
            let ghost w0 = *self;
            let depth = self.stack.len();
            let started = match self.stack.last() {
                Some(f) => f.started,
                None => {
                    rw.close(0);
                    proof {
                        if on {
                            w0.lemma_pend(c0, g0, id, done, fi, bt, goal);
                        }
                    }
                    break;
                },
            };
            proof {
                lemma_load_pos(&self.tree, self.ir, self.stack@, super::measure::base(self.ir));
                iters = iters + 1;
            }
            if !started {
                // The slot of the state the frame starts at, read only for
                // a frame not yet started (#2277).
                let slot = match self.stack.last() {
                    Some(f) => rewalk_slot(f.cursor, f.entered),
                    None => None,
                };
                match self.begin(Ghost(base), Ghost(done), Ghost(from), Ghost(fl), Ghost(fi), Ghost(gs)) {
                    Begin::Seen => {
                        rw.seen(slot);
                        continue;
                    },
                    Begin::Limit => {
                        proof {
                            lemma_kp_mul(self.calls_left as int, w0.calls_left as int, k);
                        }
                        return (Ok(false), Ghost(iters));
                    },
                    Begin::Started => {
                        let r = rw.started(depth.saturating_sub(1), slot);
                        proof {
                            fi = tt + 1;
                            lemma_kp_mul(self.calls_left as int, w0.calls_left as int, k);
                        }
                        if let Err(e) = r {
                            proof {
                                if on {
                                    self.lemma_ppost_err(&first, tt, Err(e));
                                }
                            }
                            return (Err(e), Ghost(iters));
                        }
                    },
                }
            }
            let ghost wa = *self;
            let ghost da = done;
            let (r, Ghost(d2), Ghost(f2)) = self.advance(Ghost(base), Ghost(done), Ghost(from), Ghost(fl), Ghost(fi), Ghost(gs));
            proof {
                done = d2;
                fi = f2;
                lemma_kp_mul(self.calls_left as int, w0.calls_left as int, k);
            }
            match r {
                Ok(None) => rw.close(self.stack.len()),
                Ok(Some(_)) => {
                    proof {
                        if on {
                            self.lemma_ppost(&first, tt, Ok(false), true, goal);
                        }
                        if gon {
                            wa.lemma_wg_calls(gs, da);
                        }
                    }
                    return (Ok(false), Ghost(iters));
                },
                Err(e) => return (Err(e), Ghost(iters)),
            }
        }
        proof {
            if on {
                self.lemma_ppost(&first, tt, Ok(true), true, goal);
            }
            assert(self.stack@ =~= Seq::<Frame>::empty());
            lemma_walk_done(self.ir, &self.tree, width, b, done, id.spec_index() as int);
            if gon {
                self.lemma_wg_end(gs, base, done, from);
                self.lemma_wg_calls(gs, done);
            }
        }
        (Ok(true), Ghost(iters))
    }

    /// Records that a frame starts at `cursor`; true if one already did.
    #[verifier::spinoff_prover]
    fn seen_before(&mut self, cursor: Cursor, entered: bool) -> (r: bool)
        requires
            seen_le(old(self).seen@, old(self).generation),
        ensures
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).stack == old(self).stack,
            final(self).calls_left == old(self).calls_left,
            final(self).base == old(self).base,
            final(self).cx == old(self).cx,
            final(self).generation == old(self).generation,
            final(self).scripts == old(self).scripts,
            final(self).seen@.len() == old(self).seen@.len(),
            seen_le(final(self).seen@, final(self).generation),
            r ==> stamped(old(self).seen@, old(self).generation, spot(cursor), entered) && final(self).seen == old(self).seen,
            !r && !(cursor is Done) && slot(spot(cursor), entered) < old(self).seen@.len() ==> final(self).seen@ == old(self).seen@.update(
                slot(spot(cursor), entered),
                old(self).generation,
            ) && old(self).seen@[slot(spot(cursor), entered)] != old(self).generation,
            forall|s: Spot, e: bool| #[trigger]
                stamped(final(self).seen@, final(self).generation, s, e) ==> stamped(old(self).seen@, old(self).generation, s, e) || (s, e) == (spot(cursor), entered),
    {
        reveal(seen_le);
        let slot = match cursor {
            Cursor::Enter(id) => id.index().checked_mul(4),
            Cursor::Leave(id) => match id.index().checked_mul(4) {
                Some(i) => i.checked_add(2),
                None => None,
            },
            Cursor::Done(_) => return false,
        };
        let slot = match slot {
            Some(i) => i.checked_add(if entered { 1 } else { 0 }),
            None => None,
        };
        proof {
            if let Some(k) = slot {
                assert(k == self::slot(spot(cursor), entered));
            }
        }
        match slot {
            Some(i) if i < self.seen.len() => {
                if self.seen[i] == self.generation {
                    true
                } else {
                    self.seen.set(i, self.generation);
                    false
                }
            },
            _ => false,
        }
    }

    fn top(&mut self) -> (r: Result<&mut Frame, CompileError>)
        ensures
            r is Ok ==> {
                &&& old(self).stack@.len() > 0
                &&& *r.unwrap() == old(self).stack@.last()
                &&& final(self).stack@ == old(self).stack@.update(
                    old(self).stack@.len() - 1,
                    *final(r.unwrap()),
                )
            },
            r is Err ==> final(self).stack@ == old(self).stack@,
            old(self).stack@.len() > 0 ==> r is Ok,
            final(self).ir == old(self).ir,
            final(self).tree == old(self).tree,
            final(self).calls_left == old(self).calls_left,
            final(self).base == old(self).base,
            final(self).cx == old(self).cx,
            final(self).seen == old(self).seen,
            final(self).generation == old(self).generation,
            final(self).scripts == old(self).scripts,
    {
        self.stack.last_mut().ok_or_else(internal)
    }

    fn go(&mut self, cursor: Cursor) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, cursor),
            cost(&old(self).tree, old(self).ir, cursor) < old(self).top_cost(),
        ensures
            r matches Ok(Step::Go),
            final(self).moved(old(self), r, base(old(self).ir)),
            final(self).ready(),
            extends(old(self).stack@, final(self).stack@, seq![(spot(cursor), old(self).stack@.last().entered)]),
            final(self).stack@ == old(self).stack@.update(old(self).stack@.len() - 1, Frame { cursor, ..old(self).stack@.last() }),
    {
        let ghost s0 = self.stack@;
        let ghost c0 = self.top_cost();
        self.top()?.cursor = cursor;
        proof {
            let n = s0.len() as int;
            assert(state(self.stack@[n - 1]) == seq![(spot(cursor), s0.last().entered)][0]);
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] self.stack@[i] == s0[i] by {}
            let b = base(self.ir);
            lemma_load_update(&self.tree, self.ir, s0, b, self.stack@.last());
            assert(cost(&self.tree, self.ir, cursor) * b + b <= c0 * b) by (nonlinear_arith)
                requires
                    cost(&self.tree, self.ir, cursor) < c0,
            ;
            assert(self.stack@.last().cursor == cursor);
        }
        Ok(Step::Go)
    }

    /// Starts a sub-call, which runs before the current frame goes on.
    fn spawn(&mut self, cursor: Cursor, entered: bool) -> (r: Result<(), CompileError>)
        requires
            old(self).inv(),
            placed(&old(self).tree, old(self).ir, cursor),
        ensures
            final(self).inv(),
            final(self).same(old(self)),
            r is Ok ==> final(self).load() == old(self).load() + 1,
            r is Ok ==> final(self).stack@.len() == old(self).stack@.len() + 1,
            r is Ok ==> final(self).stack@ == old(self).stack@.push(Frame { cursor, entered, started: false }),
            r is Err ==> final(self).stack@ == old(self).stack@,
            crate::compile::subset::heap_err(r),
    {
        let ghost s0 = self.stack@;
        let r = try_push(&mut self.stack, Frame::new(cursor, entered));
        proof {
            if r is Ok {
                lemma_load_push(&self.tree, self.ir, s0, base(self.ir), Frame { cursor, entered, started: false });
            }
        }
        r
    }

    fn greedy(&self) -> (r: bool)
        ensures
            r == (self.base matches Some((_, g)) && g),
    {
        match self.base {
            Some((_, greedy)) => greedy,
            None => false,
        }
    }

    /// One step of the top frame.
    fn step(&mut self, Ghost(fl): Ghost<Option<(int, Tok)>>, Ghost(gt): Ghost<Option<Tok>>) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
        ensures
            old(self).gpre(gt) ==> final(self).gpost(old(self), r, gt),
            old(self).fpre(fl) ==> final(self).fpost(old(self), r, fl),
            final(self).moved(old(self), r, 1),
            result_ok(old(self), final(self).stack@, r, old(self).top_next()),
    {
        let frame = match self.stack.last() {
            Some(f) => *f,
            None => return Err(internal()),
        };
        proof {
            if self.fpre(fl) {
                self.lemma_fpre_cursor(fl);
            }
        }
        proof {
            reveal(next);
        }
        match frame.cursor {
            Cursor::Done(true) => Ok(Step::True),
            Cursor::Done(false) => Ok(Step::False),
            Cursor::Enter(id) => self.enter(id, Ghost(fl), Ghost(gt)),
            Cursor::Leave(id) => self.leave(id, frame.entered, Ghost(fl), Ghost(gt)),
        }
    }

    /// [`Walker::enter`] at piece `i` of a sequence: the piece is node
    /// `id`, an item or a repeat of one ([`ir_piece_at`]), its token the
    /// sequence's `i`th.
    proof fn lemma_enter_facts(&self, id: NodeId, i: int, bt: Tok)
        requires
            self.inv(),
            self.fready(i, bt),
            self.stack@.last().cursor == Cursor::Enter(id),
        ensures
            self.ir.nodes@[self.ir.root.spec_index() as int].kind is Concat,
            0 <= i < ir_rseq_toks(self.ir).len(),
            ir_rseq_toks(self.ir)[i] == node_tok(self.ir, id.spec_index() as int),
            id.spec_index() < self.ir.nodes@.len(),
            ir_piece_at(self.ir, id.spec_index() as int),
            ir_rep_at(self.ir, id.spec_index() as int) ==> snode(self.cx, &self.ir.nodes@[id.spec_index() - 1]),
            ir_sitem(&self.ir.nodes@[id.spec_index() as int]) ==> snode(self.cx, &self.ir.nodes@[id.spec_index() as int]),
    {
        reveal(Walker::fready);
        reveal(flat_of);
        let r = self.ir.root.spec_index() as int;
        assert(self.stack@.last() == self.stack@[0]);
        let items = self.ir.nodes@[r].kind->Concat_0@;
        assert(0 <= i < items.len() && items[i] == id);
        let x = id.spec_index() as int;
        if ir_rep_at(self.ir, x) {
            assert(cg_pcre2_syntax::subset::case_node(self.ir, x - 1));
        }
        assert(cg_pcre2_syntax::subset::case_node(self.ir, x));
    }

    /// [`Walker::enter`] on a sequence's walk: the node is a piece, an item
    /// or a repeat ([`piece_kind`]).
    proof fn lemma_enter_kind(&self, id: NodeId, fl: Option<(int, Tok)>)
        requires
            self.inv(),
            self.fpre(fl),
            self.stack@.last().cursor == Cursor::Enter(id),
        ensures
            id.spec_index() < self.ir.nodes@.len(),
            piece_kind(&self.ir.nodes@[id.spec_index() as int].kind),
    {
        reveal(Walker::fpre);
        let (i, bt) = fl->Some_0;
        self.lemma_enter_facts(id, i, bt);
    }

    /// [`Walker::enter`] at a repeat of a sequence's walk: of the item node
    /// just before it, at most once or more.
    proof fn lemma_enter_rep(&self, id: NodeId, fl: Option<(int, Tok)>)
        requires
            self.inv(),
            self.fpre(fl),
            self.stack@.last().cursor == Cursor::Enter(id),
            self.ir.nodes@[id.spec_index() as int].kind is Repeat,
        ensures
            ({
                let r = self.ir.nodes@[id.spec_index() as int].kind->Repeat_0;
                &&& r.child.spec_index() < self.ir.nodes@.len()
                &&& r.max != Some(0u32)
                &&& snode(self.cx, &self.ir.nodes@[r.child.spec_index() as int])
                &&& ir_sitem(&self.ir.nodes@[r.child.spec_index() as int])
                &&& char_kind(&self.ir.nodes@[r.child.spec_index() as int].kind)
            }),
    {
        reveal(Walker::fpre);
        let (i, bt) = fl->Some_0;
        self.lemma_enter_facts(id, i, bt);
        assert(ir_rep_at(self.ir, id.spec_index() as int));
    }

    /// [`Walker::enter`] at an item of a sequence's walk.
    proof fn lemma_enter_item(&self, id: NodeId, fl: Option<(int, Tok)>)
        requires
            self.inv(),
            self.fpre(fl),
            self.stack@.last().cursor == Cursor::Enter(id),
            !(self.ir.nodes@[id.spec_index() as int].kind is Repeat),
        ensures
            snode(self.cx, &self.ir.nodes@[id.spec_index() as int]),
            ir_sitem(&self.ir.nodes@[id.spec_index() as int]),
    {
        reveal(Walker::fpre);
        let (i, bt) = fl->Some_0;
        self.lemma_enter_facts(id, i, bt);
    }

    /// [`Walker::enter`]'s comparison on a sequence's walk is its step.
    proof fn lemma_enter_flat(&self, old: &Self, r: Result<Step, CompileError>, id: NodeId, fl: Option<(int, Tok)>, next: Item, nt: Tok, empty: bool)
        requires
            old.inv(),
            old.fpre(fl),
            old.stack@.last().cursor == Cursor::Enter(id),
            sitem(next, nt),
            self.moved(old, r, 1),
            match old.ir.nodes@[id.spec_index() as int].kind {
                NodeKind::Repeat(q) => nt == tok_of(old.ir.nodes@[q.child.spec_index() as int].kind) && empty == (q.min == 0),
                k => nt == tok_of(k) && !empty,
            },
            match old.base {
                Some((b, _)) => sshape(b) && sshape(next) ==> {
                    &&& r is Ok
                    &&& (r matches Ok(Step::False)) == !sapart(b, next)
                    &&& r matches Ok(Step::True) ==> !empty && self.stack@ == old.stack@
                    &&& sapart(b, next) && !empty ==> (r matches Ok(Step::True))
                    &&& sapart(b, next) && empty ==> (r matches Ok(Step::Go) && self.stack@ == old.stack@.update(
                        old.stack@.len() - 1,
                        Frame { cursor: Cursor::Leave(id), ..old.stack@.last() },
                    ))
                },
                None => true,
            },
        ensures
            self.fpost(old, r, fl),
    {
        reveal(Walker::fpre);
        reveal(Walker::fpost);
        let (i, bt) = fl->Some_0;
        old.lemma_enter_facts(id, i, bt);
        if let NodeKind::Repeat(q) = old.ir.nodes@[id.spec_index() as int].kind {
            // The piece's token repeats its item as a repeat does.
            let ch = old.ir.nodes@[q.child.spec_index() as int];
            lemma_sitem_rep(next, nt, ch.options.compile);
            self.lemma_compared_flat(old, r, i, bt, next, cg_pcre2_syntax::subset::rep_tok(nt, ch.options.compile), empty);
        } else {
            // So does an item's, written caselessly (`item_tok`).
            let n = old.ir.nodes@[id.spec_index() as int];
            lemma_sitem_rep(next, nt, n.options.compile);
            self.lemma_compared_flat(old, r, i, bt, next, cg_pcre2_syntax::subset::rep_tok(nt, n.options.compile), empty);
        }
    }

    /// A comparison from piece `i` of a sequence, of the base with `next`,
    /// the item of token `nt`, is the walk's step: when the walk goes on
    /// (`empty`), it stands before piece `i + 1`.
    proof fn lemma_compared_flat(&self, old: &Self, r: Result<Step, CompileError>, i: int, bt: Tok, next: Item, nt: Tok, empty: bool)
        requires
            old.fready(i, bt),
            sitem(next, nt),
            self.moved(old, r, 1),
            old.stack@.last().cursor is Enter,
            0 <= i < ir_rseq_toks(old.ir).len(),
            ({
                let t = ir_rseq_toks(old.ir)[i];
                ||| (!(t is Rep) && t == nt && !empty)
                ||| (t matches Tok::Rep(b, min, _, _) && *b == nt && empty == (min == 0))
            }),
            match old.base {
                Some((b, _)) => sshape(b) && sshape(next) ==> {
                    &&& r is Ok
                    &&& (r matches Ok(Step::False)) == !sapart(b, next)
                    &&& r matches Ok(Step::True) ==> !empty && self.stack@ == old.stack@
                    &&& sapart(b, next) && !empty ==> (r matches Ok(Step::True))
                    &&& sapart(b, next) && empty ==> (r matches Ok(Step::Go) && self.stack@ == old.stack@.update(
                        old.stack@.len() - 1,
                        Frame { cursor: Cursor::Leave(old.stack@.last().cursor->Enter_0), ..old.stack@.last() },
                    ))
                },
                None => true,
            },
        ensures
            self.fstep(old, r, i, bt),
    {
        reveal(Walker::fready);
        reveal(flat_of);
        reveal(Walker::fwalk);
        reveal(Walker::fstep);
        let b = old.base->Some_0.0;
        lemma_sapart(b, next, bt, nt);
        assert(old.stack@.last() == old.stack@[0]);
        let ts = ir_rseq_toks(old.ir);
        let g = old.base->Some_0.1;
        assert(walk_from(ts, bt, g, i) == (apart(bt, nt) && (!empty || walk_from(ts, bt, g, i + 1))));
        if r matches Ok(Step::Go) {
            assert(self.stack@[0].cursor == Cursor::Leave(old.stack@.last().cursor->Enter_0));
            let items = old.ir.nodes@[old.ir.root.spec_index() as int].kind->Concat_0@;
            assert(old.stack@[0].cursor == Cursor::Enter(items[i]));
        }
    }

    /// [`Walker::leave`] at piece `i` of a sequence: the end of the root,
    /// with nothing after it, or the end of piece `i - 1` of a `Concat`,
    /// whose parent is the root and whose next is piece `i`, if any.
    proof fn lemma_leave_facts(&self, id: NodeId, i: int, bt: Tok)
        requires
            self.inv(),
            self.fready(i, bt),
            self.stack@.last().cursor == Cursor::Leave(id),
        ensures
            ({
                let r = self.ir.root.spec_index() as int;
                let n = ir_rseq_toks(self.ir).len() as int;
                ||| (id == self.ir.root && i == n && self.tree.parent@[r] == usize::MAX)
                ||| (self.ir.nodes@[r].kind matches NodeKind::Concat(items) && 1 <= i <= n && id == items@[i - 1]
                    && id.spec_index() < self.tree.parent@.len() && self.tree.parent@[id.spec_index() as int] == r
                    && id.spec_index() < self.tree.next@.len()
                    && self.tree.next@[id.spec_index() as int] == if i < n { Some(items@[i]) } else { None::<NodeId> }
                    && r < self.ir.nodes@.len() && n == items@.len())
            }),
    {
        reveal(Walker::fready);
        reveal(flat_of);
        assert(self.stack@.last() == self.stack@[0]);
        lemma_flat_root(&self.tree, self.ir);
        let r = self.ir.root.spec_index() as int;
        if let NodeKind::Concat(items) = &self.ir.nodes@[r].kind {
            if id != self.ir.root {
                assert(1 <= i <= items@.len() && id == items@[i - 1]);
                lemma_flat_links(&self.tree, self.ir, i - 1);
            }
        }
    }

    /// The end of a sequence: the walk's answer is the repeat's greed.
    proof fn lemma_leave_end(&self, old: &Self, r: Result<Step, CompileError>, i: int, bt: Tok)
        requires
            old.fready(i, bt),
            i == ir_rseq_toks(old.ir).len(),
            *self == *old,
            r == Ok::<Step, CompileError>(if old.base matches Some((_, g)) && g { Step::True } else { Step::False }),
        ensures
            self.fstep(old, r, i, bt),
    {
        reveal(Walker::fready);
        reveal(flat_of);
        reveal(Walker::fwalk);
        reveal(Walker::fstep);
    }

    /// A step of a sequence's walk that moves the cursor to `c`, before
    /// piece `i` still: the same answer.
    proof fn lemma_go_flat(&self, old: &Self, r: Result<Step, CompileError>, i: int, bt: Tok, c: Cursor)
        requires
            old.fready(i, bt),
            r matches Ok(Step::Go),
            self.same(old),
            self.stack@ == old.stack@.update(old.stack@.len() - 1, Frame { cursor: c, ..old.stack@.last() }),
            at_pos(old.ir, c, i),
        ensures
            self.fstep(old, r, i, bt),
    {
        reveal(Walker::fready);
        reveal(flat_of);
        reveal(Walker::fwalk);
        reveal(Walker::fstep);
        assert(old.stack@.last() == old.stack@[0]);
    }

    /// A sequence's walk stands at the start or the end of a node, in its
    /// one frame.
    proof fn lemma_fpre_cursor(&self, fl: Option<(int, Tok)>)
        requires
            self.fpre(fl),
        ensures
            self.stack@.len() == 1,
            !(self.stack@.last().cursor is Done),
    {
        reveal(Walker::fpre);
        reveal(Walker::fready);
        assert(self.stack@.last() == self.stack@[0]);
    }

    /// The walk reaches the start of `id`.
    #[verifier::spinoff_prover]
    fn enter(&mut self, id: NodeId, Ghost(fl): Ghost<Option<(int, Tok)>>, Ghost(gt): Ghost<Option<Tok>>) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            old(self).stack@.last().cursor == Cursor::Enter(id),
        ensures
            old(self).gpre(gt) ==> final(self).gpost(old(self), r, gt),
            old(self).fpre(fl) ==> final(self).fpost(old(self), r, fl),
            final(self).moved(old(self), r, 1),
            result_ok(
                old(self),
                final(self).stack@,
                r,
                enter_next(old(self).ir, id.spec_index() as int, old(self).stack@.last().entered),
            ),
    {
        let ghost x = id.spec_index() as int;
        let ghost w0 = *self;
        let ghost flat = self.fpre(fl);
        proof {
            if flat {
                self.lemma_enter_kind(id, fl);
            }
        }
        let ghost gon = self.gpre(gt);
        proof {
            if gon {
                self.lemma_genter_facts(gt, id);
                gwalk::lemma_gkind(self.ir.nodes@, x);
            }
        }
        proof {
            assert(placed(&self.tree, self.ir, self.stack@[self.stack@.len() - 1].cursor));
        }
        let node = self.node(id)?;
        match &node.kind {
            // Nothing is compiled for these.
            NodeKind::Empty | NodeKind::Callout(_) => self.go(Cursor::Leave(id)),
            NodeKind::Concat(items) => match items.first() {
                Some(&first) => {
                    proof {
                        lemma_kid(&self.tree, self.ir, x, 0);
                    }
                    self.go(Cursor::Enter(first))
                },
                None => self.go(Cursor::Leave(id)),
            },
            NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_) => {
                self.enter_group(id)
            },
            NodeKind::Repeat(r) => {
                proof {
                    lemma_kid(&self.tree, self.ir, x, 0);
                }
                proof {
                    if flat {
                        self.lemma_enter_rep(id, fl);
                    }
                }
                let child = self.node(r.child)?;
                if is_char_item(&child.kind) {
                    return self.enter_char_rep(id, r, child, Ghost(fl), Ghost(gt));
                }
                self.enter_group_rep(id, r, child, Ghost(fl), Ghost(gt))
            },
            _ => self.enter_item(id, node, Ghost(fl), Ghost(gt)),
        }
    }

    /// [`Walker::enter`] at a repeat of `child`, which is no one-character
    /// item: the walk stops unless `child` is a group repeated at least
    /// once, and then it enters the group (after the repeat as well, in
    /// its own frame, when the group may repeat no time).
    #[verifier::spinoff_prover]
    fn enter_group_rep(
        &mut self,
        id: NodeId,
        r: &cg_pcre2_syntax::ir::Repeat,
        child: &'a Node,
        Ghost(fl): Ghost<Option<(int, Tok)>>,
        Ghost(gt): Ghost<Option<Tok>>,
    ) -> (res: Result<Step, CompileError>)
        requires
            old(self).ready(),
            old(self).stack@.last().cursor == Cursor::Enter(id),
            id.spec_index() < old(self).ir.nodes@.len(),
            old(self).ir.nodes@[id.spec_index() as int].kind == NodeKind::Repeat(*r),
            r.child.spec_index() < old(self).ir.nodes@.len(),
            *child == old(self).ir.nodes@[r.child.spec_index() as int],
            !char_kind(&child.kind),
        ensures
            final(self).moved(old(self), res, 1),
            result_ok(
                old(self),
                final(self).stack@,
                res,
                enter_next(old(self).ir, id.spec_index() as int, old(self).stack@.last().entered),
            ),
            old(self).fpre(fl) ==> final(self).fpost(old(self), res, fl),
            old(self).gpre(gt) ==> final(self).gpost(old(self), res, gt),
    {
        let ghost x = id.spec_index() as int;
        let ghost flat = self.fpre(fl);
        let ghost gon = self.gpre(gt);
        proof {
            if flat {
                self.lemma_enter_kind(id, fl);
                self.lemma_enter_rep(id, fl);
            }
            if gon {
                self.lemma_genter_facts(gt, id);
                gwalk::lemma_gkind(self.ir.nodes@, x);
            }
            assert(placed(&self.tree, self.ir, self.stack@[self.stack@.len() - 1].cursor));
            lemma_kid(&self.tree, self.ir, x, 0);
        }
        if !matches!(
            child.kind,
            NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_)
        ) || matches!(r.max, Some(0)) {
            return Ok(Step::False);
        }
        if matches!(r.greed, Greed::Possessive) {
            // `OP_BRAPOS(ZERO)` stops the walk; a bounded
            // possessive repeat is its copies inside `OP_ONCE`.
            // An optional first copy (`OP_BRAZERO`) checks what
            // follows it. Upstream stops there at that `OP_ONCE`'s
            // end; cg-pcre2 checks what follows the group, in its own
            // frame with this one's `entered`, as for a group that is
            // not possessive (ABI-029: `a+(?:b)?+a` on `aa`).
            if r.max.is_none() || (r.min == 0 && !self.greedy()) {
                return Ok(Step::False);
            }
            let ghost s0 = self.stack@;
            let entered = match self.stack.last() {
                Some(f) => f.entered,
                None => return Err(internal()),
            };
            self.top()?.entered = true;
            proof {
                lemma_load_update(&self.tree, self.ir, s0, base(self.ir), self.stack@.last());
                assert forall|i: int| 0 <= i < self.stack@.len() implies placed(
                    &self.tree,
                    self.ir,
                    (#[trigger] self.stack@[i]).cursor,
                ) by {
                    assert(i < s0.len() - 1 ==> self.stack@[i] == s0[i]);
                }
            }
            let ghost s1 = self.stack@;
            let out = self.enter_group(r.child);
            proof {
                if out is Ok {
                    lemma_extends_top(s0, s1, self.stack@, group_entry(self.ir, r.child.spec_index() as int, true));
                }
            }
            if r.min > 0 || out.is_err() {
                return out;
            }
            let ghost s2 = self.stack@;
            self.spawn(Cursor::Leave(id), entered)?;
            proof {
                lemma_extends_push(
                    s0,
                    s2,
                    group_entry(self.ir, r.child.spec_index() as int, true),
                    Frame { cursor: Cursor::Leave(id), entered, started: false },
                );
            }
            return Ok(Step::Go);
        }
        // A group that may match the empty string and is repeated
        // without limit starts with `OP_SBRA` or `OP_SCBRA`, which
        // stops the walk.
        if r.max.is_none() && r.min <= 1 && !matches!(child.kind, NodeKind::Atomic(_))
            && !self.always_consumes(r.child) {
            return Ok(Step::False);
        }
        if r.min == 0 {
            // `OP_BRAZERO`: what follows the group is checked
            // first, in its own call.
            // Its frame keeps this one's `entered`: past an atomic
            // group entered after the repeat, the walk goes on
            // (`a+(?>(?:b)?)a` on `aa`).
            let ghost s0 = self.stack@;
            let entered = match self.stack.last() {
                Some(f) => f.entered,
                None => return Err(internal()),
            };
            self.enter_group(r.child)?;
            let ghost s1 = self.stack@;
            self.spawn(Cursor::Leave(id), entered)?;
            proof {
                lemma_extends_push(
                    s0,
                    s1,
                    group_entry(self.ir, r.child.spec_index() as int, s0.last().entered),
                    Frame { cursor: Cursor::Leave(id), entered, started: false },
                );
            }
            return Ok(Step::Go);
        }
        self.enter_group(r.child)
    }

    /// [`Walker::enter`] at a repeat of a one-character item `child`:
    /// nothing for `{0}`, else the comparison with the item, the walk going
    /// on after the repeat when it may repeat no time.
    #[verifier::spinoff_prover]
    fn enter_char_rep(
        &mut self,
        id: NodeId,
        r: &cg_pcre2_syntax::ir::Repeat,
        child: &'a Node,
        Ghost(fl): Ghost<Option<(int, Tok)>>,
        Ghost(gt): Ghost<Option<Tok>>,
    ) -> (res: Result<Step, CompileError>)
        requires
            old(self).ready(),
            old(self).stack@.last().cursor == Cursor::Enter(id),
            id.spec_index() < old(self).ir.nodes@.len(),
            old(self).ir.nodes@[id.spec_index() as int].kind == NodeKind::Repeat(*r),
            r.child.spec_index() < old(self).ir.nodes@.len(),
            *child == old(self).ir.nodes@[r.child.spec_index() as int],
            char_kind(&child.kind),
            placed(&old(self).tree, old(self).ir, Cursor::Leave(id)),
            cost(&old(self).tree, old(self).ir, Cursor::Leave(id)) < old(self).top_cost(),
        ensures
            final(self).moved(old(self), res, 1),
            result_ok(
                old(self),
                final(self).stack@,
                res,
                enter_next(old(self).ir, id.spec_index() as int, old(self).stack@.last().entered),
            ),
            old(self).fpre(fl) ==> final(self).fpost(old(self), res, fl),
            old(self).gpre(gt) ==> final(self).gpost(old(self), res, gt),
    {
        let ghost w0 = *self;
        let ghost flat = self.fpre(fl);
        let ghost gon = self.gpre(gt);
        proof {
            if flat {
                self.lemma_enter_rep(id, fl);
            }
            if gon {
                self.lemma_genter_facts(gt, id);
            }
        }
        // Upstream drops `x{0}`.
        if matches!(r.max, Some(0)) {
            return self.go(Cursor::Leave(id));
        }
        let Some(next) = item(self.cx, child) else {
            return Ok(Step::False);
        };
        let out = self.compared(next, r.min == 0, Cursor::Leave(id));
        proof {
            if flat {
                self.lemma_enter_flat(&w0, out, id, fl, next, tok_of(child.kind), r.min == 0);
            }
            if gon {
                let ct = cg_pcre2_syntax::subset::ntok(*child);
                let nt = cg_pcre2_syntax::subset::rep_tok(ct, child.options.compile);
                lemma_sitem_rep(next, ct, child.options.compile);
                self.lemma_gcompared(&w0, out, gt, next, nt, apart(gt->Some_0, nt));
            }
            assert(describes(self.ir, self.cx.width, &self.ir.nodes@[r.child.spec_index() as int], next));
        }
        out
    }

    /// [`Walker::enter`] at an item that is no group, repeat or sequence:
    /// the comparison with its item, if it has one.
    #[verifier::spinoff_prover]
    fn enter_item(&mut self, id: NodeId, node: &'a Node, Ghost(fl): Ghost<Option<(int, Tok)>>, Ghost(gt): Ghost<Option<Tok>>) -> (res: Result<Step, CompileError>)
        requires
            old(self).ready(),
            old(self).stack@.last().cursor == Cursor::Enter(id),
            id.spec_index() < old(self).ir.nodes@.len(),
            *node == old(self).ir.nodes@[id.spec_index() as int],
            !(node.kind is Repeat),
            placed(&old(self).tree, old(self).ir, Cursor::Leave(id)),
            cost(&old(self).tree, old(self).ir, Cursor::Leave(id)) < old(self).top_cost(),
        ensures
            final(self).moved(old(self), res, 1),
            res matches Ok(Step::True) ==> old(self).cleared(id.spec_index() as int),
            res matches Ok(Step::Go) ==> false,
            old(self).fpre(fl) ==> final(self).fpost(old(self), res, fl),
            old(self).gpre(gt) && !(node.kind is Concat) && !(node.kind is Group) && !(node.kind is Capture) ==> final(self).gpost(old(self), res, gt),
    {
        let ghost w0 = *self;
        let ghost flat = self.fpre(fl);
        let ghost gon = self.gpre(gt) && !(node.kind is Concat) && !(node.kind is Group) && !(node.kind is Capture);
        proof {
            if flat {
                self.lemma_enter_item(id, fl);
            }
            if gon {
                self.lemma_genter_facts(gt, id);
            }
        }
        proof {
            // `$`'s newline convention's newlines are vertical spaces.
            if gon && node.kind is Assertion {
                assert(self.ir.nodes@[id.spec_index() as int] == *node);
            }
        }
        let Some(next) = item(self.cx, node) else {
            return Ok(Step::False);
        };
        let out = self.compared(next, false, Cursor::Leave(id));
        proof {
            if flat {
                self.lemma_enter_flat(&w0, out, id, fl, next, tok_of(node.kind), false);
            }
            if gon && !(node.kind is Assertion) {
                let nt = cg_pcre2_syntax::subset::ntok(*node);
                self.lemma_gcompared(&w0, out, gt, next, nt, apart(gt->Some_0, nt));
            }
            assert(describes(self.ir, self.cx.width, &self.ir.nodes@[id.spec_index() as int], next));
        }
        out
    }

    /// Compares the base with the next item; if they are disjoint and the
    /// next item may match nothing, the walk goes on at `then`.
    fn compared(&mut self, next: Item<'_>, may_be_empty: bool, then: Cursor) -> (r: Result<
        Step,
        CompileError,
    >)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, then),
            cost(&old(self).tree, old(self).ir, then) < old(self).top_cost(),
        ensures
            final(self).moved(old(self), r, 1),
            r matches Ok(Step::True) ==> !may_be_empty && (old(self).base matches Some((b, _)) && passed(
                b,
                next,
                max_of(old(self).ir, old(self).cx.width),
            )),
            r matches Ok(Step::Go) ==> may_be_empty && (old(self).base matches Some((b, _)) && passed(
                b,
                next,
                max_of(old(self).ir, old(self).cx.width),
            ))
                && extends(old(self).stack@, final(self).stack@, seq![(spot(then), old(self).stack@.last().entered)]),
            match old(self).base { Some((b, _)) => sshape(b) && sshape(next) ==> {
                &&& r is Ok
                &&& (r matches Ok(Step::False)) == !sapart(b, next)
                &&& r matches Ok(Step::True) ==> !may_be_empty && final(self).stack@ == old(self).stack@
                &&& sapart(b, next) && !may_be_empty ==> (r matches Ok(Step::True))
                &&& sapart(b, next) && may_be_empty ==> (r matches Ok(Step::Go) && final(self).stack@ == old(self).stack@.update(
                    old(self).stack@.len() - 1,
                    Frame { cursor: then, ..old(self).stack@.last() },
                ))
            },
            None => true },
            match old(self).base { Some((b, _)) => sshape(b) && doll_it(next) && !may_be_empty ==> {
                &&& r is Ok
                &&& (r matches Ok(Step::False)) == !idoll(b)
            },
            None => true },
    {
        let Some((base, _)) = self.base else {
            return Err(internal());
        };
        let max = max_char_for(self.cx.ir.options.compile & UTF != 0, self.cx.width);
        if !compare(base, next, max, &mut self.scripts) {
            return Ok(Step::False);
        }
        if !may_be_empty {
            return Ok(Step::True);
        }
        self.go(then)
    }

    /// Enters group `id` (`OP_BRA`, `OP_CBRA` or `OP_ONCE`): every branch
    /// but the last is checked in its own call, then this frame goes on
    /// into the last branch. Every branch's frame has entered the group:
    /// upstream starts the other branches' calls with `entered_a_group`
    /// false, so one could stop at the end of its own atomic group
    /// (`a+(?>b?|c)a` on `aa`). The other branches' frames are
    /// [`Walker::spawn_branches`]'s.
    // Its proof uses 17.5M on its own prover, 58% of the default limit;
    // the raised limit (verus/RLIMIT) is kept for its margin.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    fn enter_group(&mut self, id: NodeId) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, Cursor::Enter(id)),
            cross(old(self).ir, id.spec_index() as int) + beyond(
                &old(self).tree,
                old(self).ir,
                id.spec_index() as int,
            ) <= old(self).top_cost(),
        ensures
            r matches Ok(s) ==> s is Go,
            final(self).moved(old(self), r, base(old(self).ir)),
            old(self).ir.nodes@[id.spec_index() as int].kind is Group || old(self).ir.nodes@[id.spec_index() as int].kind is Capture
                ==> crate::compile::subset::heap_err(r),
            r is Ok ==> extends(
                old(self).stack@,
                final(self).stack@,
                group_entry(old(self).ir, id.spec_index() as int, old(self).stack@.last().entered),
            ),
    {
        let ghost x = id.spec_index() as int;
        let ghost b = base(self.ir);
        let ghost w0 = *self;
        let child = match &self.node(id)?.kind {
            NodeKind::Group(c) | NodeKind::Atomic(c) | NodeKind::Capture { child: c, .. } => *c,
            _ => return Err(internal()),
        };
        let ghost c = child.spec_index() as int;
        proof {
            lemma_kid(&self.tree, self.ir, x, 0);
            assert(rest(self.ir, kids(&self.ir.nodes@[x].kind), 1, x) == 0);
        }
        let single = [child];
        let branches: &[NodeId] = match &self.node(child)?.kind {
            NodeKind::Alternation(items) => items.as_slice(),
            _ => &single,
        };
        proof {
            if let NodeKind::Alternation(items) = &self.ir.nodes@[c].kind {
                assert(branches@ == items@);
                lemma_fan(self.ir.nodes@, self.ir.nodes@.len() as int, c);
            } else {
                assert(branches@ == seq![child]);
            }
        }
        let Some((&last, others)) = branches.split_last() else {
            return self.go(Cursor::Leave(child));
        };
        proof {
            let n = branches@.len() as int;
            if let NodeKind::Alternation(items) = &self.ir.nodes@[c].kind {
                lemma_kid(&self.tree, self.ir, c, n - 1);
                lemma_rest_ge(self.ir, items@, 0, c, n - 1);
                assert(cross(self.ir, c) >= 3 + cross(self.ir, last.spec_index() as int));
                assert(beyond(&self.tree, self.ir, last.spec_index() as int) == 2 + beyond(&self.tree, self.ir, x));
                assert forall|j: int| 0 <= j < others@.len() implies placed(
                    &self.tree,
                    self.ir,
                    Cursor::Enter(#[trigger] others@[j]),
                ) by {
                    lemma_kid(&self.tree, self.ir, c, j);
                }
            }
            assert(others@.len() + 2 <= b);
            assert(cross(self.ir, last.spec_index() as int) + beyond(&self.tree, self.ir, last.spec_index() as int) + 2 <= w0.top_cost());
        }
        let ghost s0 = self.stack@;
        let top = self.top()?;
        top.cursor = Cursor::Enter(last);
        top.entered = true;
        proof {
            lemma_load_update(&self.tree, self.ir, s0, b, self.stack@.last());
            let c1 = cost(&self.tree, self.ir, Cursor::Enter(last));
            let c0 = w0.top_cost();
            assert(c1 * b + 2 * b <= c0 * b) by (nonlinear_arith)
                requires
                    c1 + 2 <= c0,
            ;
            assert(self.load() + 2 * b <= w0.load());
            assert forall|i: int| 0 <= i < self.stack@.len() implies placed(
                &self.tree,
                self.ir,
                (#[trigger] self.stack@[i]).cursor,
            ) by {
                assert(i < s0.len() - 1 ==> self.stack@[i] == s0[i]);
            }
        }
        let ghost first = (Spot::Enter(last.spec_index() as int), true);
        let ghost mut ts = seq![first];
        proof {
            let n = s0.len() as int;
            assert(state(self.stack@[n - 1]) == ts[0]);
            assert forall|i: int| 0 <= i < n - 1 implies #[trigger] self.stack@[i] == s0[i] by {}
            assert(ts.contains(state(self.stack@[n - 1])));
            assert(extends(s0, self.stack@, ts));
        }
        let ghost ge = group_entry(w0.ir, x, s0.last().entered);
        proof {
            assert(branches@.last() == last);
            assert(others@ =~= branches@.drop_last());
            assert(ge[0] == first);
        }
        if self.stack.try_reserve(others.len()).is_err() {
            return Err(heap());
        }
        proof {
            assert forall|j: int| 0 <= j < others@.len() implies #[trigger] ge[j + 1] == (Spot::Enter(others@[j].spec_index() as int), true) by {
                assert(others@[j] == branches@[j]);
            }
        }
        self.spawn_branches(others, Ghost(s0), Ghost(first), Ghost(ge), Ghost(w0), Ghost(b))?;
        Ok(Step::Go)
    }

    /// [`Walker::enter_group`]'s frames for the group's branches `others`
    /// but the last, which its own frame goes on into: one each, pushed
    /// from the last back, so the frames hold every state of the group's
    /// entry `ge` (`first`, the last branch's start, held already). In a
    /// prover of its own.
    #[verifier::spinoff_prover]
    fn spawn_branches(
        &mut self,
        others: &[NodeId],
        Ghost(s0): Ghost<Seq<Frame>>,
        Ghost(first): Ghost<(Spot, bool)>,
        Ghost(ge): Ghost<Seq<(Spot, bool)>>,
        Ghost(w0): Ghost<Self>,
        Ghost(b): Ghost<nat>,
    ) -> (r: Result<(), CompileError>)
        requires
            old(self).inv(),
            old(self).same(&w0),
            old(self).load() + 2 * b <= w0.load(),
            ge.len() == others@.len() + 1,
            ge[0] == first,
            extends(s0, old(self).stack@, seq![first]),
            forall|j: int| 0 <= j < others@.len() ==> #[trigger] ge[j + 1] == (Spot::Enter(others@[j].spec_index() as int), true),
            forall|j: int| 0 <= j < others@.len() ==> placed(&old(self).tree, old(self).ir, Cursor::Enter(#[trigger] others@[j])),
        ensures
            final(self).inv(),
            final(self).same(&w0),
            r is Ok ==> final(self).load() + 2 * b <= w0.load() + others@.len(),
            r is Ok ==> extends(s0, final(self).stack@, ge),
            crate::compile::subset::heap_err(r),
    {
        let ghost mut ts = seq![first];
        proof {
            assert(ts.contains(first)) by {
                assert(ts[0] == first);
            }
            assert forall|j: int| 0 <= j < ts.len() implies ge.contains(#[trigger] ts[j]) by {
                assert(ge[0] == first);
            }
        }
        let mut k = others.len();
        while k > 0
            invariant
                k <= others@.len(),
                self.inv(),
                self.same(&w0),
                self.load() + 2 * b <= w0.load() + (others@.len() - k),
                extends(s0, self.stack@, ts),
                ts.contains(first),
                forall|j: int| k <= j < others@.len() ==> ts.contains((Spot::Enter(#[trigger] others@[j].spec_index() as int), true)),
                forall|j: int| 0 <= j < ts.len() ==> ge.contains(#[trigger] ts[j]),
                ge.len() == others@.len() + 1,
                ge[0] == first,
                forall|j: int| 0 <= j < others@.len() ==> #[trigger] ge[j + 1] == (Spot::Enter(others@[j].spec_index() as int), true),
                forall|j: int| 0 <= j < others@.len() ==> placed(&self.tree, self.ir, Cursor::Enter(#[trigger] others@[j])),
            decreases k,
        {
            k -= 1;
            if let Some(&o) = others.get(k) {
                let ghost s1 = self.stack@;
                self.spawn(Cursor::Enter(o), true)?;
                proof {
                    let f = Frame { cursor: Cursor::Enter(o), entered: true, started: false };
                    lemma_extends_push(s0, s1, ts, f);
                    let t0 = ts;
                    ts = ts.push(state(f));
                    assert(ts[t0.len() as int] == state(f));
                    assert forall|j: int| k <= j < others@.len() implies ts.contains(
                        (Spot::Enter(#[trigger] others@[j].spec_index() as int), true),
                    ) by {
                        if j > k {
                            let i = choose|i: int| 0 <= i < t0.len() && t0[i] == (Spot::Enter(others@[j].spec_index() as int), true);
                            assert(ts[i] == t0[i]);
                        }
                    }
                    let i = choose|i: int| 0 <= i < t0.len() && t0[i] == first;
                    assert(ts[i] == t0[i]);
                    assert(ge[k + 1] == state(f));
                    assert forall|j: int| 0 <= j < ts.len() implies ge.contains(#[trigger] ts[j]) by {
                        if j < t0.len() {
                            assert(ts[j] == t0[j]);
                        } else {
                            assert(ts[j] == ge[k + 1]);
                        }
                    }
                }
            }
        }
        proof {
            assert forall|j: int| 0 <= j < ge.len() implies ts.contains(#[trigger] ge[j]) by {
                if j > 0 {
                    let i = j - 1;
                    assert(ge[i + 1] == (Spot::Enter(others@[i].spec_index() as int), true));
                }
            }
            lemma_extends_sub(s0, self.stack@, ts, ge);
        }
        Ok(())
    }

    /// The walk reaches the end of `id`.
    #[verifier::spinoff_prover]
    fn leave(&mut self, id: NodeId, entered: bool, Ghost(fl): Ghost<Option<(int, Tok)>>, Ghost(gt): Ghost<Option<Tok>>) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            old(self).stack@.last().cursor == Cursor::Leave(id),
            old(self).stack@.last().entered == entered,
        ensures
            old(self).gpre(gt) ==> final(self).gpost(old(self), r, gt),
            final(self).moved(old(self), r, 1),
            result_ok(old(self), final(self).stack@, r, leave_next(old(self).ir, &old(self).tree, id.spec_index() as int, entered)),
            old(self).fpre(fl) ==> final(self).fpost(old(self), r, fl),
    {
        let ghost w0 = *self;
        let ghost flat = self.fpre(fl);
        proof {
            assert(placed(&self.tree, self.ir, self.stack@[self.stack@.len() - 1].cursor));
            reveal(Walker::fpre);
            if flat {
                self.lemma_leave_facts(id, fl->Some_0.0, fl->Some_0.1);
            }
        }
        let ghost gon = self.gpre(gt);
        proof {
            if gon {
                let y = id.spec_index() as int;
                if y < self.ir.nodes@.len() - 1 {
                    gwalk::lemma_gpar_kind(self.ir.nodes@, y);
                    let p = gwalk::gpar(self.ir.nodes@, y);
                    if p < self.ir.nodes@.len() - 1 {
                        assert(self.tree.parent@[p] == gwalk::gpar(self.ir.nodes@, p));
                    }
                }
            }
        }
        let Some(pid) = self.tree.parent(id) else {
            // The end of the pattern (after the outer group's `OP_KET`).
            let out = if self.greedy() {
                Step::True
            } else {
                Step::False
            };
            proof {
                if flat {
                    reveal(Walker::fpost);
                    self.lemma_leave_end(&w0, Ok(out), fl->Some_0.0, fl->Some_0.1);
                }
            }
            return Ok(out);
        };
        let parent = self.node(pid)?;
        proof {
            lemma_up(&self.tree, self.ir, id.spec_index() as int);
        }
        match &parent.kind {
            NodeKind::Concat(_) => match self.tree.next(id) {
                Some(next) => {
                    proof {
                        lemma_next(&self.tree, self.ir, id.spec_index() as int, next);
                    }
                    let out = self.go(Cursor::Enter(next));
                    proof {
                        if flat {
                            reveal(Walker::fpost);
                            self.lemma_go_flat(&w0, out, fl->Some_0.0, fl->Some_0.1, Cursor::Enter(next));
                        }
                    }
                    out
                },
                None => {
                    let out = self.go(Cursor::Leave(pid));
                    proof {
                        if flat {
                            reveal(Walker::fpost);
                            NodeId::lemma_index(pid, self.ir.root.spec_index() as usize);
                            NodeId::lemma_index(self.ir.root, self.ir.root.spec_index() as usize);
                            self.lemma_go_flat(&w0, out, fl->Some_0.0, fl->Some_0.1, Cursor::Leave(pid));
                        }
                    }
                    out
                },
            },
            // `OP_ALT`: skip to the end of the group.
            NodeKind::Alternation(_) => self.go(Cursor::Leave(pid)),
            NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Atomic(_) => {
                self.close_group(pid, entered)
            },
            NodeKind::Lookaround(l) => Ok(self.close_lookaround(l, entered)),
            NodeKind::ScanSubstring { .. } => self.other_ket(pid, entered),
            NodeKind::Conditional(c) => {
                if id == c.yes || Some(id) == c.no {
                    self.other_ket(pid, entered)
                } else {
                    Ok(Step::False)
                }
            },
            NodeKind::ScriptRun { atomic, .. } => {
                if !self.greedy() {
                    return Ok(Step::False);
                }
                // An atomic script run has `OP_ONCE` inside `OP_SCRIPT_RUN`.
                if *atomic {
                    return Ok(
                        if entered {
                            Step::False
                        } else {
                            Step::True
                        },
                    );
                }
                // A script run may need to backtrack unless the repeated
                // item is a character.
                if !matches!(self.base, Some((Item::Chars { .. }, _))) {
                    return Ok(Step::False);
                }
                self.other_ket(pid, entered)
            },
            _ => Ok(Step::False),
        }
    }

    /// `OP_KET` of a group upstream's rules pass over (a conditional, a
    /// script run, a scan substring): on from after the group. Unless the
    /// group is copied or looped (repeated more than once), where the walk
    /// stops.
    fn other_ket(&mut self, gid: NodeId, entered: bool) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, Cursor::Leave(gid)),
            beyond(&old(self).tree, old(self).ir, gid.spec_index() as int) < old(self).top_cost(),
            old(self).stack@.last().entered == entered,
        ensures
            final(self).moved(old(self), r, 1),
            result_ok(old(self), final(self).stack@, r, other_next(old(self).ir, &old(self).tree, gid.spec_index() as int, entered)),
    {
        if !self.greedy() {
            return Ok(Step::False);
        }
        let after = match self.tree.parent(gid) {
            Some(p) => {
                proof {
                    lemma_up(&self.tree, self.ir, gid.spec_index() as int);
                }
                match &self.node(p)?.kind {
                // A possessive `?+` or `{1}+` puts the group in `OP_ONCE`.
                NodeKind::Repeat(r) if r.max.is_some_and(|m: u32| m <= 1) => {
                    if matches!(r.greed, Greed::Possessive) {
                        return Ok(
                            if entered {
                                Step::False
                            } else {
                                Step::True
                            },
                        );
                    }
                    p
                },
                NodeKind::Repeat(_) => return Ok(Step::False),
                _ => gid,
            }
            },
            None => gid,
        };
        self.go(Cursor::Leave(after))
    }

    fn always_consumes(&self, id: NodeId) -> bool {
        self.consumes.get(id.index()).copied().unwrap_or(false)
    }

    /// The end of a lookaround's body.
    fn close_lookaround(&self, l: &Lookaround, entered: bool) -> (r: Step)
        ensures
            !(r is Go),
    {
        // Non-atomic assertions, and a non-greedy repeat at any group end,
        // are never possessified.
        if !self.greedy() || !l.atomic {
            return Step::False;
        }
        // A variable-length lookbehind (`OP_VREVERSE` in some branch) must
        // keep its last repeat; so must one upstream never measured.
        if l.direction == cg_pcre2_syntax::ir::LookDirection::Behind {
            let mut variable = l.length.is_none();
            let mut k: usize = 0;
            while !variable && k < l.branches.len()
                decreases l.branches.len() - k,
            {
                let b = &l.branches[k];
                variable = b.min != b.max;
                k += 1;
            }
            if variable {
                return Step::False;
            }
        }
        if entered {
            Step::False
        } else {
            Step::True
        }
    }

    /// The end of group `gid`: upstream's `OP_KET` (or `OP_KETRMAX`,
    /// `OP_KETRPOS`, depending on how the group is repeated).
    #[verifier::spinoff_prover]
    fn close_group(&mut self, gid: NodeId, entered: bool) -> (r: Result<Step, CompileError>)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, Cursor::Leave(gid)),
            beyond(&old(self).tree, old(self).ir, gid.spec_index() as int) < old(self).top_cost(),
            old(self).stack@.last().entered == entered,
        ensures
            (old(self).ir.nodes@[gid.spec_index() as int].kind is Group || (old(self).ir.nodes@[gid.spec_index() as int].kind is Capture
                && !old(self).ir.facts.has_recursion)) && (old(self).tree.parent@[gid.spec_index() as int] == usize::MAX
                || !(old(self).ir.nodes@[old(self).tree.parent@[gid.spec_index() as int] as int].kind is Repeat)
                || old(self).ir.nodes@[old(self).tree.parent@[gid.spec_index() as int] as int].kind->Repeat_0.max == Some(1u32)) ==> r is Ok && ((r matches Ok(
                Step::False,
            )) == !(old(self).base matches Some((_, g)) && g)),
            final(self).moved(old(self), r, 1),
            result_ok(old(self), final(self).stack@, r, close_next(old(self).ir, &old(self).tree, gid.spec_index() as int, entered)),
    {
        let group = self.node(gid)?;
        let capture = matches!(group.kind, NodeKind::Capture { .. });
        let atomic = matches!(group.kind, NodeKind::Atomic(_));
        let repeat = match self.tree.parent(gid) {
            Some(p) => {
                proof {
                    lemma_up(&self.tree, self.ir, gid.spec_index() as int);
                }
                match &self.node(p)?.kind {
                    NodeKind::Repeat(r) => Some((p, *r)),
                    _ => None,
                }
            },
            None => None,
        };
        let Some((rid, r)) = repeat else {
            return self.ket(gid, capture, atomic, entered);
        };
        match r.max {
            // `OP_SKIPZERO`: never run.
            Some(0) => self.ket(rid, capture, atomic, entered),
            None => {
                // `OP_KETRMAX`/`OP_KETRMIN`: what follows an iteration
                // varies. `*+` and `++` use `OP_BRAPOS` (an atomic group
                // too) and end with `OP_KETRPOS`.
                if !matches!(r.greed, Greed::Possessive) || r.min > 1 {
                    return Ok(Step::False);
                }
                self.ket(rid, capture, false, entered)
            },
            Some(max) => {
                // Copies of the group, each ending with `OP_KET`. All but
                // the last are followed by another copy; the IR has one
                // node for every copy, so check both.
                if !self.greedy() || (capture && self.ir.facts.has_recursion) {
                    return Ok(Step::False);
                }
                if atomic {
                    return Ok(
                        if entered {
                            Step::False
                        } else {
                            Step::True
                        },
                    );
                }
                let then = if matches!(r.greed, Greed::Possessive) {
                    // The copies are inside `OP_ONCE`.
                    Cursor::Done(!entered)
                } else {
                    Cursor::Leave(rid)
                };
                let ghost s0 = self.stack@;
                let ghost c0 = self.top_cost();
                self.top()?.cursor = then;
                proof {
                    let b = base(self.ir);
                    lemma_load_update(&self.tree, self.ir, s0, b, self.stack@.last());
                    let c1 = cost(&self.tree, self.ir, then);
                    assert(c1 * b + b <= c0 * b) by (nonlinear_arith)
                        requires
                            c1 < c0,
                    ;
                    assert forall|i: int| 0 <= i < self.stack@.len() implies placed(
                        &self.tree,
                        self.ir,
                        (#[trigger] self.stack@[i]).cursor,
                    ) by {
                        assert(i < s0.len() - 1 ==> self.stack@[i] == s0[i]);
                    }
                    let n = s0.len() as int;
                    assert(state(self.stack@[n - 1]) == (spot(then), entered));
                    assert forall|i: int| 0 <= i < n - 1 implies #[trigger] self.stack@[i] == s0[i] by {}
                    assert(seq![(spot(then), entered)][0] == state(self.stack@[n - 1]));
                    assert(extends(s0, self.stack@, seq![(spot(then), entered)]));
                }
                if max >= 2 {
                    let ghost s1 = self.stack@;
                    self.spawn(Cursor::Enter(gid), entered)?;
                    proof {
                        lemma_extends_push(
                            s0,
                            s1,
                            seq![(spot(then), entered)],
                            Frame { cursor: Cursor::Enter(gid), entered, started: false },
                        );
                        assert(seq![(spot(then), entered)].push((Spot::Enter(gid.spec_index() as int), entered))
                            =~= seq![(spot(then), entered), (Spot::Enter(gid.spec_index() as int), entered)]);
                    }
                }
                Ok(Step::Go)
            },
        }
    }

    /// `OP_KET` of a group, then on from `after`.
    fn ket(&mut self, after: NodeId, capture: bool, atomic: bool, entered: bool) -> (r: Result<
        Step,
        CompileError,
    >)
        requires
            old(self).ready(),
            placed(&old(self).tree, old(self).ir, Cursor::Leave(after)),
            beyond(&old(self).tree, old(self).ir, after.spec_index() as int) < old(self).top_cost(),
            old(self).stack@.last().entered == entered,
        ensures
            final(self).moved(old(self), r, 1),
            result_ok(old(self), final(self).stack@, r, ket_next(after.spec_index() as int, atomic, entered)),
            (!capture || !old(self).ir.facts.has_recursion) && !atomic ==> r is Ok && ((r matches Ok(Step::False)) == !(old(self).base matches Some((_, g)) && g)),
    {
        if !self.greedy() {
            return Ok(Step::False);
        }
        // A capture may be called by a recursion, which returns to
        // somewhere else.
        if capture && self.ir.facts.has_recursion {
            return Ok(Step::False);
        }
        if atomic {
            return Ok(
                if entered {
                    Step::False
                } else {
                    Step::True
                },
            );
        }
        self.go(Cursor::Leave(after))
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::Rewalk;

    /// A frame above the bottom of the stack allocates the table and is
    /// recorded: once it passes, a frame dropped as seen at its slot
    /// counts the one call its walk took (#2277).
    #[test]
    fn rewalk_counts_a_passed_frame_above_the_bottom() {
        let mut rw = Rewalk::new(2);
        assert!(rw.started(0, Some(0)).is_ok());
        assert!(rw.started(1, Some(1)).is_ok());
        rw.close(1);
        rw.seen(Some(1));
        assert_eq!(rw.extra, 1);
    }

    /// A walk that starts only its bottom frame allocates no table.
    #[test]
    fn rewalk_bottom_frame_allocates_nothing() {
        let mut rw = Rewalk::new(2);
        assert!(rw.started(0, Some(0)).is_ok());
        assert!(rw.cost.is_empty());
        assert!(rw.open.is_empty());
        rw.close(0);
        rw.seen(Some(0));
        assert_eq!(rw.extra, 0);
    }
}
