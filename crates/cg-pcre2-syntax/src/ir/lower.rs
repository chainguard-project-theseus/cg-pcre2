//! Lowering an [`Ast`] to an [`Ir`] (design 4.1).
//!
//! Two passes walk the AST in pattern order with an explicit stack
//! ([`Walker`]), mirroring upstream's phases:
//!
//! 1. Numbering, upstream's parse phase: group numbers (`(?|` rewinds the
//!    count for each branch) and names. `ERROR_TOO_MANY_CAPTURES` and the
//!    name errors come from here, so they win over the errors of pass 2.
//!    (The parser makes the same name checks where upstream's does, so for
//!    a parsed pattern a name error also wins over a later syntax error.)
//! 2. Building, upstream's compile phase: every reference is resolved
//!    against the final numbering, so forward references work. Checks that
//!    upstream makes when a group starts (its condition, a scan-substring
//!    list) run when the walk enters the group; nodes are built when it
//!    leaves them, children first.
//!
//! Upstream checks lookbehind lengths between its parse and compile phases,
//! and compiles twice (a length pass, then the real one). So the errors of
//! pass 2 come in three tiers, and a later tier only reports when the
//! earlier ones found nothing (design 4.1):
//!
//! - errors upstream raises while parsing (a relative reference out of
//!   range, an unknown property, a failed allocation) are returned at once;
//! - then the lookbehind check runs ([`lookbehind::check`]);
//! - then the first compile-phase error in pattern order: a reference to a
//!   group that does not exist (`ERROR_BAD_SUBPATTERN_REFERENCE`),
//!   `(?(Rdigits)` past the largest group number
//!   (`ERROR_SUBPATTERN_NUMBER_TOO_BIG`), and `\K` inside an assertion
//!   without `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`
//!   (`ERROR_BACKSLASH_K_IN_LOOKAROUND`, at the end of the pattern);
//! - then the errors of upstream's real compile pass: a conditional group
//!   with too many branches (`ERROR_TOO_MANY_CONDITION_BRANCHES`,
//!   `ERROR_DEFINE_TOO_MANY_BRANCHES`).
//!
//! Pass 2 records the last two tiers and keeps building, so the lookbehind
//! check sees the whole pattern. A backreference or call to a missing group
//! inside a lookbehind is that check's error, as upstream.
//!
//! Error offsets are upstream's. Some come from where upstream's parser
//! stood when it recorded a reference (after the digits of `(?2)`, for
//! example), which the AST does not keep; those are recomputed from the
//! pattern text ([`LowerOptions::pattern`]). The too-many-branches errors
//! are at the running offset of upstream's `compile_branch()`: the offset
//! the last item of the enclosing branch that carries one recorded (see
//! [`Builder::offsets`]).

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use alloc::{boxed::Box, vec::Vec};

use super::names::NameCollector;
use super::{
    Anchor, CaselessChar, ClassShape, Condition, Conditional, Facts, Ir, Limits, Lookaround,
    NameTable, Node, NodeId, NodeKind, Recurse, Repeat, Verb, case, class, lookbehind,
};
use crate::Width;
use crate::ast::{
    self, Assertion, Ast, CharType, ClassItem, Greed, GroupKind, LookDirection, OptionBits,
    Reference, Span, StartItemKind, VerbKind,
};
use crate::codes;
use crate::parse::{
    BSR_UNICODE, MAX_GROUP_NUMBER, NEWLINE_LF, ParseError, opt, try_push, try_two, xopt,
};
use crate::tables::Tables;
use vstd::prelude::*;

verus! {

/// The PCRE2 release whose `(?(VERSION...)` conditions cg-pcre2 answers.
const VERSION_MAJOR: u32 = 10;
const VERSION_MINOR: u32 = 49;

/// The compile settings lowering needs besides the AST.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LowerOptions<'p> {
    /// The pattern the AST was parsed from. Lowering reads it only to put
    /// error offsets where upstream does; offsets are clamped to its
    /// length. A 16- or 32-bit pattern is passed one byte per code unit,
    /// a unit above 0xff as 0xff (which is no syntax character), so the
    /// offsets stay in code units.
    pub pattern: &'p [u8],
    /// The compile context's newline convention (`PCRE2_NEWLINE_*`).
    pub newline: u32,
    /// The compile context's `\R` convention (`PCRE2_BSR_*`).
    pub bsr: u32,
    /// The compile context's `max_varlookbehind`.
    pub max_varlookbehind: u32,
    /// The width of the library the pattern is compiled for (design 4.9):
    /// the non-UTF character range, and so the class sets and case
    /// folding above 255 (`ir/class.rs`, `ir/case.rs`), and whether `\C`
    /// may be in a UTF lookbehind.
    pub width: Width,
}

impl<'p> LowerOptions<'p> {
    /// The defaults of upstream's compile context, for `pattern`.
    pub fn new(pattern: &'p [u8]) -> LowerOptions<'p> {
        LowerOptions {
            pattern,
            newline: NEWLINE_LF,
            bsr: BSR_UNICODE,
            // PCRE2_DEFAULT_MAX_VARLOOKBEHIND
            max_varlookbehind: 255,
            width: Width::W8,
        }
    }
}

/// Lowers `ast` to the IR: resolves group numbers, names and references,
/// option-dependent meanings, classes and the pattern-level facts (module
/// documentation). Errors carry upstream's compile error code and offset.
pub fn lower(ast: &Ast, opts: &LowerOptions<'_>) -> (r: Result<Ir, ParseError>)
    ensures
        r matches Ok(ir) ==> ir.wf(),
        r matches Ok(ir) ==> super::sets_wf(ir.nodes@),
        // No IR node has two parents: PW5's sizes are in the arena's
        // length (`tree`).
        r matches Ok(ir) ==> super::tree(ir.nodes@),
        r matches Ok(ir) ==> (crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::rseq_lowered(
            &ir,
            ast,
            opts.newline,
            opts.bsr,
        )),
        r matches Ok(ir) ==> (crate::subset::ast_is_seq(ast) && opts.width == Width::W8 ==> {
            &&& crate::subset::ir_is_seq(&ir)
            &&& crate::subset::ir_seq_toks(&ir) == crate::subset::ast_seq_toks(ast)
            &&& crate::subset::ir_seq_facts(&ir)
            &&& ir.options == ast.options
            &&& ir.newline == opts.newline
            &&& ir.bsr == opts.bsr
        }),
{
    lower_with_tables(ast, opts, None)
}

/// [`lower`] with the character tables in force: a 1088-byte block in
/// upstream's layout (`pcre2_maketables`, `pcre2_set_character_tables`),
/// or `None` for the built-in C-locale tables. The tables decide `\d`,
/// `\s`, `\w` and the POSIX classes outside UCP mode, and the other case
/// of a caseless character below 256 (`crate::tables`).
pub fn lower_with_tables(
    ast: &Ast,
    opts: &LowerOptions<'_>,
    tables: Option<&[u8]>,
) -> (r: Result<Ir, ParseError>)
    ensures
        r matches Ok(ir) ==> ir.wf(),
        r matches Ok(ir) ==> super::sets_wf(ir.nodes@),
        r matches Ok(ir) ==> super::tree(ir.nodes@),
        r matches Ok(ir) ==> (crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::rseq_lowered(
            &ir,
            ast,
            opts.newline,
            opts.bsr,
        )),
        r matches Ok(ir) ==> (crate::subset::ast_is_seq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) ==> {
            &&& crate::subset::ir_is_seq(&ir)
            &&& crate::subset::ir_seq_toks(&ir) == crate::subset::ast_seq_toks(ast)
            &&& crate::subset::ir_seq_facts(&ir)
            &&& ir.options == ast.options
            &&& ir.newline == opts.newline
            &&& ir.bsr == opts.bsr
        }),
        crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::heap_only(r),
        crate::subset::ast_is_seq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) ==> crate::subset::heap_only(r),
        r matches Ok(ir) ==> (crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables)
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::gseq_lowered(
            &ir,
            ast,
            opts.newline,
            opts.bsr,
        )),
        crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables)
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::heap_only(r),
{
    lower_found(ast, opts, tables).0
}

/// Where upstream 10.49 finds the error [`lower_found`] returns (module
/// documentation): before its compile pass, at its place in the compile
/// pass, or in the real compile pass. A recursion guard is called only
/// in the compile passes (`compile_regex()`), so the compile driver
/// calls it for the groups upstream reaches first (#1757).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// No error, or one of parsing or the lookbehind check.
    Parse,
    /// The first compile-phase error, found where upstream's length pass
    /// stands in pattern order: a reference to a group that does not
    /// exist, `(?(Rdigits)` too big, or `\K` in an assertion (found at
    /// the `\K`, reported at the pattern's end).
    Compile,
    /// An error of the real compile pass, after the length pass compiled
    /// every group.
    RealCompile,
}

/// [`lower_with_tables`], and where upstream finds its error
/// ([`Found`]).
#[verifier::spinoff_prover]
pub fn lower_found(
    ast: &Ast,
    opts: &LowerOptions<'_>,
    tables: Option<&[u8]>,
) -> (r: (Result<Ir, ParseError>, Found))
    ensures
        !(r.1 is Parse) ==> r.0 is Err,
        r.0 matches Ok(ir) ==> ir.wf(),
        r.0 matches Ok(ir) ==> super::sets_wf(ir.nodes@),
        // No IR node has two parents: PW5's sizes are in the arena's
        // length (`tree`).
        r.0 matches Ok(ir) ==> super::tree(ir.nodes@),
        r.0 matches Ok(ir) ==> (crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::rseq_lowered(
            &ir,
            ast,
            opts.newline,
            opts.bsr,
        )),
        r.0 matches Ok(ir) ==> (crate::subset::ast_is_seq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) ==> {
            &&& crate::subset::ir_is_seq(&ir)
            &&& crate::subset::ir_seq_toks(&ir) == crate::subset::ast_seq_toks(ast)
            &&& crate::subset::ir_seq_facts(&ir)
            &&& ir.options == ast.options
            &&& ir.newline == opts.newline
            &&& ir.bsr == opts.bsr
        }),
        crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::heap_only(r.0),
        crate::subset::ast_is_seq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) ==> crate::subset::heap_only(r.0),
        r.0 matches Ok(ir) ==> (crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables)
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::gseq_lowered(
            &ir,
            ast,
            opts.newline,
            opts.bsr,
        )),
        crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables)
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::heap_only(r.0),
{
    proof {
        if crate::subset::ast_is_seq(ast) {
            crate::subset::lemma_ast_seq_rseq(ast);
        }
    }
    let ghost run = crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables) && crate::subset::pre_text(ast, opts.pattern@);
    let ghost grun = crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables)
        && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int);
    proof {
        if run {
            lemma_run_no_groups(ast);
        }
    }
    let tables = Tables::new(tables);
    // PW6: the walks' and builds' work, ghost (verus/theorems/PW6.md),
    // kept in a ledger: `cap` adds up the bounds of the passes run so
    // far, `left` what the walks started so far still allow, `emax` is
    // the larger name table a build used.
    let ghost p = opts.pattern@.len();
    let tracked mut m = Meter { n: 0, p: opts.pattern@.len(), e: 0 };
    let ghost mut emax: nat = 0;
    let ghost mut cap: int = 0;
    let ghost mut left: int = tb(ast) as int;
    let ghost mut walks: nat = 0;
    proof {
        lemma_ledger_start(ast, p);
    }
    let mut walker = match Walker::new(ast, opts) {
        Ok(w) => w,
        Err(err) => {
            proof {
                lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
            }
            return (Err(err), Found::Parse);
        },
    };
    proof {
        if run {
            lemma_run_walk_fresh(walker);
        }
    }
    // Pass 1 without a walk when it can be done in text order. That is
    // only taken as the answer if pass 2 then succeeds and walks every
    // group it numbered; otherwise both passes run as below.
    let mut built = None;
    let ghost n0 = m.n;
    let text = number_in_text_order(ast, opts, Tracked(&mut m));
    proof {
        // The numbering in text order, from the ledger's start.
        assert(m.n <= n0 + tb(ast));
        assert(tb(ast) <= left);
        assert(ledger(ast, p, n0, cap, left, walks, emax));
        lemma_ledger_spend(ast, p, n0, m.n, cap, left, walks, emax, tb(ast));
        cap = cap + tb(ast);
        left = left - tb(ast);
    }
    let text = match text {
        Ok(t) => t,
        Err(err) => {
            proof {
                lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
            }
            return (Err(err), Found::Parse);
        },
    };
    if let Some((numbering, numbered)) = text {
        let first_builder = match Builder::new(ast, opts, numbering, tables) {
            Ok(b) => b,
            Err(err) => {
                proof {
                    lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
                }
                return (Err(err), Found::Parse);
            },
        };
        proof {
            m.e = first_builder.names.spec_entries().len();
            lemma_ledger_walk(ast, p, m.n, cap, left, walks, emax, m.e);
            left = left + wbound(ast, p, m.e) + wk(ast);
            walks = walks + 1;
            emax = if m.e > emax { m.e } else { emax };
            lemma_wpot_fresh(walker, p, m.e);
        }
        let ghost n1 = m.n;
        let ghost w1 = walker;
        let ghost e1 = m.e;
        let ghost sa = first_builder.ast.start_items@.len();
        let first = first_builder.build(&mut walker, Tracked(&mut m));
        proof {
            assert(m.e == e1);
            assert(sa == ast.start_items@.len());
            assert(wpot(w1, p, e1) == wbound(ast, p, e1));
            assert(m.n <= n1 + wpot(w1, p, e1) + 1 + sa);
            assert(m.n <= n1 + (wbound(ast, p, m.e) + 1 + ast.start_items@.len()));
            assert(wbound(ast, p, m.e) + 1 + ast.start_items@.len() <= left);
            assert(ledger(ast, p, n1, cap, left, walks, emax));
            lemma_ledger_spend(ast, p, n1, m.n, cap, left, walks, emax, wbound(ast, p, m.e) + 1 + ast.start_items@.len());
            cap = cap + wbound(ast, p, m.e) + 1 + ast.start_items@.len();
            left = left - (wbound(ast, p, m.e) + 1 + ast.start_items@.len());
        }
        let mut taken = false;
        if let Ok(b) = first {
            let ghost n2 = m.n;
            let all = all_visited(&walker.visited, &numbered, Tracked(&mut m));
            proof {
                assert(m.n <= n2 + ast.nodes@.len());
                assert(ast.nodes@.len() <= left);
                assert(ledger(ast, p, n2, cap, left, walks, emax));
                lemma_ledger_spend(ast, p, n2, m.n, cap, left, walks, emax, ast.nodes@.len());
                cap = cap + ast.nodes@.len();
                left = left - ast.nodes@.len();
            }
            if all {
                built = Some(b);
                taken = true;
            }
        }
        if !taken {
            let ghost n3 = m.n;
            let restarted = walker.restart(Tracked(&mut m));
            proof {
                assert(m.n <= n3 + ast.nodes@.len());
                assert(ast.nodes@.len() <= left);
                assert(ledger(ast, p, n3, cap, left, walks, emax));
                lemma_ledger_spend(ast, p, n3, m.n, cap, left, walks, emax, ast.nodes@.len());
                cap = cap + ast.nodes@.len();
                left = left - ast.nodes@.len();
            }
            if let Err(err) = restarted {
                proof {
                    lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
                }
                return (Err(err), Found::Parse);
            }
        }
    }
    proof {
        if run {
            assert(built matches Some(b) ==> run_built(&b, ast, opts));
        }
        if grun {
            assert(built matches Some(b) ==> grun_built(&b, ast, opts));
        }
        if run || grun {
            assert(built is None ==> walker.ast == ast && walker.bracount == 0
                && walker.stack@ == seq![Work::Enter { id: ast.root, reset: false }]);
            assert(built is None ==> walker.visited@.len() == ast.nodes@.len()
                && forall|k: int| 0 <= k < walker.visited@.len() ==> !(#[trigger] walker.visited@[k]));
        }
        // PW6: a walk still to run starts afresh.
        assert(built is None ==> walker.ast == ast && walker.bracount == 0 && wfresh(walker));
        assert(walks <= 1 && m.p == p);
    }
    let built = match built {
        Some(b) => b,
        None => {
            // One walker for both passes: the second reuses its buffers.
            let tracked mut l = Ledger { cap, left, walks, emax };
            let second = number_then_build(ast, opts, tables, &mut walker, Tracked(&mut m), Tracked(&mut l));
            proof {
                cap = l.cap;
                left = l.left;
                walks = l.walks;
                emax = l.emax;
            }
            match second {
                Ok(b) => b,
                Err(err) => {
                    proof {
                        lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
                    }
                    return (Err(err), Found::Parse);
                },
            }
        }
    };
    proof {
        // PW6: one lowering's walks and builds, success or failure.
        lemma_ledger_end(ast, p, m.n, cap, left, walks, emax);
        assert(m.n <= lbound(ast, p, emax));
        // Each name table has at most an entry per name recorded, and a
        // numbering records at most `ncap(N)` (the ledger's `emax`).
        assert(m.n <= lbound(ast, p, ncap(ast.nodes@.len())));
    }
    proof {
        if run {
            assert(run_built(&built, ast, opts));
        }
        if grun {
            assert(grun_built(&built, ast, opts));
        }
    }
    // A deferred heap failure comes first (`defer` keeps it over any
    // other): the checks below would read the empty lists it left in
    // place (`group_copy`).
    if let Some(e) = &built.compile_error {
        if e.code == codes::ERROR_HEAP_FAILED {
            return (Err(ParseError { code: e.code, offset: e.offset }), Found::Compile);
        }
    }
    let mut ir = built.ir;
    if let Err(e) = lookbehind::check(&mut ir, opts, &built.bad_refs, &built.empty_classes) {
        return (Err(e), Found::Parse);
    }
    if let Some(e) = built.compile_error {
        return (Err(e), Found::Compile);
    }
    if let Some(e) = built.branch_error {
        return (Err(e), Found::RealCompile);
    }
    proof {
        if run {
            assert(crate::subset::rseq_lowered(&ir, ast, opts.newline, opts.bsr));
            if crate::subset::ast_is_seq(ast) {
                crate::subset::lemma_lowered_seq(&ir, ast, opts.newline, opts.bsr);
            }
        }
    }
    (Ok(ir), Found::Parse)
}

/// PW6's ledger ([`ledger`]) as a tracked value, for the passes
/// [`number_then_build`] runs.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
tracked struct Ledger {
    pub ghost cap: int,
    pub ghost left: int,
    pub ghost walks: nat,
    pub ghost emax: nat,
}

/// Pass 1 by a walk, then pass 2 with the same walker, its buffers
/// reused: what [`lower_with_tables`] does when the numbering in text
/// order is not taken. Its own function, out of `lower_with_tables`, to
/// keep that one within Verus's resource limit; the ledger `l` gets the
/// two walks' work.
#[verifier::spinoff_prover]
fn number_then_build<'a, 'p>(
    ast: &'a Ast,
    opts: &LowerOptions<'p>,
    tables: Tables<'p>,
    walker: &mut Walker<'a>,
    Tracked(m): Tracked<&mut Meter>,
    Tracked(l): Tracked<&mut Ledger>,
) -> (r: Result<Built, ParseError>)
    requires
        old(walker).ast == ast,
        old(walker).bracount == 0,
        wfresh(*old(walker)),
        old(m).p == opts.pattern@.len(),
        ledger(ast, old(m).p, old(m).n, old(l).cap, old(l).left, old(l).walks, old(l).emax),
        old(l).walks <= 1,
    ensures
        r matches Ok(b) ==> b.ir.wf() && super::sets_wf(b.ir.nodes@),
        r matches Ok(b) ==> super::tree(b.ir.nodes@),
        final(m).p == old(m).p,
        ledger(ast, old(m).p, final(m).n, final(l).cap, final(l).left, final(l).walks, final(l).emax),
        r matches Ok(b) ==> (crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables.block())
            && crate::subset::pre_text(ast, opts.pattern@) ==> run_built(&b, ast, opts)),
        crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables.block())
            && crate::subset::pre_text(ast, opts.pattern@) ==> crate::subset::heap_only(r),
        r matches Ok(b) ==> (crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables.block())
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> grun_built(&b, ast, opts)),
        crate::subset::ast_is_gseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables.block())
            && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::heap_only(r),
{
    let ghost run = crate::subset::ast_is_rseq(ast) && opts.width == Width::W8 && crate::subset::case_tables(ast, tables.block())
        && crate::subset::pre_text(ast, opts.pattern@);
    let ghost p = m.p;
    proof {
        reveal(wfresh);
        assert(gfresh(*walker) && walker.visited@.len() == ast.nodes@.len());
        if run {
            lemma_run_no_groups(ast);
            lemma_run_walk_fresh(*walker);
        }
    }
    proof {
        m.e = 0;
        lemma_ledger_walk(ast, p, m.n, l.cap, l.left, l.walks, l.emax, 0);
        l.left = l.left + wbound(ast, p, 0) + wk(ast);
        l.walks = l.walks + 1;
        lemma_wpot_fresh(*walker, p, 0);
    }
    let ghost n4 = m.n;
    let numbering = number_groups(walker, ast, opts, Tracked(m));
    proof {
        let d = wbound(ast, p, 0) + 3 + nbound(ast.nodes@.len());
        lemma_ledger_spend(ast, p, n4, m.n, l.cap, l.left, l.walks, l.emax, d);
        l.cap = l.cap + d;
        l.left = l.left - d;
    }
    let numbering = numbering?;
    let ghost n5 = m.n;
    let restarted = walker.restart(Tracked(m));
    proof {
        lemma_ledger_spend(ast, p, n5, m.n, l.cap, l.left, l.walks, l.emax, ast.nodes@.len());
        l.cap = l.cap + ast.nodes@.len();
        l.left = l.left - ast.nodes@.len();
    }
    restarted?;
    proof {
        if run {
            reveal(wfresh);
            lemma_run_walk_fresh(*walker);
        }
    }
    let second_builder = Builder::new(ast, opts, numbering, tables)?;
    proof {
        m.e = second_builder.names.spec_entries().len();
        lemma_ledger_walk(ast, p, m.n, l.cap, l.left, l.walks, l.emax, m.e);
        l.left = l.left + wbound(ast, p, m.e) + wk(ast);
        l.walks = l.walks + 1;
        l.emax = if m.e > l.emax { m.e } else { l.emax };
        lemma_wpot_fresh(*walker, p, m.e);
    }
    let ghost n6 = m.n;
    let second = second_builder.build(walker, Tracked(m));
    proof {
        lemma_ledger_spend(ast, p, n6, m.n, l.cap, l.left, l.walks, l.emax, wbound(ast, p, m.e) + 1 + ast.start_items@.len());
        l.cap = l.cap + wbound(ast, p, m.e) + 1 + ast.start_items@.len();
        l.left = l.left - (wbound(ast, p, m.e) + 1 + ast.start_items@.len());
    }
    second
}

/// What [`Builder::build`] makes of a sequence of pieces.
spec fn run_built(bt: &Built, ast: &Ast, opts: &LowerOptions<'_>) -> bool {
    &&& crate::subset::rseq_lowered(&bt.ir, ast, opts.newline, opts.bsr)
    &&& bt.ir.captures == 0
    &&& bt.ir.names.spec_entries().len() == 0
    &&& !bt.ir.facts.has_lookbehind
    &&& bt.compile_error is None
    &&& bt.branch_error is None
}

/// What [`Builder::build`] makes of a pattern of alternatives and groups.
spec fn grun_built(bt: &Built, ast: &Ast, opts: &LowerOptions<'_>) -> bool {
    &&& crate::subset::gseq_lowered(&bt.ir, ast, opts.newline, opts.bsr)
    &&& !bt.ir.facts.has_lookbehind
    &&& bt.compile_error is None
    &&& bt.branch_error is None
}

/// Whether every node `ids` names is walked (`all`).
fn all_visited(visited: &[bool], ids: &[usize], Tracked(m): Tracked<&mut Meter>) -> bool
    ensures
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + ids@.len(),
{
    let mut k: usize = 0;
    while k < ids.len()
        invariant
            k <= ids@.len(),
            m.p == old(m).p && m.e == old(m).e,
            m.n == old(m).n + k,
        decreases ids@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if visited.get(ids[k]).copied() != Some(true) {
            return false;
        }
        k += 1;
    }
    true
}

/// An "R" and digits after it (`(?(R2)`).
fn is_r_digits(w: &[u8], Tracked(m): Tracked<&mut Meter>) -> (r: bool)
    ensures
        r ==> w@.len() >= 1 && w@[0] == 0x52 && forall|i: int| 1 <= i < w@.len() ==> crate::parse::byte_is_digit(#[trigger] w@[i]),
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + w@.len(),
{
    if w.first() != Some(&b'R') {
        return false;
    }
    let mut i: usize = 1;
    while i < w.len()
        invariant
            1 <= i <= w@.len(),
            forall|j: int| 1 <= j < i ==> crate::parse::byte_is_digit(#[trigger] w@[j]),
            m.p == old(m).p && m.e == old(m).e,
            m.n + 1 == old(m).n + i,
        decreases w@.len() - i,
    {
        proof {
            m.n = m.n + 1;
        }
        if !w[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    true
}

/// The error for an AST that breaks its own invariants (a child that is
/// not before its parent, a shared node, a missing node). The parser never
/// builds one.
pub(super) fn internal() -> ParseError {
    ParseError {
        code: codes::ERROR_INTERNAL_BAD_CODE,
        offset: 0,
    }
}

/// Whether the inline option setting `(?flags)` or `(?flags:` that starts
/// at `start` has a `J` among its letters (`PCRE2_JCHANGED`). The letters
/// end at the first `)` or `:`, which no option letter is.
fn setting_has_j(pattern: &[u8], start: usize, Tracked(m): Tracked<&mut Meter>) -> (r: bool)
    ensures
        crate::subset::i_setting(pattern@, start as int) ==> !r,
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + pattern@.len(),
{
    // From the code unit after "(?", up to ")" or ":", for a "J".
    let ghost iset = crate::subset::i_setting(pattern@, start as int);
    let Some(mut i) = start.checked_add(2) else {
        return false;
    };
    let ghost i0 = i;
    while i < pattern.len()
        invariant
            iset == crate::subset::i_setting(pattern@, start as int),
            iset ==> start + 2 <= i <= start + 3,
            i0 <= i,
            i == i0 || i <= pattern@.len(),
            m.p == old(m).p && m.e == old(m).e,
            m.n == old(m).n + (i - i0),
        decreases pattern@.len() - i,
    {
        proof {
            m.n = m.n + 1;
        }
        let b = pattern[i];
        if b == b')' || b == b':' {
            return false;
        }
        if b == b'J' {
            return true;
        }
        i += 1;
    }
    false
}

/// A copy of a callout's argument; `None` when the allocation for its
/// text fails (the derived `Clone` would abort there).
fn callout_kind_copy(k: &ast::CalloutKind) -> Option<ast::CalloutKind> {
    match k {
        ast::CalloutKind::Number(n) => Some(ast::CalloutKind::Number(*n)),
        ast::CalloutKind::String { delimiter, text, offset } => {
            let text = crate::room::try_boxed_copy(text)?;
            Some(ast::CalloutKind::String { delimiter: *delimiter, text, offset: *offset })
        },
        ast::CalloutKind::Auto => Some(ast::CalloutKind::Auto),
    }
}

/// A copy of a verb's name ([`callout_kind_copy`]'s rule).
fn verb_name_copy(name: &Option<Box<[u32]>>) -> Option<Option<Box<[u32]>>> {
    match name {
        Some(n) => {
            let b = crate::room::try_boxed_copy(n)?;
            Some(Some(b))
        },
        None => Some(None),
    }
}

/// The one-group list `[n]` ([`callout_kind_copy`]'s rule).
fn one_group(n: u32) -> (r: Option<Box<[u32]>>)
    ensures
        r matches Some(b) ==> b@ == seq![n],
{
    let one = [n];
    let s: &[u32] = &one;
    assert(s@ =~= seq![n]);
    crate::room::try_boxed_copy(s)
}

pub(super) fn heap_failed() -> (e: ParseError)
    ensures
        e.code == codes::ERROR_HEAP_FAILED,
{
    ParseError {
        code: codes::ERROR_HEAP_FAILED,
        offset: 0,
    }
}

/// A vector of `len` copies of `value`, or `ERROR_HEAP_FAILED`.
pub(super) fn try_filled<T: Clone>(len: usize, value: T) -> (r: Result<Vec<T>, ParseError>)
    ensures
        r matches Ok(v) ==> v@.len() == len && forall|i: int| 0 <= i < len ==> cloned(value, #[trigger] v@[i]),
        crate::subset::heap_only(r),
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, len).is_err() {
        return Err(heap_failed());
    }
    crate::room::resize_within(&mut v, len, value);
    Ok(v)
}

/// An empty vector with room for `len` items, or `ERROR_HEAP_FAILED` at
/// `offset`.
fn try_with_capacity<T>(len: usize, offset: usize) -> (r: Result<Vec<T>, ParseError>)
    ensures
        r matches Ok(v) ==> v@.len() == 0 && crate::room::spec_capacity(&v) >= len,
        crate::subset::heap_only(r),
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, len).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    Ok(v)
}

/// The offset after a group name's terminator, where upstream's parser
/// stands when it checks the name.
fn name_end(name: &ast::Name) -> usize {
    name.offset
        .saturating_add(name.text.len())
        .saturating_add(1)
}

/// Whether a group of this kind is an assertion for `\K`: a lookaround
/// (a condition's too) or a scan-substring group, as upstream's
/// `assert_depth` counts them.
fn is_assertion(kind: &GroupKind) -> (r: bool)
    ensures
        r == (kind is Lookaround || kind is ScanSubstring),
{
    matches!(
        kind,
        GroupKind::Lookaround { .. } | GroupKind::ScanSubstring { .. }
    )
}

/// `Lookaround::empty_body` for lookaround group `id`: read for a negative
/// lookahead only, the one upstream's parser can make `(*FAIL)`
/// ([`Ast::empty_body`]). Its own function, out of `Builder::group`, to
/// keep that one within Verus's resource limit.
fn fails_upstream(ast: &Ast, id: ast::NodeId, direction: LookDirection, negated: bool) -> bool {
    negated && matches!(direction, LookDirection::Ahead) && ast.empty_body(id)
}

/// The capture group a node opens: `Some(name)` for a capturing group
/// (an unnamed one only without `PCRE2_NO_AUTO_CAPTURE`), else `None`.
fn capture_name(node: &ast::Node) -> (r: Option<Option<&ast::Name>>)
    ensures
        r is Some ==> node.kind is Group,
        node.kind matches ast::NodeKind::Group(g) && g.kind is NonCapture ==> r is None,
        crate::subset::acap(*node) ==> r matches Some(None),
{
    if let ast::NodeKind::Group(g) = &node.kind {
        if let GroupKind::Capture { name } = &g.kind {
            if name.is_none() && node.options.compile & opt::NO_AUTO_CAPTURE != 0 {
                return None;
            }
            return Some(name.as_ref());
        }
    }
    None
}

// ---- The walk ----

#[derive(Clone, Copy, Debug)]
enum Work {
    /// Visit a node; `reset` marks the alternation of a `(?|` group.
    Enter {
        id: ast::NodeId,
        reset: bool,
    },
    Exit(ast::NodeId),
    /// Between the branches of a `(?|` group.
    ResetBranch,
    /// After a `(?|` group.
    ResetEnd,
    /// Before each branch of an alternation.
    Branch,
}

#[derive(Debug)]
enum Event<'a> {
    Enter(ast::NodeId, &'a ast::Node),
    Exit(ast::NodeId, &'a ast::Node),
    /// A branch of an alternation starts (also one of a conditional
    /// group's branches, whose alternation gets no events).
    Branch,
}

/// A pattern-order walk over the AST with an explicit stack, counting
/// capturing groups as upstream does (`bracount`).
///
/// The body of a conditional group is walked branch by branch: its
/// alternation node (if any) gets no events. Nested class nodes are not
/// walked (classes hold no groups).
struct Walker<'a> {
    ast: &'a Ast,
    stack: Vec<Work>,
    visited: Vec<bool>,
    /// Capturing groups opened so far; after entering a capturing group,
    /// its number.
    bracount: u32,
    /// For each open `(?|` group: the count at its start and the highest
    /// count any branch reached.
    resets: Vec<(u32, u32)>,
    pattern_len: usize,
    /// For each work on the stack, ghost, the node whose `Enter` pushed it
    /// and which of that node's children ([`akids`]) it enters: `(-1, 0)`
    /// for the root's, `(-1, -1)` for a work that enters nothing. The
    /// arena's forest shape rests on it ([`tinv`]).
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    tags: Ghost<Seq<(int, int)>>,
}

/// The nodes not walked yet: the walk's measure, with the work left.
pub(crate) open spec fn unvisited(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        unvisited(s.drop_last()) + if s.last() { 0nat } else { 1nat }
    }
}

/// The nodes not walked yet are at most the nodes.
proof fn lemma_unvisited_le(s: Seq<bool>)
    ensures
        unvisited(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_unvisited_le(s.drop_last());
    }
}

/// Marking an unwalked node walked leaves one fewer.
proof fn lemma_unvisited_mark(s: Seq<bool>, i: int)
    requires
        0 <= i < s.len(),
        !s[i],
    ensures
        unvisited(s.update(i, true)) + 1 == unvisited(s),
    decreases s.len(),
{
    let t = s.update(i, true);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().update(i, true));
        lemma_unvisited_mark(s.drop_last(), i);
    }
}

// ---- PW6: the work bound ----

/// The work one lowering does (PW6, verus/theorems/PW6.md), ghost: `n`
/// counts the steps taken so far; `p` and `e` are the pattern's length
/// and the name table's entries that a node's budget ([`bnode`]) is
/// stated in for the walk under way.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
tracked struct Meter {
    pub ghost n: nat,
    pub ghost p: nat,
    pub ghost e: nat,
}

/// The items of a `Concat` or an `Alternation`, which the walk pushes and
/// the builder reads.
spec fn nitems(n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Concat(items) => items@.len(),
        ast::NodeKind::Alternation(items) => items@.len(),
        _ => 0,
    }
}

/// The branches of a conditional group's body alternation (in `nodes`),
/// which the walk pushes and the builder reads in the group's stead.
spec fn citems(nodes: Seq<ast::Node>, n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Group(g) => cbody(nodes, *g),
        _ => 0,
    }
}

/// [`citems`] of a group `g`.
spec fn cbody(nodes: Seq<ast::Node>, g: ast::Group) -> nat {
    if g.kind is Conditional && g.child.spec_index() < nodes.len() {
        nitems(nodes[g.child.spec_index() as int])
    } else {
        0
    }
}

/// The items of a scan-substring or recursion return list.
spec fn lists(n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Group(g) => match g.kind {
            GroupKind::ScanSubstring { groups } => groups@.len(),
            _ => 0,
        },
        ast::NodeKind::Recurse(r) => rlist(*r),
        _ => 0,
    }
}

/// The items of a recursion's return list.
spec fn rlist(r: ast::Recurse) -> nat {
    match r.returns {
        Some(l) => l@.len(),
        None => 0,
    }
}

/// `a * b`, kept from the solver's arithmetic but where it is revealed, so
/// a bound's products stay terms.
#[verifier::opaque]
spec fn times(a: nat, b: nat) -> nat {
    a * b
}

/// What the builder may spend on one event (entering or leaving) of node
/// `n`, for a pattern of `p` code units and a name table of `e` entries:
/// [`bbase`], and a class's lowering ([`class::class_cost`], by the
/// class's own size).
#[verifier::opaque]
spec fn bnode(nodes: Seq<ast::Node>, n: ast::Node, p: nat, e: nat) -> nat {
    bbase(nodes, n, p, e) + class::class_cost(nodes, n)
}

/// [`bnode`] but for a class's lowering: a step per item and branch the
/// builder reads, a list's items at a name's groups each (a name's
/// lookup, `NameTable::group_numbers`, is up to three steps per entry),
/// its scans of the pattern text, and a leaf lowering's scans of the
/// character tables ([`leaf`]) and a property name's lookup
/// ([`pname`]). A node's share ([`ncost`]) holds this, not `bnode`: a
/// class's lowering is paid by the work that enters it ([`wt`]).
#[verifier::opaque]
spec fn bbase(nodes: Seq<ast::Node>, n: ast::Node, p: nat, e: nat) -> nat {
    nitems(n) + citems(nodes, n) + times(lists(n) + 1, 7 * e + 8) + 6 * p + 64 + leaf() + ctype() + 18 * pname(n)
}

/// PW6 (#1168): [`class::class_cost`] of node `id` of `nodes`, zero past
/// them. Opaque, so a walk's share does not unfold a class's bound.
#[verifier::opaque]
spec fn icc(nodes: Seq<ast::Node>, id: ast::NodeId) -> nat {
    if id.spec_index() < nodes.len() {
        class::class_cost(nodes, nodes[id.spec_index() as int])
    } else {
        0
    }
}

/// [`icc`] of a node of `nodes`.
proof fn lemma_icc(nodes: Seq<ast::Node>, id: ast::NodeId)
    requires
        id.spec_index() < nodes.len(),
    ensures
        icc(nodes, id) == class::class_cost(nodes, nodes[id.spec_index() as int]),
{
    reveal(icc);
}

/// PW6 (#1168): [`icc`] summed over `s`. Opaque, used through
/// [`lemma_csum_take`].
#[verifier::opaque]
spec fn csum(nodes: Seq<ast::Node>, s: Seq<ast::NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        csum(nodes, s.drop_last()) + icc(nodes, s.last())
    }
}

/// A prefix one longer adds its last node's [`icc`].
proof fn lemma_csum_take(nodes: Seq<ast::Node>, s: Seq<ast::NodeId>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        csum(nodes, s.take(k + 1)) == csum(nodes, s.take(k)) + icc(nodes, s[k]),
        csum(nodes, s.take(0)) == 0,
        csum(nodes, s.take(s.len() as int)) == csum(nodes, s),
{
    reveal(csum);
    assert(s.take(k + 1).drop_last() =~= s.take(k));
    assert(s.take(s.len() as int) =~= s);
}

/// PW6 (#1168): the class lowerings of the nodes the walk enters from
/// node `n` ([`Walker::enter`]): its items, its child, a conditional
/// group's assertion and callout. A conditional group's body
/// alternation's branches are its body's (the body is an
/// `Alternation`, whose own [`icc`] is zero). A nested class is no
/// node's walk child, so only a class the walk enters is charged.
/// Opaque, revealed where [`Walker::enter`] pushes the works.
#[verifier::opaque]
spec fn kcc(nodes: Seq<ast::Node>, n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Concat(items) => csum(nodes, items@),
        ast::NodeKind::Alternation(items) => csum(nodes, items@),
        ast::NodeKind::Repeat(r) => icc(nodes, r.child),
        ast::NodeKind::Group(g) => icc(nodes, g.child) + cond_cc(nodes, g.kind),
        _ => 0,
    }
}

/// [`kcc`] of a conditional group's assertion and callout.
spec fn cond_cc(nodes: Seq<ast::Node>, k: GroupKind) -> nat {
    match k {
        GroupKind::Conditional(ast::Condition::Assertion { callout, assertion }) => icc(nodes, assertion) + match callout {
            Some(c) => icc(nodes, c),
            None => 0,
        },
        _ => 0,
    }
}

/// What a character type's lowering may spend in `class.rs` and
/// `crate::tables` (#1168): a step for its call into
/// [`class::char_type`] and that function's [`class::type_bound`] (the
/// memo's scan, at most [`class::keys`] rounds, and a set's build, at
/// most [`class::build_bound`]): `1 + 3 + 2048 + 1284`. A `\d`, `\s` or
/// `\w` ([`Builder::char_type`]) and a `[[:<:]]` or `[[:>:]]`
/// ([`Builder::posix_word`]) make one such call. Added to [`leaf`],
/// which a node of these kinds does not spend, where the larger of the
/// two would do.
spec fn ctype() -> nat {
    1 + class::type_bound()
}

/// The length of a `\p` item's name, which its lookup
/// (`cg_pcre2_unicode::props::lookup_property_counted`) reads, and
/// searches the property names for: at most
/// `lookup_bound(len) = 18 len + 72` rounds, and a step for the call,
/// within `leaf() + 18 len` (#1168).
spec fn pname(n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Property(p) => p.name@.len(),
        _ => 0,
    }
}

/// What a leaf lowering may spend in `case.rs` (#1168): at most two calls,
/// a step each, into the scans of the 256-entry `lcc` table
/// ([`case::lcc_others`], directly or through [`case::locale_pair`], a
/// step more), and a call into [`case::other_cases`], a step and at most
/// 43 rounds: a repeated class of a character and its `fcc`
/// ([`Builder::locale_repeat`]) scans it twice and folds it once,
/// `2 + 256 + 1 + 256 + 1 + 43`.
spec fn leaf() -> nat {
    559
}

/// A node's share of the walk's potential while it is not walked: the
/// steps that push its children, its two events' budgets but for a
/// class's lowering ([`bbase`]), and what the works it pushes hold for
/// the classes they enter ([`kcc`], two lowerings each).
spec fn ncost(nodes: Seq<ast::Node>, n: ast::Node, p: nat, e: nat) -> nat {
    7 * (nitems(n) + citems(nodes, n)) + 8 + 2 * bbase(nodes, n, p, e) + 2 * kcc(nodes, n)
}

/// A queued work's share: two steps (its pop and its caller's round), for
/// an `Exit` its node's budget, and for an `Enter` its node's class
/// lowering ([`icc`]) for each of the node's two events (PW6, #1168).
spec fn wt(nodes: Seq<ast::Node>, w: Work, p: nat, e: nat) -> nat {
    match w {
        Work::Exit(id) => 2 + if id.spec_index() < nodes.len() {
            bnode(nodes, nodes[id.spec_index() as int], p, e)
        } else {
            0
        },
        Work::Enter { id, .. } => 2 + 2 * icc(nodes, id),
        _ => 2,
    }
}

/// The shares of the queued works. Opaque: the walk's proofs use it
/// through [`lemma_ssum_push`] and [`lemma_ssum_pop`].
#[verifier::opaque]
spec fn ssum(nodes: Seq<ast::Node>, s: Seq<Work>, p: nat, e: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ssum(nodes, s.drop_last(), p, e) + wt(nodes, s.last(), p, e)
    }
}

/// The shares of the nodes not walked yet. Opaque: the walk's proofs use
/// it through [`lemma_upot_mark`].
#[verifier::opaque]
spec fn upot(nodes: Seq<ast::Node>, v: Seq<bool>, p: nat, e: nat) -> nat
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        upot(nodes, v.drop_last(), p, e) + if v.last() || v.len() > nodes.len() {
            0nat
        } else {
            ncost(nodes, nodes[v.len() - 1], p, e)
        }
    }
}

/// The walk's potential: what it and its builder may still spend.
spec fn wpot(w: Walker, p: nat, e: nat) -> nat {
    ssum(w.ast.nodes@, w.stack@, p, e) + upot(w.ast.nodes@, w.visited@, p, e)
}

/// A whole walk's bound: the root's `Enter` and every node's share.
#[verifier::opaque]
spec fn wbound(a: &Ast, p: nat, e: nat) -> nat {
    2 + 2 * icc(a.nodes@, a.root) + upot(a.nodes@, Seq::new(a.nodes@.len(), |i: int| false), p, e)
}

/// A node's budget, its list's product written out.
proof fn lemma_bnode(nodes: Seq<ast::Node>, n: ast::Node, p: nat, e: nat)
    ensures
        bnode(nodes, n, p, e) >= nitems(n) + citems(nodes, n) + times(lists(n), 7 * e + 4) + 7 * e + 6 * p + 72 + leaf()
            + ctype() + 18 * pname(n) + class::class_cost(nodes, n),
        bnode(nodes, n, p, e) == bbase(nodes, n, p, e) + class::class_cost(nodes, n),
{
    reveal(times);
    reveal(bnode);
    reveal(bbase);
    let l = lists(n);
    assert((l + 1) * (7 * e + 8) == l * (7 * e + 4) + 4 * l + 7 * e + 8) by (nonlinear_arith);
}

/// Pushing a work adds its share.
proof fn lemma_ssum_push(nodes: Seq<ast::Node>, s: Seq<Work>, x: Work, p: nat, e: nat)
    ensures
        ssum(nodes, s.push(x), p, e) == ssum(nodes, s, p, e) + wt(nodes, x, p, e),
{
    reveal(ssum);
    assert(s.push(x).drop_last() =~= s);
}

/// Popping a work takes its share off.
proof fn lemma_ssum_pop(nodes: Seq<ast::Node>, s: Seq<Work>, p: nat, e: nat)
    requires
        s.len() > 0,
    ensures
        ssum(nodes, s, p, e) == ssum(nodes, s.drop_last(), p, e) + wt(nodes, s.last(), p, e),
{
    reveal(ssum);
}

/// Marking an unwalked node walked frees its share.
proof fn lemma_upot_mark(nodes: Seq<ast::Node>, v: Seq<bool>, i: int, p: nat, e: nat)
    requires
        0 <= i < v.len(),
        i < nodes.len(),
        !v[i],
    ensures
        upot(nodes, v.update(i, true), p, e) + ncost(nodes, nodes[i], p, e) == upot(nodes, v, p, e),
    decreases v.len(),
{
    reveal(upot);
    let t = v.update(i, true);
    if i == v.len() - 1 {
        assert(t.drop_last() =~= v.drop_last());
    } else {
        assert(t.drop_last() =~= v.drop_last().update(i, true));
        lemma_upot_mark(nodes, v.drop_last(), i, p, e);
    }
}

/// What [`Walker::next`] leaves of the potential to the caller for the
/// event it returns: one step for the caller's round, and an `Enter` or
/// `Exit` event's node's budget for the builder.
spec fn echarge<'a>(nodes: Seq<ast::Node>, r: Result<Option<Event<'a>>, ParseError>, p: nat, e: nat) -> nat {
    match r {
        Ok(Some(Event::Enter(_, nd))) => 1 + bnode(nodes, *nd, p, e),
        Ok(Some(Event::Exit(_, nd))) => 1 + bnode(nodes, *nd, p, e),
        Ok(Some(Event::Branch)) => 1,
        _ => 0,
    }
}

/// What a walk adds besides its potential: a restart's pass over the
/// nodes and the check that the build in text order walked every group,
/// the build's start items, a few rounds and calls, and a numbering's
/// work in `names.rs` ([`nbound`]).
spec fn wk(a: &Ast) -> nat {
    2 * a.nodes@.len() + a.start_items@.len() + 3 + nbound(a.nodes@.len())
}

/// The names a numbering of `c` nodes can hold: at most one per node it
/// enters, and at most `MAX_NAME_COUNT` (`NameCollector::add_counted`
/// refuses the next, and the numbering stops at its error).
spec fn ncap(c: nat) -> nat {
    if c < super::names::MAX_NAME_COUNT {
        c
    } else {
        super::names::MAX_NAME_COUNT as nat
    }
}

/// The work a numbering does in `names.rs` for at most `c` named groups,
/// beyond a step per call: each of at most `c` adds scans the names so
/// far (at most `ncap(c) + 1` rounds), `has_duplicates_counted` at most
/// `ncap(c)` and `finish_counted` at most `finish_bound(ncap(c))`. Linear
/// in `c` with `MAX_NAME_COUNT`'s constant; below the cap, quadratic, as
/// upstream's scan of its named groups is.
#[verifier::opaque]
spec fn nbound(c: nat) -> nat {
    times(c, ncap(c) + 1) + ncap(c) + super::names::finish_bound(ncap(c) as int) as nat
}

/// The heap sort's rounds for `c` items ([`crate::sort::sort_bound`]).
#[verifier::opaque]
spec fn sbound(c: nat) -> nat {
    crate::sort::sort_bound(c as int) as nat
}

/// `times` grows with its first factor.
proof fn lemma_times_mono(a: nat, b: nat, c: nat)
    requires
        a <= b,
    ensures
        times(a, c) <= times(b, c),
{
    reveal(times);
    assert(a * c <= b * c) by (nonlinear_arith)
        requires
            a <= b,
    ;
}

/// One more of `b`.
proof fn lemma_times_succ(a: nat, b: nat)
    ensures
        times(a + 1, b) == times(a, b) + b,
{
    reveal(times);
    assert((a + 1) * b == a * b + b) by (nonlinear_arith);
}

/// The adds' scans, `adds <= c` of them, are within [`nbound`].
proof fn lemma_nbound_adds(c: nat, adds: nat)
    requires
        adds <= c,
    ensures
        times(adds, ncap(c) + 1) <= nbound(c),
{
    reveal(nbound);
    lemma_times_mono(adds, c, ncap(c) + 1);
    super::names::lemma_finish_bound_mono(0, ncap(c) as int);
}

/// The names' work after a numbering's last add, for `count <= ncap(c)`
/// entries: `has_duplicates_counted`'s `h` and `finish_counted`'s `f`
/// steps, on top of `adds` adds' scans, are within [`nbound`].
proof fn lemma_nbound(c: nat, adds: nat, count: nat, h: nat, f: nat)
    requires
        adds <= c,
        count <= ncap(c),
        h <= count,
        f <= super::names::finish_bound(count as int),
    ensures
        times(adds, ncap(c) + 1) + h + f <= nbound(c),
{
    reveal(nbound);
    lemma_times_mono(adds, c, ncap(c) + 1);
    super::names::lemma_finish_bound_mono(count as int, ncap(c) as int);
}

/// PW6: one lowering's bound, for a name table of at most `e` entries:
/// at most three walks (a numbering and a build that may be redone,
/// then a numbering and a build) and what each adds.
spec fn lbound(a: &Ast, p: nat, e: nat) -> nat {
    3 * (wbound(a, p, e) + wk(a)) + tb(a)
}

/// The numbering in text order ([`number_in_text_order`]): its rounds,
/// its sort's and its work in `names.rs`.
spec fn tb(a: &Ast) -> nat {
    4 * a.nodes@.len() + 3 + sbound(a.nodes@.len()) + nbound(a.nodes@.len())
}

/// A node's share does not fall as the name table grows.
proof fn lemma_ncost_mono(nodes: Seq<ast::Node>, n: ast::Node, p: nat, e1: nat, e2: nat)
    requires
        e1 <= e2,
    ensures
        ncost(nodes, n, p, e1) <= ncost(nodes, n, p, e2),
{
    reveal(times);
    reveal(bbase);
    let l = lists(n);
    assert((l + 1) * (7 * e1 + 8) <= (l + 1) * (7 * e2 + 8)) by (nonlinear_arith)
        requires
            e1 <= e2,
    ;
}

/// The nodes' shares do not fall as the name table grows.
proof fn lemma_upot_mono(nodes: Seq<ast::Node>, v: Seq<bool>, p: nat, e1: nat, e2: nat)
    requires
        e1 <= e2,
    ensures
        upot(nodes, v, p, e1) <= upot(nodes, v, p, e2),
    decreases v.len(),
{
    reveal(upot);
    if v.len() > 0 {
        lemma_upot_mono(nodes, v.drop_last(), p, e1, e2);
        if !v.last() && v.len() <= nodes.len() {
            lemma_ncost_mono(nodes, nodes[v.len() - 1], p, e1, e2);
        }
    }
}

/// A lowering's bound does not fall as the name table grows.
proof fn lemma_lbound_mono(a: &Ast, p: nat, e1: nat, e2: nat)
    requires
        e1 <= e2,
    ensures
        lbound(a, p, e1) <= lbound(a, p, e2),
{
    reveal(wbound);
    lemma_upot_mono(a.nodes@, Seq::new(a.nodes@.len(), |i: int| false), p, e1, e2);
}

/// PW6's ledger for one lowering ([`lower_with_tables`]): `n` steps
/// taken, within `cap`, the bounds of the passes so far; `left` more
/// that the walks started so far allow; together within `walks` walks'
/// bounds, for the larger name table `emax` (at most [`ncap`] of the
/// nodes, what a numbering can record), and the numbering in text
/// order's. Opaque, so a lowering's exits carry one fact.
#[verifier::opaque]
spec fn ledger(a: &Ast, p: nat, n: nat, cap: int, left: int, walks: nat, emax: nat) -> bool {
    &&& n <= cap
    &&& 0 <= left
    &&& walks <= 3
    &&& cap + left <= times(walks, wbound(a, p, emax) + wk(a)) + tb(a)
    &&& emax <= ncap(a.nodes@.len())
}

/// The ledger before anything runs: the numbering in text order's
/// bound left.
proof fn lemma_ledger_start(a: &Ast, p: nat)
    ensures
        ledger(a, p, 0, 0, tb(a) as int, 0, 0),
{
    reveal(ledger);
    reveal(times);
}

/// A pass that took at most `d` steps, of what is left.
proof fn lemma_ledger_spend(a: &Ast, p: nat, n0: nat, n1: nat, cap: int, left: int, walks: nat, emax: nat, d: nat)
    requires
        ledger(a, p, n0, cap, left, walks, emax),
        n1 <= n0 + d,
        d <= left,
    ensures
        ledger(a, p, n1, cap + d, left - d, walks, emax),
{
    reveal(ledger);
}

/// A walk starts, for a name table of `e` entries (a numbering's, so at
/// most [`ncap`] of the nodes): one walk's bound more is left, for the
/// larger table.
proof fn lemma_ledger_walk(a: &Ast, p: nat, n: nat, cap: int, left: int, walks: nat, emax: nat, e: nat)
    requires
        ledger(a, p, n, cap, left, walks, emax),
        walks < 3,
        e <= ncap(a.nodes@.len()),
    ensures
        ledger(a, p, n, cap, left + wbound(a, p, e) + wk(a), walks + 1, if e > emax { e } else { emax }),
        left >= 0,
{
    reveal(ledger);
    reveal(wbound);
    reveal(times);
    let e2 = if e > emax { e } else { emax };
    let v = Seq::new(a.nodes@.len(), |i: int| false);
    lemma_upot_mono(a.nodes@, v, p, emax, e2);
    lemma_upot_mono(a.nodes@, v, p, e, e2);
    let x1 = wbound(a, p, emax) + wk(a);
    let x2 = wbound(a, p, e2) + wk(a);
    assert(walks * x1 <= walks * x2) by (nonlinear_arith)
        requires
            x1 <= x2,
    ;
    assert((walks + 1) * x2 == walks * x2 + x2) by (nonlinear_arith);
}

/// The ledger's steps are within [`lbound`], and so within its bound for
/// [`ncap`] of the nodes (`lemma_lbound_mono`).
proof fn lemma_ledger_end(a: &Ast, p: nat, n: nat, cap: int, left: int, walks: nat, emax: nat)
    requires
        ledger(a, p, n, cap, left, walks, emax),
    ensures
        n <= lbound(a, p, emax),
        n <= lbound(a, p, ncap(a.nodes@.len())),
{
    reveal(ledger);
    reveal(times);
    lemma_lbound_mono(a, p, emax, ncap(a.nodes@.len()));
    let x = wbound(a, p, emax) + wk(a);
    assert(walks * x <= 3 * x) by (nonlinear_arith)
        requires
            walks <= 3,
    ;
}

/// A walk with nothing walked yet. Opaque, so the lowering that starts
/// walks carries one fact for it.
#[verifier::opaque]
spec fn wfresh(w: Walker) -> bool {
    &&& w.stack@ == seq![Work::Enter { id: w.ast.root, reset: false }]
    &&& w.visited@.len() == w.ast.nodes@.len()
    &&& forall|k: int| 0 <= k < w.visited@.len() ==> !(#[trigger] w.visited@[k])
    &&& w.tags@ == seq![(-1int, 0int)]
}

/// A walk with nothing walked yet has a whole walk's bound.
proof fn lemma_wpot_fresh(w: Walker, p: nat, e: nat)
    requires
        wfresh(w),
    ensures
        wpot(w, p, e) == wbound(w.ast, p, e),
{
    reveal(wfresh);
    reveal(wbound);
    assert(w.visited@ =~= Seq::new(w.ast.nodes@.len(), |i: int| false));
    assert(w.stack@.drop_last() =~= Seq::<Work>::empty());
    reveal(ssum);
    assert(ssum(w.ast.nodes@, w.stack@.drop_last(), p, e) == 0);
}

/// The `Enter` work of each of `items`, last first, as
/// [`Walker::push_children`] pushes them (so the first is on top).
spec fn rev_enters(items: Seq<ast::NodeId>) -> Seq<Work> {
    Seq::new(items.len(), |i: int| Work::Enter { id: items[items.len() - 1 - i], reset: false })
}

/// No node of `a` is a group: the walk counts no capture and meets no
/// `(?|`.
spec fn no_groups(a: &Ast) -> bool {
    forall|k: int| 0 <= k < a.nodes@.len() ==> !(#[trigger] a.nodes@[k].kind is Group)
}

/// Every group node of `a` is a non-capturing group: the walk counts no
/// capture and meets no `(?|`.
spec fn nc_groups(a: &Ast) -> bool {
    forall|k: int| 0 <= k < a.nodes@.len() && (#[trigger] a.nodes@[k]).kind is Group ==> a.nodes@[k].kind->Group_0.kind is NonCapture
}

/// The walk's works for a pattern with no groups: no `(?|` work.
spec fn plain_works(s: Seq<Work>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] is Exit || s[i] is Branch || s[i] matches Work::Enter {
            reset: false,
            ..
        })
}

/// A node kind whose walk pushes only its `Exit` and, for a `Concat`, its
/// items, or for a `Repeat`, its child.
spec fn simple_kind(kind: &ast::NodeKind) -> bool {
    !(kind is Alternation) && !(kind is Group)
}

/// A node kind whose walk, out of a `(?|` group, pushes only its `Exit`
/// and its children's `Enter`s, with a `Branch` before each of an
/// alternation's: a [`simple_kind`], an `Alternation` or a non-capturing
/// group.
spec fn gkind(kind: &ast::NodeKind) -> bool {
    ||| simple_kind(kind)
    ||| kind is Alternation
    ||| (kind matches ast::NodeKind::Group(g) && g.kind is NonCapture)
}

/// The `Enter` and `Branch` works of each of `items`, last first, as
/// [`Walker::push_children`] pushes an alternation's branches (so the
/// first branch's `Branch` is on top).
spec fn alt_enters(items: Seq<ast::NodeId>) -> Seq<Work>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        seq![Work::Enter { id: items.last(), reset: false }, Work::Branch] + alt_enters(items.drop_last())
    }
}

/// [`alt_enters`] from the first item: the others', then its own.
proof fn lemma_alt_enters_first(items: Seq<ast::NodeId>)
    requires
        items.len() > 0,
    ensures
        alt_enters(items) == alt_enters(items.drop_first()) + seq![Work::Enter { id: items[0], reset: false }, Work::Branch],
    decreases items.len(),
{
    if items.len() == 1 {
        assert(items.drop_last() =~= Seq::<ast::NodeId>::empty());
        assert(items.drop_first() =~= Seq::<ast::NodeId>::empty());
        assert(alt_enters(items.drop_first()) =~= Seq::<Work>::empty());
        assert(alt_enters(items.drop_last()) =~= Seq::<Work>::empty());
    } else {
        lemma_alt_enters_first(items.drop_last());
        assert(items.drop_last().drop_first() =~= items.drop_first().drop_last());
        assert(items.drop_first().last() == items.last());
        assert(items.drop_last()[0] == items[0]);
    }
}

// ---- The arena's forest shape (PW5's TODO(#1168)) ----
//
// Lowering gives no IR node two parents ([`super::tree`]): the walk enters
// each AST node once, from one child slot of one parent ([`akids`], the
// walker's `tags`), and the builder links the IR nodes of a node's children
// only when it leaves that node ([`tinv`]).

/// The children of AST node `id` that [`Walker::enter`] queues and whose IR
/// nodes [`Builder::exit`] links into `id`'s, one entry per slot: a list's
/// items, a repeat's or a group's child, or for a conditional group its
/// branches (its body alternation's, in its stead), its assertion and its
/// callout. [`akids_at`] of its index.
spec fn akids(a: &Ast, id: ast::NodeId) -> Seq<ast::NodeId> {
    akids_at(a, id.spec_index() as int)
}

/// [`akids`] of the node at index `q`. Opaque: `lemma_akids_one`,
/// `_list`, `_none` and `_cond` state it for each kind.
#[verifier::opaque]
spec fn akids_at(a: &Ast, q: int) -> Seq<ast::NodeId> {
    match &a.nodes@[q].kind {
        ast::NodeKind::Concat(items) => items@,
        ast::NodeKind::Alternation(items) => items@,
        ast::NodeKind::Repeat(r) => seq![r.child],
        ast::NodeKind::Group(g) => match &g.kind {
            GroupKind::Conditional(cond) => cbranches(a, g.child) + match cond {
                ast::Condition::Assertion { callout, assertion } => seq![*assertion] + match callout {
                    Some(c) => seq![*c],
                    None => Seq::empty(),
                },
                _ => Seq::empty(),
            },
            _ => seq![g.child],
        },
        _ => Seq::empty(),
    }
}

/// [`akids`] of a node with one child slot: a repeat or a group other
/// than a conditional one.
proof fn lemma_akids_one(a: &Ast, id: ast::NodeId)
    requires
        id.spec_index() < a.nodes@.len(),
        a.nodes@[id.spec_index() as int].kind is Repeat || (a.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(g)
            && !(g.kind is Conditional)),
    ensures
        akids(a, id) == seq![match a.nodes@[id.spec_index() as int].kind {
            ast::NodeKind::Repeat(r) => r.child,
            ast::NodeKind::Group(g) => g.child,
            _ => id,
        }],
{
    reveal(akids_at);
}

/// [`akids`] of a list: its items.
proof fn lemma_akids_list(a: &Ast, id: ast::NodeId, items: Seq<ast::NodeId>)
    requires
        id.spec_index() < a.nodes@.len(),
        (a.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Concat(v) && v@ == items)
            || (a.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Alternation(v) && v@ == items),
    ensures
        akids(a, id) == items,
{
    reveal(akids_at);
}

/// [`akids`] of a node with no child slot.
proof fn lemma_akids_none(a: &Ast, id: ast::NodeId)
    requires
        id.spec_index() < a.nodes@.len(),
        !(a.nodes@[id.spec_index() as int].kind is Concat),
        !(a.nodes@[id.spec_index() as int].kind is Alternation),
        !(a.nodes@[id.spec_index() as int].kind is Repeat),
        !(a.nodes@[id.spec_index() as int].kind is Group),
    ensures
        akids(a, id).len() == 0,
{
    reveal(akids_at);
}

/// [`akids`] of a conditional group: its branches, its assertion, its
/// callout.
proof fn lemma_akids_cond(a: &Ast, id: ast::NodeId, g: ast::Group, cond: ast::Condition)
    requires
        id.spec_index() < a.nodes@.len(),
        a.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(b) && *b == g,
        g.kind == GroupKind::Conditional(cond),
    ensures
        akids(a, id) == cbranches(a, g.child) + match cond {
            ast::Condition::Assertion { callout, assertion } => seq![assertion] + match callout {
                Some(c) => seq![c],
                None => Seq::empty(),
            },
            _ => Seq::empty(),
        },
{
    reveal(akids_at);
}

/// A conditional group's branches: its body alternation's, or its body.
spec fn cbranches(a: &Ast, body: ast::NodeId) -> Seq<ast::NodeId> {
    if body.spec_index() < a.nodes@.len() && a.nodes@[body.spec_index() as int].kind is Alternation {
        a.nodes@[body.spec_index() as int].kind->Alternation_0@
    } else {
        seq![body]
    }
}

/// The works of `st` from `b0` on: none leaves a node, and each that enters
/// one is tagged `(owner, s)` for the child `ks[s]` it enters, below
/// `below`.
#[verifier::opaque]
spec fn works_tagged(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, ks: Seq<ast::NodeId>, below: int) -> bool {
    forall|i: int|
        #![trigger st[i]]
        b0 <= i < st.len() ==> !(st[i] is Exit) && (st[i] matches Work::Enter { id, .. } ==> {
            &&& tg[i].0 == owner
            &&& 0 <= tg[i].1 < ks.len()
            &&& ks[tg[i].1] == id
            &&& id.spec_index() < below
        })
}

/// A work of `st` from `b0` on enters child `s` of `owner`.
spec fn slot_at(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, s: int) -> bool {
    exists|i: int| b0 <= i < st.len() && st[i] is Enter && #[trigger] tg[i] == (owner, s)
}

/// Works of `st` from `b0` on enter children `lo` to `hi` of `owner`.
#[verifier::opaque]
spec fn slots_from(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, lo: int, hi: int) -> bool {
    forall|s: int| lo <= s < hi ==> #[trigger] slot_at(st, tg, b0, owner, s)
}

/// The works of `s` below its `(?|` works on top, which
/// [`Walker::next`] pops before the work it takes.
spec fn skip_resets(s: Seq<Work>) -> int
    decreases s.len(),
{
    if s.len() > 0 && (s.last() is ResetBranch || s.last() is ResetEnd) {
        skip_resets(s.drop_last())
    } else {
        s.len() as int
    }
}

proof fn lemma_skip_resets(s: Seq<Work>)
    ensures
        0 <= skip_resets(s) <= s.len(),
        skip_resets(s) > 0 ==> !(s[skip_resets(s) - 1] is ResetBranch) && !(s[skip_resets(s) - 1] is ResetEnd),
        forall|i: int| skip_resets(s) <= i < s.len() ==> (#[trigger] s[i] is ResetBranch) || s[i] is ResetEnd,
    decreases s.len(),
{
    if s.len() > 0 && (s.last() is ResetBranch || s.last() is ResetEnd) {
        lemma_skip_resets(s.drop_last());
        let l = skip_resets(s);
        if l > 0 {
            assert(s.drop_last()[l - 1] == s[l - 1]);
        }
        assert forall|i: int| skip_resets(s) <= i < s.len() implies (#[trigger] s[i] is ResetBranch) || s[i] is ResetEnd by {
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);
            }
        }
    }
}

/// [`Walker::enter`] of node `id`, on a walk whose stack below the work
/// it took was `st`, tagged `tg`, and whose walked nodes were `v0`, left
/// `w`: `id` was not walked and now is, nothing else is unwalked, and the
/// stack is `st`, `id`'s `Exit`, then works that leave nothing and enter
/// exactly `id`'s children ([`akids`]), each from its slot.
#[verifier::opaque]
spec fn entered_tags(st: Seq<Work>, tg: Seq<(int, int)>, w: Walker, id: ast::NodeId, v0: Seq<bool>) -> bool {
    let b = st.len() as int;
    let i = id.spec_index() as int;
    &&& w.stack@.len() >= b + 1
    &&& w.tags@.len() == w.stack@.len()
    &&& w.stack@.subrange(0, b) == st
    &&& w.tags@.subrange(0, b) == tg
    &&& w.stack@[b] == Work::Exit(id)
    &&& works_tagged(w.stack@, w.tags@, b + 1, i, akids(w.ast, id), i)
    &&& slots_from(w.stack@, w.tags@, b + 1, i, 0, akids(w.ast, id).len() as int)
    &&& i < v0.len() && !v0[i]
    &&& w.visited@.len() == v0.len() && w.visited@[i]
    &&& forall|k: int| 0 <= k < v0.len() && #[trigger] v0[k] ==> w.visited@[k]
}

/// What [`Walker::next`] did from `w0` to `w`, its result `r`, below the
/// `(?|` works on top: left a node or started a branch, popping that work,
/// or entered a node as [`entered_tags`] says.
spec fn next_tagged<'a>(w0: Walker<'a>, w: Walker<'a>, r: Result<Option<Event<'a>>, ParseError>) -> bool {
    let l = skip_resets(w0.stack@);
    r is Ok ==> {
        &&& 0 <= l <= w0.stack@.len()
        &&& w.ast == w0.ast
        &&& (l == 0 ==> r matches Ok(None))
        &&& (l > 0 ==> {
            let st = w0.stack@.subrange(0, l - 1);
            let tg = w0.tags@.subrange(0, l - 1);
            match w0.stack@[l - 1] {
                Work::Exit(id) => r matches Ok(Some(Event::Exit(i2, _))) && i2 == id && w.stack@ == st && w.tags@ == tg
                    && w.visited@ == w0.visited@,
                Work::Branch => r matches Ok(Some(Event::Branch)) && w.stack@ == st && w.tags@ == tg && w.visited@ == w0.visited@,
                Work::Enter { id, .. } => r matches Ok(Some(Event::Enter(i2, _))) && i2 == id && entered_tags(st, tg, w, id, w0.visited@),
                _ => false,
            }
        })
    }
}

/// Pushing a work that leaves no node and is tagged as
/// [`works_tagged`] says keeps the tags, and the slots entered.
proof fn lemma_tag_push(
    st: Seq<Work>,
    tg: Seq<(int, int)>,
    w: Work,
    t: (int, int),
    b0: int,
    owner: int,
    ks: Seq<ast::NodeId>,
    below: int,
    lo: int,
    hi: int,
)
    requires
        tg.len() == st.len(),
        0 <= b0 <= st.len(),
        works_tagged(st, tg, b0, owner, ks, below),
        slots_from(st, tg, b0, owner, lo, hi),
        !(w is Exit),
        w matches Work::Enter { id, .. } ==> t.0 == owner && 0 <= t.1 < ks.len() && ks[t.1] == id && id.spec_index() < below,
    ensures
        works_tagged(st.push(w), tg.push(t), b0, owner, ks, below),
        slots_from(st.push(w), tg.push(t), b0, owner, lo, hi),
        w is Enter ==> slot_at(st.push(w), tg.push(t), b0, owner, t.1),
{
    reveal(works_tagged);
    reveal(slots_from);
    let s2 = st.push(w);
    let t2 = tg.push(t);
    assert forall|i: int| b0 <= i < s2.len() implies !(#[trigger] s2[i] is Exit) && (s2[i] matches Work::Enter { id, .. } ==> {
        &&& t2[i].0 == owner
        &&& 0 <= t2[i].1 < ks.len()
        &&& ks[t2[i].1] == id
        &&& id.spec_index() < below
    }) by {
        if i < st.len() {
            assert(s2[i] == st[i] && t2[i] == tg[i]);
        }
    }
    assert forall|s: int| lo <= s < hi implies #[trigger] slot_at(s2, t2, b0, owner, s) by {
        assert(slot_at(st, tg, b0, owner, s));
        let i = choose|i: int| b0 <= i < st.len() && st[i] is Enter && #[trigger] tg[i] == (owner, s);
        assert(s2[i] == st[i] && t2[i] == tg[i]);
    }
    if w is Enter {
        assert(s2[st.len() as int] == w && t2[st.len() as int] == t);
    }
}

/// Popping a work that enters nothing keeps the tags and the slots
/// entered.
proof fn lemma_tag_pop(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, ks: Seq<ast::NodeId>, below: int, lo: int, hi: int)
    requires
        tg.len() == st.len(),
        0 <= b0 < st.len(),
        works_tagged(st, tg, b0, owner, ks, below),
        slots_from(st, tg, b0, owner, lo, hi),
        !(st.last() is Enter),
    ensures
        works_tagged(st.drop_last(), tg.drop_last(), b0, owner, ks, below),
        slots_from(st.drop_last(), tg.drop_last(), b0, owner, lo, hi),
{
    reveal(works_tagged);
    reveal(slots_from);
    let s2 = st.drop_last();
    let t2 = tg.drop_last();
    assert forall|i: int| b0 <= i < s2.len() implies !(#[trigger] s2[i] is Exit) && (s2[i] matches Work::Enter { id, .. } ==> {
        &&& t2[i].0 == owner
        &&& 0 <= t2[i].1 < ks.len()
        &&& ks[t2[i].1] == id
        &&& id.spec_index() < below
    }) by {
        assert(s2[i] == st[i] && t2[i] == tg[i]);
    }
    assert forall|s: int| lo <= s < hi implies #[trigger] slot_at(s2, t2, b0, owner, s) by {
        assert(slot_at(st, tg, b0, owner, s));
        let i = choose|i: int| b0 <= i < st.len() && st[i] is Enter && #[trigger] tg[i] == (owner, s);
        assert(i != st.len() - 1);
        assert(s2[i] == st[i] && t2[i] == tg[i]);
    }
}

/// `st`, tagged `tg`, is `st0` (tagged `tg0`) and works above it that
/// leave nothing and enter children of `owner` from `ks`, below `below`
/// ([`works_tagged`]), slots `lo` to `hi` among them.
#[verifier::opaque]
spec fn tagged(
    st: Seq<Work>,
    tg: Seq<(int, int)>,
    st0: Seq<Work>,
    tg0: Seq<(int, int)>,
    owner: int,
    ks: Seq<ast::NodeId>,
    below: int,
    lo: int,
    hi: int,
) -> bool {
    let b0 = st0.len() as int;
    &&& tg.len() == st.len()
    &&& st.len() >= b0
    &&& st.subrange(0, b0) == st0
    &&& tg.subrange(0, b0) == tg0
    &&& works_tagged(st, tg, b0, owner, ks, below)
    &&& slots_from(st, tg, b0, owner, lo, hi)
}

/// [`tagged`] with slots `0` to `k` of children below `owner`.
spec fn tagged_upto(st: Seq<Work>, tg: Seq<(int, int)>, st0: Seq<Work>, tg0: Seq<(int, int)>, owner: int, ks: Seq<ast::NodeId>, k: int) -> bool {
    tagged(st, tg, st0, tg0, owner, ks, owner, 0, k)
}

/// Queueing child `ks[s]` from slot `s`, just below or just above the
/// slots queued, adds slot `s`.
proof fn lemma_tagged_push(
    st: Seq<Work>,
    tg: Seq<(int, int)>,
    st0: Seq<Work>,
    tg0: Seq<(int, int)>,
    owner: int,
    ks: Seq<ast::NodeId>,
    below: int,
    lo: int,
    hi: int,
    s: int,
    reset: bool,
)
    requires
        tagged(st, tg, st0, tg0, owner, ks, below, lo, hi),
        0 <= s < ks.len(),
        s == hi || s == lo - 1,
        lo <= hi,
        ks[s].spec_index() < below,
    ensures
        tagged(
            st.push(Work::Enter { id: ks[s], reset }),
            tg.push((owner, s)),
            st0,
            tg0,
            owner,
            ks,
            below,
            if s == hi { lo } else { s },
            if s == hi { hi + 1 } else { hi },
        ),
{
    reveal(tagged);
    reveal(slots_from);
    let w = Work::Enter { id: ks[s], reset };
    let b0 = st0.len() as int;
    lemma_tag_push(st, tg, w, (owner, s), b0, owner, ks, below, lo, hi);
    assert(st.push(w).subrange(0, b0) =~= st.subrange(0, b0));
    assert(tg.push((owner, s)).subrange(0, b0) =~= tg.subrange(0, b0));
    let l2 = if s == hi { lo } else { s };
    let h2 = if s == hi { hi + 1 } else { hi };
    assert forall|x: int| l2 <= x < h2 implies #[trigger] slot_at(st.push(w), tg.push((owner, s)), b0, owner, x) by {
        if x != s {
            assert(slot_at(st.push(w), tg.push((owner, s)), b0, owner, x));
        }
    }
}

/// Queueing a work that enters and leaves nothing keeps what is queued.
proof fn lemma_tagged_mark(
    st: Seq<Work>,
    tg: Seq<(int, int)>,
    st0: Seq<Work>,
    tg0: Seq<(int, int)>,
    owner: int,
    ks: Seq<ast::NodeId>,
    below: int,
    lo: int,
    hi: int,
    w: Work,
)
    requires
        tagged(st, tg, st0, tg0, owner, ks, below, lo, hi),
        !(w is Enter),
        !(w is Exit),
    ensures
        tagged(st.push(w), tg.push((-1int, -1int)), st0, tg0, owner, ks, below, lo, hi),
{
    reveal(tagged);
    let b0 = st0.len() as int;
    lemma_tag_push(st, tg, w, (-1int, -1int), b0, owner, ks, below, lo, hi);
    assert(st.push(w).subrange(0, b0) =~= st.subrange(0, b0));
    assert(tg.push((-1int, -1int)).subrange(0, b0) =~= tg.subrange(0, b0));
}

/// Nothing queued yet on `st0`.
proof fn lemma_tagged_start(st0: Seq<Work>, tg0: Seq<(int, int)>, owner: int, ks: Seq<ast::NodeId>, below: int, k: int)
    requires
        tg0.len() == st0.len(),
    ensures
        tagged(st0, tg0, st0, tg0, owner, ks, below, k, k),
{
    reveal(tagged);
    reveal(works_tagged);
    reveal(slots_from);
    assert(st0.subrange(0, st0.len() as int) =~= st0);
    assert(tg0.subrange(0, st0.len() as int) =~= tg0);
}

/// Children queued below `below <= owner` from a list `ks1` that starts
/// `ks` are queued from `ks`.
proof fn lemma_tagged_of(
    st: Seq<Work>,
    tg: Seq<(int, int)>,
    st0: Seq<Work>,
    tg0: Seq<(int, int)>,
    owner: int,
    ks1: Seq<ast::NodeId>,
    ks: Seq<ast::NodeId>,
    below: int,
)
    requires
        tagged(st, tg, st0, tg0, owner, ks1, below, 0, ks1.len() as int),
        below <= owner,
        ks1.len() <= ks.len(),
        forall|j: int| 0 <= j < ks1.len() ==> ks[j] == ks1[j],
    ensures
        tagged_upto(st, tg, st0, tg0, owner, ks, ks1.len() as int),
{
    reveal(tagged);
    lemma_tagged_widen(st, tg, st0.len() as int, owner, ks1, ks, below);
}

/// Popping a work above `st0` that enters nothing keeps what is queued.
proof fn lemma_tagged_pop(st: Seq<Work>, tg: Seq<(int, int)>, st0: Seq<Work>, tg0: Seq<(int, int)>, owner: int, ks: Seq<ast::NodeId>, k: int)
    requires
        tagged_upto(st, tg, st0, tg0, owner, ks, k),
        st.len() > st0.len(),
        !(st.last() is Enter),
    ensures
        tagged_upto(st.drop_last(), tg.drop_last(), st0, tg0, owner, ks, k),
        st.drop_last().subrange(0, st0.len() as int) == st0,
{
    reveal(tagged);
    lemma_tag_pop(st, tg, st0.len() as int, owner, ks, owner, 0, k);
    assert(st.drop_last().subrange(0, st0.len() as int) =~= st.subrange(0, st0.len() as int));
    assert(tg.drop_last().subrange(0, st0.len() as int) =~= tg.subrange(0, st0.len() as int));
}

/// The stack and tags below what is queued are `st0`'s.
proof fn lemma_tagged_base(st: Seq<Work>, tg: Seq<(int, int)>, st0: Seq<Work>, tg0: Seq<(int, int)>, owner: int, ks: Seq<ast::NodeId>, below: int, lo: int, hi: int)
    requires
        tagged(st, tg, st0, tg0, owner, ks, below, lo, hi),
    ensures
        tg.len() == st.len(),
        st.len() >= st0.len(),
        st.subrange(0, st0.len() as int) == st0,
        tg.subrange(0, st0.len() as int) == tg0,
{
    reveal(tagged);
}

/// Slots `k + 1` to `hi` and slot `k` are slots `k` to `hi`.
proof fn lemma_slots_down(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, k: int, hi: int)
    requires
        slots_from(st, tg, b0, owner, k + 1, hi),
        slot_at(st, tg, b0, owner, k),
    ensures
        slots_from(st, tg, b0, owner, k, hi),
{
    reveal(slots_from);
    assert forall|s: int| k <= s < hi implies #[trigger] slot_at(st, tg, b0, owner, s) by {
        if s > k {
            assert(slot_at(st, tg, b0, owner, s));
        }
    }
}

/// Children queued from a list `ks1` that starts `ks2`, below `below <=
/// owner`, are queued from `ks2`.
proof fn lemma_tagged_widen(st: Seq<Work>, tg: Seq<(int, int)>, b0: int, owner: int, ks1: Seq<ast::NodeId>, ks2: Seq<ast::NodeId>, below: int)
    requires
        works_tagged(st, tg, b0, owner, ks1, below),
        below <= owner,
        ks1.len() <= ks2.len(),
        forall|j: int| 0 <= j < ks1.len() ==> ks2[j] == ks1[j],
    ensures
        works_tagged(st, tg, b0, owner, ks2, owner),
{
    reveal(works_tagged);
    assert forall|i: int| b0 <= i < st.len() implies !(#[trigger] st[i] is Exit) && (st[i] matches Work::Enter { id, .. } ==> {
        &&& tg[i].0 == owner
        &&& 0 <= tg[i].1 < ks2.len()
        &&& ks2[tg[i].1] == id
        &&& id.spec_index() < owner
    }) by {
        assert(!(st[i] is Exit));
    }
}

/// One child `ks[0]` queued on `sx` from slot 0 of `owner`.
proof fn lemma_tag_one(sx: Seq<Work>, tx: Seq<(int, int)>, w: Work, owner: int, ks: Seq<ast::NodeId>, below: int)
    requires
        sx.len() == tx.len(),
        ks.len() == 1,
        w == (Work::Enter { id: ks[0], reset: false }),
        ks[0].spec_index() < below,
        below == owner,
    ensures
        tagged_upto(sx.push(w), tx.push((owner, 0int)), sx, tx, owner, ks, 1),
{
    lemma_tagged_start(sx, tx, owner, ks, owner, 0);
    lemma_tagged_push(sx, tx, sx, tx, owner, ks, owner, 0, 0, 0, false);
}

/// A `(?|` group's body queued on `sx` after its `ResetEnd`, from slot 0
/// of `owner`.
proof fn lemma_tag_reset(sx: Seq<Work>, tx: Seq<(int, int)>, child: ast::NodeId, owner: int, ks: Seq<ast::NodeId>)
    requires
        sx.len() == tx.len(),
        ks == seq![child],
        child.spec_index() < owner,
    ensures
        tagged_upto(
            sx.push(Work::ResetEnd).push(Work::Enter { id: child, reset: true }),
            tx.push((-1int, -1int)).push((owner, 0int)),
            sx,
            tx,
            owner,
            ks,
            1,
        ),
{
    lemma_tagged_start(sx, tx, owner, ks, owner, 0);
    lemma_tagged_mark(sx, tx, sx, tx, owner, ks, owner, 0, 0, Work::ResetEnd);
    lemma_tagged_push(sx.push(Work::ResetEnd), tx.push((-1int, -1int)), sx, tx, owner, ks, owner, 0, 0, 0, true);
}

/// No child queued on `sx`.
proof fn lemma_tag_none(sx: Seq<Work>, tx: Seq<(int, int)>, owner: int, ks: Seq<ast::NodeId>)
    requires
        ks.len() == 0,
        sx.len() == tx.len(),
    ensures
        tagged_upto(sx, tx, sx, tx, owner, ks, 0),
{
    lemma_tagged_start(sx, tx, owner, ks, owner, 0);
}

/// [`Walker::enter`]'s result as [`entered_tags`] states it, from its
/// `Exit` pushed onto `s0` (`wx`) and its children queued above it.
proof fn lemma_entered_tags(s0: Seq<Work>, t0: Seq<(int, int)>, wx: Walker, w: Walker, id: ast::NodeId, v0: Seq<bool>)
    requires
        s0.len() == t0.len(),
        wx.stack@ == s0.push(Work::Exit(id)),
        wx.tags@ == t0.push((-1int, -1int)),
        tagged_upto(w.stack@, w.tags@, wx.stack@, wx.tags@, id.spec_index() as int, akids(w.ast, id), akids(w.ast, id).len() as int),
        id.spec_index() < v0.len(),
        !v0[id.spec_index() as int],
        wx.visited@ == v0.update(id.spec_index() as int, true),
        w.visited@.len() == v0.len(),
        w.visited@ == wx.visited@ || forall|k: int| 0 <= k < wx.visited@.len() && #[trigger] wx.visited@[k] ==> w.visited@[k],
    ensures
        entered_tags(s0, t0, w, id, v0),
{
    assert(wx.visited@[id.spec_index() as int]);
    assert forall|k: int| 0 <= k < v0.len() && #[trigger] v0[k] implies w.visited@[k] by {
        assert(wx.visited@[k]);
    }
    reveal(entered_tags);
    reveal(tagged);
    let b = s0.len() as int;
    assert(w.stack@.subrange(0, b) =~= wx.stack@.subrange(0, b));
    assert(wx.stack@.subrange(0, b) =~= s0);
    assert(w.tags@.subrange(0, b) =~= wx.tags@.subrange(0, b));
    assert(wx.tags@.subrange(0, b) =~= t0);
    assert(w.stack@[b] == w.stack@.subrange(0, wx.stack@.len() as int)[b]);
}

// The builder's side: [`Builder::exit`] of node `id` links only the IR
// nodes `id`'s children lowered to ([`kid_ir`]) and nodes it adds itself.

/// AST node `x` has an IR node in `ir_of`.
spec fn hl(ir_of: Seq<Option<NodeId>>, x: ast::NodeId) -> bool {
    x.spec_index() < ir_of.len() && ir_of[x.spec_index() as int] is Some
}

/// The index of AST node `x`'s IR node in `ir_of`.
spec fn irx(ir_of: Seq<Option<NodeId>>, x: ast::NodeId) -> int {
    ir_of[x.spec_index() as int]->Some_0.spec_index() as int
}

/// IR index `c` is the node some child slot of AST node `id` lowered to.
spec fn kid_ir(a: &Ast, ir_of: Seq<Option<NodeId>>, id: ast::NodeId, c: int) -> bool {
    exists|s: int| 0 <= s < akids(a, id).len() && hl(ir_of, akids(a, id)[s]) && #[trigger] irx(ir_of, akids(a, id)[s]) == c
}

/// What [`Builder::exit`] of `id` may link: the IR nodes of `id`'s child
/// slots are free in a forest, one per slot.
#[verifier::opaque]
spec fn avail(a: &Ast, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, id: ast::NodeId) -> bool {
    let ks = akids(a, id);
    &&& super::tree(nodes)
    &&& forall|s: int| 0 <= s < ks.len() && hl(ir_of, ks[s]) ==> super::free(nodes, #[trigger] irx(ir_of, ks[s])) && irx(ir_of, ks[s]) < nodes.len()
    &&& forall|s1: int, s2: int|
        0 <= s1 < ks.len() && 0 <= s2 < ks.len() && s1 != s2 && hl(ir_of, ks[s1]) && hl(ir_of, ks[s2]) ==> #[trigger] irx(
            ir_of,
            ks[s1],
        ) != #[trigger] irx(ir_of, ks[s2])
}

/// What [`Builder::child`] of AST node `x` gave, the arena going from `n0`
/// to `n1`: `x`'s IR node, or an empty node added. Opaque, so that the
/// builder functions that call it carry no `ir_of` terms for the arena's
/// invariant to match.
#[verifier::opaque]
spec fn child_got(ir_of: Seq<Option<NodeId>>, n0: Seq<Node>, n1: Seq<Node>, x: ast::NodeId, i: NodeId) -> bool {
    &&& super::grow(n0, n1)
    &&& i.spec_index() < n1.len()
    &&& ((hl(ir_of, x) && i.spec_index() == irx(ir_of, x) && n1 == n0) || (i.spec_index() == n0.len() && n1.len() == n0.len() + 1))
}

/// [`Builder::child`] adds at most childless nodes.
proof fn lemma_child_grow(ir_of: Seq<Option<NodeId>>, n0: Seq<Node>, n1: Seq<Node>, x: ast::NodeId, i: NodeId)
    requires
        child_got(ir_of, n0, n1, x, i),
    ensures
        super::grow(n0, n1),
        i.spec_index() < n1.len(),
{
    reveal(child_got);
}

/// [`Builder::child`] of slot `s` of `id`, not picked before, from an arena
/// `cur` grown from `nodes`: [`picks`] grows by it.
proof fn lemma_picks_child(
    a: &Ast,
    nodes: Seq<Node>,
    ir_of: Seq<Option<NodeId>>,
    id: ast::NodeId,
    out: Seq<NodeId>,
    sl: Seq<int>,
    cur: Seq<Node>,
    cur2: Seq<Node>,
    x: NodeId,
    s: int,
)
    requires
        avail(a, nodes, ir_of, id),
        picks(a, ir_of, nodes.len() as int, id, out, sl, cur.len() as int),
        nodes.len() <= cur.len(),
        0 <= s < akids(a, id).len(),
        forall|j: int| 0 <= j < sl.len() ==> sl[j] != s,
        child_got(ir_of, cur, cur2, akids(a, id)[s], x),
    ensures
        picks(a, ir_of, nodes.len() as int, id, out.push(x), sl.push(s), cur2.len() as int),
        super::grow(cur, cur2),
        x.spec_index() < cur2.len(),
{
    reveal(child_got);
    lemma_picks_push(a, nodes, ir_of, id, out, sl, cur.len() as int, x, s, cur2.len() as int);
}

/// The repeated item's node ([`Builder::child`] of slot 0) in an
/// [`rframe`] from `n0`.
proof fn lemma_cand_child(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, x: NodeId)
    requires
        avail(a, n0, ir0, id),
        super::below_all(n0),
        super::below_all(cur),
        akids(a, id).len() == 1,
        child_got(ir0, n0, cur, akids(a, id)[0], x),
    ensures
        rframe(a, n0, ir0, id, cur),
        cand(a, n0, ir0, id, cur, x),
{
    reveal(child_got);
    lemma_rframe_start(a, n0, ir0, id);
    lemma_rframe_grow(a, n0, ir0, id, n0, cur);
    lemma_avail(a, n0, ir0, id, 0);
}

/// What [`avail`] says of the arena and of slot `s`.
proof fn lemma_avail(a: &Ast, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, id: ast::NodeId, s: int)
    requires
        avail(a, nodes, ir_of, id),
    ensures
        super::tree(nodes),
        0 <= s < akids(a, id).len() && hl(ir_of, akids(a, id)[s]) ==> {
            &&& super::free(nodes, irx(ir_of, akids(a, id)[s]))
            &&& irx(ir_of, akids(a, id)[s]) < nodes.len()
            &&& kid_ir(a, ir_of, id, irx(ir_of, akids(a, id)[s]))
        },
{
    reveal(avail);
}

/// An arena that is [`avail`] is an [`rframe`] from itself.
proof fn lemma_rframe_start(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId)
    requires
        avail(a, n0, ir0, id),
        super::below_all(n0),
    ensures
        rframe(a, n0, ir0, id, n0),
{
    reveal(avail);
    reveal(rframe);
    reveal(frame);
}

/// `x` is what child slot `s` of `id` gave, from a builder whose arena had
/// `n0` nodes: the slot's IR node, or a node added since, below `lim`.
spec fn pick(a: &Ast, ir_of: Seq<Option<NodeId>>, n0: int, id: ast::NodeId, s: int, x: int, lim: int) -> bool {
    &&& 0 <= s < akids(a, id).len()
    &&& x < lim
    &&& (hl(ir_of, akids(a, id)[s]) && x == irx(ir_of, akids(a, id)[s])) || n0 <= x
}

/// The ids `out` are what the slots `sl` of `id` gave ([`pick`]), each
/// slot once, all distinct and below `lim`.
#[verifier::opaque]
spec fn picks(a: &Ast, ir_of: Seq<Option<NodeId>>, n0: int, id: ast::NodeId, out: Seq<NodeId>, sl: Seq<int>, lim: int) -> bool {
    &&& sl.len() == out.len()
    &&& forall|j: int| 0 <= j < out.len() ==> pick(a, ir_of, n0, id, #[trigger] sl[j], out[j].spec_index() as int, lim)
    &&& forall|j1: int, j2: int| 0 <= j1 < j2 < out.len() ==> #[trigger] sl[j1] != #[trigger] sl[j2]
    &&& forall|j1: int, j2: int| 0 <= j1 < j2 < out.len() ==> (#[trigger] out[j1]).spec_index() != (#[trigger] out[j2]).spec_index()
}

/// Nothing picked yet.
proof fn lemma_picks_empty(a: &Ast, ir_of: Seq<Option<NodeId>>, n0: int, id: ast::NodeId, lim: int)
    ensures
        picks(a, ir_of, n0, id, Seq::empty(), Seq::empty(), lim),
{
    reveal(picks);
}

/// What [`picks`] says of the `j`th id.
proof fn lemma_picks_at(a: &Ast, ir_of: Seq<Option<NodeId>>, n0: int, id: ast::NodeId, out: Seq<NodeId>, sl: Seq<int>, lim: int, j: int)
    requires
        picks(a, ir_of, n0, id, out, sl, lim),
        0 <= j < out.len(),
    ensures
        pick(a, ir_of, n0, id, sl[j], out[j].spec_index() as int, lim),
        sl.len() == out.len(),
{
    reveal(picks);
}

/// A kind of no children is a [`kind_fresh`] one, the arena unchanged.
proof fn lemma_kind_fresh_none(n0: Seq<Node>, ir0: Seq<Option<NodeId>>, kind: NodeKind)
    requires
        super::tree(n0),
        super::kids(&kind).len() == 0,
    ensures
        kind_fresh(n0, ir0, n0, ir0, kind),
{
    reveal(kind_fresh);
}

/// Adding to `out` the node slot `s` gave, not given before: its IR node,
/// or the node added at `lim`, keeps [`picks`].
proof fn lemma_picks_push(
    a: &Ast,
    nodes: Seq<Node>,
    ir_of: Seq<Option<NodeId>>,
    id: ast::NodeId,
    out: Seq<NodeId>,
    sl: Seq<int>,
    lim: int,
    x: NodeId,
    s: int,
    lim2: int,
)
    requires
        avail(a, nodes, ir_of, id),
        picks(a, ir_of, nodes.len() as int, id, out, sl, lim),
        nodes.len() <= lim <= lim2,
        0 <= s < akids(a, id).len(),
        forall|j: int| 0 <= j < sl.len() ==> sl[j] != s,
        (hl(ir_of, akids(a, id)[s]) && x.spec_index() == irx(ir_of, akids(a, id)[s])) || (x.spec_index() == lim && lim
            < lim2),
        x.spec_index() < lim2,
    ensures
        picks(a, ir_of, nodes.len() as int, id, out.push(x), sl.push(s), lim2),
{
    reveal(avail);
    reveal(picks);
    let o2 = out.push(x);
    let s2 = sl.push(s);
    let ks = akids(a, id);
    let n0 = nodes.len() as int;
    assert forall|j: int| 0 <= j < o2.len() implies pick(a, ir_of, n0, id, #[trigger] s2[j], o2[j].spec_index() as int, lim2) by {
        if j < out.len() {
            assert(s2[j] == sl[j] && o2[j] == out[j]);
            assert(pick(a, ir_of, n0, id, sl[j], out[j].spec_index() as int, lim));
        }
    }
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < o2.len() implies #[trigger] s2[j1] != #[trigger] s2[j2] by {
        if j2 < out.len() {
            assert(s2[j1] == sl[j1] && s2[j2] == sl[j2]);
        } else {
            assert(s2[j1] == sl[j1]);
        }
    }
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < o2.len() implies (#[trigger] o2[j1]).spec_index() != (#[trigger] o2[j2]).spec_index() by {
        if j2 < out.len() {
            assert(o2[j1] == out[j1] && o2[j2] == out[j2]);
        } else {
            assert(o2[j1] == out[j1] && o2[j2] == x);
            let y = out[j1].spec_index() as int;
            assert(pick(a, ir_of, n0, id, sl[j1], y, lim));
            if x.spec_index() != lim {
                // Both from slots, or `y` added since and `x` an older node.
                if hl(ir_of, ks[sl[j1]]) && y == irx(ir_of, ks[sl[j1]]) {
                    assert(irx(ir_of, ks[sl[j1]]) != irx(ir_of, ks[s]));
                }
            }
        }
    }
}

/// A node's children, from what [`picks`] gave, with only childless
/// nodes added since ([`super::grow`]): free, distinct, and each a slot's
/// node, an added one, or one already taken.
#[verifier::opaque]
spec fn kids_ok(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, nodes: Seq<Node>, id: ast::NodeId, ks: Seq<NodeId>) -> bool {
    &&& forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ks[j]).spec_index() < nodes.len()
    &&& forall|j: int| 0 <= j < ks.len() ==> super::free(nodes, (#[trigger] ks[j]).spec_index() as int)
    &&& forall|j: int|
        0 <= j < ks.len() ==> {
            let c = (#[trigger] ks[j]).spec_index() as int;
            c >= n0.len() || kid_ir(a, ir0, id, c) || !super::free(n0, c)
        }
    &&& forall|j1: int, j2: int| 0 <= j1 < j2 < ks.len() ==> (#[trigger] ks[j1]).spec_index() != (#[trigger] ks[j2]).spec_index()
}

/// Every free node of `n0` that no child slot of `id` lowered to is free
/// in `nodes`.
#[verifier::opaque]
spec fn frame(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, nodes: Seq<Node>, id: ast::NodeId) -> bool {
    forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) ==> super::free(nodes, c)
}

/// What [`Builder::exit_kind`] of `id` did from arena `n0` and map `ir0`
/// to `nodes` and `ir_of`, returning `k`: kept a forest, took no free node
/// but its children's, and either returned a kind whose children it may
/// link ([`kids_ok`]), or made `id` stand for a free child's node.
#[verifier::opaque]
spec fn kind_ok(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    nodes: Seq<Node>,
    ir_of: Seq<Option<NodeId>>,
    id: ast::NodeId,
    k: Option<NodeKind>,
) -> bool {
    &&& super::tree(nodes)
    &&& nodes.len() >= n0.len()
    &&& frame(a, n0, ir0, nodes, id)
    &&& ir_of.len() == ir0.len()
    &&& match k {
        Some(kind) => ir_of == ir0 && kids_ok(a, n0, ir0, nodes, id, super::kids(&kind)),
        None => ir_of == ir0 || (ir_of.len() == ir0.len() && id.spec_index() < ir_of.len() && (forall|x: int|
            0 <= x < ir_of.len() && x != id.spec_index() ==> #[trigger] ir_of[x] == ir0[x]) && hl(ir_of, id) && super::free(
            nodes,
            irx(ir_of, id),
        ) && kid_ir(a, ir0, id, irx(ir_of, id))),
    }
}

/// What [`Builder::exit`] of `id` did from arena `n0` and map `ir0` to
/// `nodes` and `ir_of`: kept a forest, took no free node but its
/// children's, and recorded for `id`, if anything, a free node, added or
/// a child's.
#[verifier::opaque]
spec fn linked(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, id: ast::NodeId) -> bool {
    &&& super::tree(nodes)
    &&& nodes.len() >= n0.len()
    &&& frame(a, n0, ir0, nodes, id)
    &&& ir_of.len() == ir0.len()
    &&& forall|x: int| 0 <= x < ir_of.len() && x != id.spec_index() ==> #[trigger] ir_of[x] == ir0[x]
    &&& id.spec_index() < ir_of.len() ==> ir_of[id.spec_index() as int] == ir0[id.spec_index() as int] || (hl(ir_of, id)
        && super::free(nodes, irx(ir_of, id)) && (irx(ir_of, id) >= n0.len() || kid_ir(a, ir0, id, irx(ir_of, id))))
}

/// A kind of no children, with the arena and map unchanged.
proof fn lemma_kind_none(a: &Ast, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, id: ast::NodeId, k: Option<NodeKind>)
    requires
        avail(a, nodes, ir_of, id),
        k matches Some(kind) ==> super::kids(&kind).len() == 0,
    ensures
        kind_ok(a, nodes, ir_of, nodes, ir_of, id, k),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
}

/// A kind whose children are nodes added since `n0`, free and distinct,
/// in a forest that took no node free in `n0`: what `[[:<:]]` and
/// `[[:>:]]` lower to.
#[verifier::opaque]
spec fn kind_fresh(n0: Seq<Node>, ir0: Seq<Option<NodeId>>, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, kind: NodeKind) -> bool {
    let ks = super::kids(&kind);
    &&& super::tree(nodes)
    &&& nodes.len() >= n0.len()
    &&& forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) ==> super::free(nodes, c)
    &&& ir_of == ir0
    &&& forall|j: int| 0 <= j < ks.len() ==> n0.len() <= (#[trigger] ks[j]).spec_index() < nodes.len()
    &&& forall|j: int| 0 <= j < ks.len() ==> super::free(nodes, (#[trigger] ks[j]).spec_index() as int)
    &&& forall|j1: int, j2: int| 0 <= j1 < j2 < ks.len() ==> (#[trigger] ks[j1]).spec_index() != (#[trigger] ks[j2]).spec_index()
}

/// `[[:<:]]` or `[[:>:]]`: a boundary and a class added, then a lookaround
/// of the class, make `\b` and the lookaround a [`kind_fresh`] sequence.
#[verifier::spinoff_prover]
proof fn lemma_posix_fresh(
    n0: Seq<Node>,
    n1: Seq<Node>,
    n2: Seq<Node>,
    n3: Seq<Node>,
    ir: Seq<Option<NodeId>>,
    boundary: NodeId,
    word: NodeId,
    look: NodeId,
    kind: NodeKind,
)
    requires
        super::tree(n0),
        super::below_all(n0),
        super::below_all(n2),
        n1.len() == n0.len() + 1 && n1.drop_last() == n0 && super::kids(&n1.last().kind).len() == 0,
        n2.len() == n1.len() + 1 && n2.drop_last() == n1 && super::kids(&n2.last().kind).len() == 0,
        n3.len() == n2.len() + 1 && n3.drop_last() == n2 && super::kids(&n3.last().kind) == seq![word],
        super::children_below(&n3.last().kind, n2.len() as int),
        boundary.spec_index() == n0.len(),
        word.spec_index() == n1.len(),
        look.spec_index() == n2.len(),
        super::kids(&kind) == seq![boundary, look],
    ensures
        kind_fresh(n0, ir, n3, ir, kind),
{
    reveal(kind_fresh);
    assert(n1 =~= n0.push(n1.last()));
    assert(n2 =~= n1.push(n2.last()));
    assert(n3 =~= n2.push(n3.last()));
    super::lemma_grow_push(n0, n1.last());
    super::lemma_grow_push(n1, n2.last());
    super::lemma_grow_trans(n0, n1, n2);
    super::lemma_grow(n0, n2);
    let nl = n3.last();
    assert(super::kids(&nl.kind)[0] == word);
    assert(super::free(n2, word.spec_index() as int));
    super::lemma_tree_push(n2, nl);
    let ks = super::kids(&kind);
    assert(ks[0] == boundary && ks[1] == look);
    assert(super::free(n2, boundary.spec_index() as int));
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) implies super::free(n3, c) by {
        assert(super::free(n2, c));
        assert forall|j: int| 0 <= j < super::kids(&nl.kind).len() implies super::kids(&nl.kind)[j].spec_index() != c by {
            assert(super::kids(&nl.kind)[j] == word);
        }
    }
    assert forall|j: int| 0 <= j < super::kids(&nl.kind).len() implies super::kids(&nl.kind)[j].spec_index() != boundary.spec_index() by {
        assert(super::kids(&nl.kind)[j] == word);
    }
}

proof fn lemma_kind_fresh(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, nodes: Seq<Node>, ir_of: Seq<Option<NodeId>>, id: ast::NodeId, kind: NodeKind)
    requires
        kind_fresh(n0, ir0, nodes, ir_of, kind),
    ensures
        kind_ok(a, n0, ir0, nodes, ir_of, id, Some(kind)),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
}

/// A node that stands for the one child slot's node it picked, the arena
/// unchanged.
proof fn lemma_kind_alias(
    a: &Ast,
    nodes: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    ir1: Seq<Option<NodeId>>,
    id: ast::NodeId,
    only: NodeId,
    s: int,
)
    requires
        avail(a, nodes, ir0, id),
        pick(a, ir0, nodes.len() as int, id, s, only.spec_index() as int, nodes.len() as int),
        id.spec_index() < ir0.len(),
        ir1 == ir0.update(id.spec_index() as int, Some(only)),
    ensures
        kind_ok(a, nodes, ir0, nodes, ir1, id, None),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
    let x = akids(a, id)[s];
    assert(hl(ir0, x) && only.spec_index() == irx(ir0, x));
    assert(super::free(nodes, irx(ir0, x)));
    assert(kid_ir(a, ir0, id, only.spec_index() as int));
}

/// Children [`picks`] gave, with only childless nodes added since, make a
/// kind [`Builder::exit_kind`] may return.
proof fn lemma_kind_picks(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    nodes: Seq<Node>,
    id: ast::NodeId,
    kind: NodeKind,
    sl: Seq<int>,
)
    requires
        avail(a, n0, ir0, id),
        super::below_all(n0),
        super::grow(n0, nodes),
        picks(a, ir0, n0.len() as int, id, super::kids(&kind), sl, nodes.len() as int),
    ensures
        kind_ok(a, n0, ir0, nodes, ir0, id, Some(kind)),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
    super::lemma_grow(n0, nodes);
    let ks = super::kids(&kind);
    let akn = akids(a, id);
    assert forall|j: int| 0 <= j < ks.len() implies (#[trigger] ks[j]).spec_index() < nodes.len() && super::free(nodes, ks[j].spec_index() as int) && {
        let c = ks[j].spec_index() as int;
        c >= n0.len() || kid_ir(a, ir0, id, c) || !super::free(n0, c)
    } by {
        let c = ks[j].spec_index() as int;
        assert(pick(a, ir0, n0.len() as int, id, sl[j], c, nodes.len() as int));
        if c < n0.len() {
            assert(hl(ir0, akn[sl[j]]) && c == irx(ir0, akn[sl[j]]));
            assert(super::free(n0, irx(ir0, akn[sl[j]])));
            assert(kid_ir(a, ir0, id, c));
        }
    }
    assert(kids_ok(a, n0, ir0, nodes, id, ks));
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(nodes, c) by {}
}

/// A conditional group's children, gathered from arena `n0` into `cur`:
/// a forest that took no free node of `n0` but `id`'s children's, the ids
/// `ks` picked so far from the slots `sl` free in it, and every slot not
/// in `used` with its node still free.
#[verifier::opaque]
spec fn cpicks(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    id: ast::NodeId,
    cur: Seq<Node>,
    ks: Seq<NodeId>,
    sl: Seq<int>,
    used: Set<int>,
) -> bool {
    let akn = akids(a, id);
    &&& super::tree(cur)
    &&& super::below_all(cur)
    &&& cur.len() >= n0.len()
    &&& frame(a, n0, ir0, cur, id)
    &&& picks(a, ir0, n0.len() as int, id, ks, sl, cur.len() as int)
    &&& forall|j: int| 0 <= j < ks.len() ==> super::free(cur, (#[trigger] ks[j]).spec_index() as int)
    &&& forall|j: int| 0 <= j < sl.len() ==> used.contains(#[trigger] sl[j])
    &&& forall|s: int|
        0 <= s < akn.len() && !used.contains(s) && hl(ir0, akn[s]) ==> super::free(cur, #[trigger] irx(ir0, akn[s]))
}

/// Nothing gathered yet.
proof fn lemma_cpicks_start(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId)
    requires
        avail(a, n0, ir0, id),
        super::below_all(n0),
    ensures
        cpicks(a, n0, ir0, id, n0, Seq::empty(), Seq::empty(), Set::empty()),
{
    reveal(avail);
    reveal(picks);
    reveal(frame);
    reveal(cpicks);
}

/// [`Builder::child`] of slot `s`, not used before: its node, or an empty
/// node added at the end of `cur`.
proof fn lemma_cpicks_child(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    id: ast::NodeId,
    cur: Seq<Node>,
    cur2: Seq<Node>,
    ks: Seq<NodeId>,
    sl: Seq<int>,
    used: Set<int>,
    x: NodeId,
    s: int,
)
    requires
        avail(a, n0, ir0, id),
        cpicks(a, n0, ir0, id, cur, ks, sl, used),
        super::below_all(cur2),
        0 <= s < akids(a, id).len(),
        !used.contains(s),
        child_got(ir0, cur, cur2, akids(a, id)[s], x),
    ensures
        cpicks(a, n0, ir0, id, cur2, ks.push(x), sl.push(s), used.insert(s)),
{
    reveal(child_got);
    reveal(avail);
    reveal(frame);
    reveal(cpicks);
    let akn = akids(a, id);
    super::lemma_grow(cur, cur2);
    assert forall|j: int| 0 <= j < sl.len() implies sl[j] != s by {
        assert(used.contains(sl[j]));
    }
    lemma_picks_lim(a, ir0, n0.len() as int, id, ks, sl, cur.len() as int, cur.len() as int);
    lemma_picks_push(a, n0, ir0, id, ks, sl, cur.len() as int, x, s, cur2.len() as int);
    let k2 = ks.push(x);
    let s2 = sl.push(s);
    assert forall|j: int| 0 <= j < k2.len() implies super::free(cur2, (#[trigger] k2[j]).spec_index() as int) by {
        if j < ks.len() {
            assert(k2[j] == ks[j]);
            assert(super::free(cur, ks[j].spec_index() as int));
        } else {
            if x.spec_index() != cur.len() {
                assert(super::free(cur, irx(ir0, akn[s])));
            }
        }
    }
    assert forall|j: int| 0 <= j < s2.len() implies used.insert(s).contains(#[trigger] s2[j]) by {
        if j < sl.len() {
            assert(s2[j] == sl[j]);
        }
    }
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(cur2, c) by {
        assert(super::free(cur, c));
    }
    assert forall|t: int|
        0 <= t < akn.len() && !used.insert(s).contains(t) && hl(ir0, akn[t]) implies super::free(cur2, #[trigger] irx(ir0, akn[t])) by {
        assert(super::free(cur, irx(ir0, akn[t])));
    }
}

/// [`picks`] below a bound holds below a larger one.
proof fn lemma_picks_lim(a: &Ast, ir0: Seq<Option<NodeId>>, n0: int, id: ast::NodeId, ks: Seq<NodeId>, sl: Seq<int>, lim: int, lim2: int)
    requires
        picks(a, ir0, n0, id, ks, sl, lim),
        lim <= lim2,
    ensures
        picks(a, ir0, n0, id, ks, sl, lim2),
{
    reveal(picks);
    assert forall|j: int| 0 <= j < ks.len() implies pick(a, ir0, n0, id, #[trigger] sl[j], ks[j].spec_index() as int, lim2) by {
        assert(pick(a, ir0, n0, id, sl[j], ks[j].spec_index() as int, lim));
    }
}

/// Adding a node whose children are the ids gathered from position `i0`
/// on puts that node, labelled with slot `sl[i0]`, in their stead.
#[verifier::spinoff_prover]
proof fn lemma_cpicks_alt(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    id: ast::NodeId,
    cur: Seq<Node>,
    ks: Seq<NodeId>,
    sl: Seq<int>,
    used: Set<int>,
    i0: int,
    n: Node,
)
    requires
        avail(a, n0, ir0, id),
        cpicks(a, n0, ir0, id, cur, ks, sl, used),
        0 <= i0 < ks.len(),
        cur.len() <= usize::MAX,
        super::kids(&n.kind) == ks.subrange(i0, ks.len() as int),
        super::children_below(&n.kind, cur.len() as int),
    ensures
        cpicks(
            a,
            n0,
            ir0,
            id,
            cur.push(n),
            ks.subrange(0, i0).push(NodeId::spec_new(cur.len() as usize)),
            sl.subrange(0, i0).push(sl[i0]),
            used,
        ),
{
    reveal(avail);
    reveal(picks);
    reveal(frame);
    reveal(cpicks);
    let akn = akids(a, id);
    let kn = super::kids(&n.kind);
    let c2 = cur.push(n);
    let nn = NodeId::spec_new(cur.len() as usize);
    NodeId::lemma_index(nn, cur.len() as usize);
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < kn.len() implies (#[trigger] kn[j1]).spec_index() != (#[trigger] kn[j2]).spec_index() by {
        assert(kn[j1] == ks[i0 + j1] && kn[j2] == ks[i0 + j2]);
    }
    assert forall|j: int| 0 <= j < kn.len() implies super::free(cur, (#[trigger] kn[j]).spec_index() as int) by {
        assert(kn[j] == ks[i0 + j]);
    }
    super::lemma_tree_push(cur, n);
    // No node a slot not used gave, and none free in `n0` that no slot
    // gave, is among the new node's children.
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(c2, c) by {
        assert(super::free(cur, c));
        assert forall|j: int| 0 <= j < kn.len() implies kn[j].spec_index() != c by {
            assert(kn[j] == ks[i0 + j]);
            let x = ks[i0 + j].spec_index() as int;
            assert(pick(a, ir0, n0.len() as int, id, sl[i0 + j], x, cur.len() as int));
            if x < n0.len() {
                assert(kid_ir(a, ir0, id, x));
            }
        }
    }
    let k2 = ks.subrange(0, i0).push(nn);
    let s2 = sl.subrange(0, i0).push(sl[i0]);
    assert forall|j: int| 0 <= j < k2.len() implies pick(a, ir0, n0.len() as int, id, #[trigger] s2[j], k2[j].spec_index() as int, c2.len() as int) by {
        if j < i0 {
            assert(k2[j] == ks[j] && s2[j] == sl[j]);
            assert(pick(a, ir0, n0.len() as int, id, sl[j], ks[j].spec_index() as int, cur.len() as int));
        } else {
            assert(k2[j] == nn && s2[j] == sl[i0]);
            assert(pick(a, ir0, n0.len() as int, id, sl[i0], ks[i0].spec_index() as int, cur.len() as int));
        }
    }
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < k2.len() implies #[trigger] s2[j1] != #[trigger] s2[j2] by {
        assert(s2[j1] == sl[j1]);
        if j2 < i0 {
            assert(s2[j2] == sl[j2]);
        } else {
            assert(s2[j2] == sl[i0]);
        }
    }
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < k2.len() implies (#[trigger] k2[j1]).spec_index() != (#[trigger] k2[j2]).spec_index() by {
        assert(k2[j1] == ks[j1]);
        if j2 < i0 {
            assert(k2[j2] == ks[j2]);
        } else {
            assert(pick(a, ir0, n0.len() as int, id, sl[j1], ks[j1].spec_index() as int, cur.len() as int));
        }
    }
    assert forall|j: int| 0 <= j < k2.len() implies super::free(c2, (#[trigger] k2[j]).spec_index() as int) by {
        if j < i0 {
            assert(k2[j] == ks[j]);
            assert(super::free(cur, ks[j].spec_index() as int));
            assert forall|t: int| 0 <= t < kn.len() implies kn[t].spec_index() != ks[j].spec_index() by {
                assert(kn[t] == ks[i0 + t]);
            }
        }
    }
    assert forall|j: int| 0 <= j < s2.len() implies used.contains(#[trigger] s2[j]) by {
        if j < i0 {
            assert(s2[j] == sl[j]);
        } else {
            assert(s2[j] == sl[i0]);
        }
    }
    assert forall|t: int| 0 <= t < akn.len() && !used.contains(t) && hl(ir0, akn[t]) implies super::free(c2, #[trigger] irx(ir0, akn[t])) by {
        assert(super::free(cur, irx(ir0, akn[t])));
        assert forall|j: int| 0 <= j < kn.len() implies kn[j].spec_index() != irx(ir0, akn[t]) by {
            assert(kn[j] == ks[i0 + j]);
            let x = ks[i0 + j].spec_index() as int;
            let sj = sl[i0 + j];
            assert(pick(a, ir0, n0.len() as int, id, sj, x, cur.len() as int));
            assert(used.contains(sj));
            if hl(ir0, akn[sj]) && x == irx(ir0, akn[sj]) {
                assert(irx(ir0, akn[sj]) != irx(ir0, akn[t]));
            }
        }
    }
}

/// A kind whose children are distinct ids gathered ([`cpicks`]) is one
/// [`Builder::exit_kind`] may return.
proof fn lemma_cpicks_kind(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    id: ast::NodeId,
    cur: Seq<Node>,
    ks: Seq<NodeId>,
    sl: Seq<int>,
    used: Set<int>,
    kind: NodeKind,
    pm: Seq<int>,
)
    requires
        avail(a, n0, ir0, id),
        cpicks(a, n0, ir0, id, cur, ks, sl, used),
        pm.len() == super::kids(&kind).len(),
        forall|j: int| 0 <= j < pm.len() ==> 0 <= #[trigger] pm[j] < ks.len() && super::kids(&kind)[j] == ks[pm[j]],
        forall|j1: int, j2: int| 0 <= j1 < j2 < pm.len() ==> #[trigger] pm[j1] != #[trigger] pm[j2],
    ensures
        kind_ok(a, n0, ir0, cur, ir0, id, Some(kind)),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
    let kk = super::kids(&kind);
    let akn = akids(a, id);
    assert forall|j: int| 0 <= j < kk.len() implies (#[trigger] kk[j]).spec_index() < cur.len() && super::free(cur, kk[j].spec_index() as int) && {
        let c = kk[j].spec_index() as int;
        c >= n0.len() || kid_ir(a, ir0, id, c) || !super::free(n0, c)
    } by {
        let i = pm[j];
        assert(kk[j] == ks[i]);
        assert(super::free(cur, ks[i].spec_index() as int));
        assert(pick(a, ir0, n0.len() as int, id, sl[i], ks[i].spec_index() as int, cur.len() as int));
        let c = kk[j].spec_index() as int;
        if c < n0.len() {
            assert(hl(ir0, akn[sl[i]]) && c == irx(ir0, akn[sl[i]]));
            assert(kid_ir(a, ir0, id, c));
        }
    }
    assert forall|j1: int, j2: int| 0 <= j1 < j2 < kk.len() implies (#[trigger] kk[j1]).spec_index() != (#[trigger] kk[j2]).spec_index() by {
        let i1 = pm[j1];
        let i2 = pm[j2];
        assert(kk[j1] == ks[i1] && kk[j2] == ks[i2]);
        if i1 < i2 {
            assert(ks[i1].spec_index() != ks[i2].spec_index());
        } else {
            assert(ks[i2].spec_index() != ks[i1].spec_index());
        }
    }
}

/// A forest built from arena `n0` that took no free node of `n0` but `id`'s
/// children's.
#[verifier::opaque]
spec fn rframe(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>) -> bool {
    &&& super::tree(cur)
    &&& super::below_all(cur)
    &&& cur.len() >= n0.len()
    &&& frame(a, n0, ir0, cur, id)
}

/// Adding childless nodes keeps [`rframe`] and every free node free, and
/// leaves the added ones free.
proof fn lemma_rframe_grow(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, cur2: Seq<Node>)
    requires
        rframe(a, n0, ir0, id, cur),
        super::grow(cur, cur2),
        super::below_all(cur2),
    ensures
        rframe(a, n0, ir0, id, cur2),
        forall|x: int| super::free(cur, x) ==> #[trigger] super::free(cur2, x),
        forall|x: int| x >= cur.len() ==> #[trigger] super::free(cur2, x),
{
    reveal(rframe);
    reveal(frame);
    super::lemma_grow(cur, cur2);
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(cur2, c) by {
        assert(super::free(cur, c));
    }
}

/// Adding a node of one child `c`, free and added or a child slot's node,
/// keeps [`rframe`]; it takes only `c`, and is free itself.
proof fn lemma_rframe_link(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, n: Node, c: NodeId)
    requires
        rframe(a, n0, ir0, id, cur),
        super::kids(&n.kind) == seq![c],
        super::children_below(&n.kind, cur.len() as int),
        super::free(cur, c.spec_index() as int),
        c.spec_index() >= n0.len() || kid_ir(a, ir0, id, c.spec_index() as int) || !super::free(n0, c.spec_index() as int),
    ensures
        rframe(a, n0, ir0, id, cur.push(n)),
        super::free(cur.push(n), cur.len() as int),
        forall|x: int| super::free(cur, x) && x != c.spec_index() ==> #[trigger] super::free(cur.push(n), x),
{
    reveal(rframe);
    reveal(frame);
    let kn = super::kids(&n.kind);
    assert(kn[0] == c);
    super::lemma_tree_push(cur, n);
    assert forall|x: int| super::free(cur, x) && x != c.spec_index() implies #[trigger] super::free(cur.push(n), x) by {
        assert forall|j: int| 0 <= j < kn.len() implies kn[j].spec_index() != x by {
            assert(kn[j] == c);
        }
    }
    assert forall|x: int| 0 <= x < n0.len() && #[trigger] super::free(n0, x) && !kid_ir(a, ir0, id, x) implies super::free(cur.push(n), x) by {
        assert(super::free(cur, x));
    }
}

/// An [`rframe`] is a forest.
proof fn lemma_rframe_tree(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>)
    requires
        rframe(a, n0, ir0, id, cur),
    ensures
        super::tree(cur),
        cur.len() >= n0.len(),
{
    reveal(rframe);
}

/// An [`rframe`] changed only to free nodes, or keep them free, is one.
proof fn lemma_rframe_frees(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, cur2: Seq<Node>)
    requires
        rframe(a, n0, ir0, id, cur),
        super::tree(cur2),
        super::below_all(cur2),
        cur2.len() >= cur.len(),
        forall|x: int| super::free(cur, x) ==> #[trigger] super::free(cur2, x),
    ensures
        rframe(a, n0, ir0, id, cur2),
{
    reveal(rframe);
    reveal(frame);
    assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(cur2, c) by {
        assert(super::free(cur, c));
    }
}

/// `x` is free in `cur`, in it, and added since `n0` or a child slot's
/// node: a child [`Builder::exit_kind`] may link.
spec fn cand(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, x: NodeId) -> bool {
    &&& super::free(cur, x.spec_index() as int)
    &&& x.spec_index() < cur.len()
    &&& (x.spec_index() >= n0.len() || kid_ir(a, ir0, id, x.spec_index() as int) || !super::free(n0, x.spec_index() as int))
}

/// A kind whose children [`kids_ok`] allows, in an [`rframe`], is one
/// [`Builder::exit_kind`] may return.
proof fn lemma_kind_of(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, kind: NodeKind)
    requires
        rframe(a, n0, ir0, id, cur),
        forall|j: int| 0 <= j < super::kids(&kind).len() ==> cand(a, n0, ir0, id, cur, #[trigger] super::kids(&kind)[j]),
        forall|j1: int, j2: int|
            0 <= j1 < j2 < super::kids(&kind).len() ==> (#[trigger] super::kids(&kind)[j1]).spec_index() != (#[trigger] super::kids(
                &kind,
            )[j2]).spec_index(),
    ensures
        kind_ok(a, n0, ir0, cur, ir0, id, Some(kind)),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
}

/// A node `x` not free in an [`rframe`] was taken in `n0`, added, or a
/// child slot's.
proof fn lemma_rframe_taken(a: &Ast, n0: Seq<Node>, ir0: Seq<Option<NodeId>>, id: ast::NodeId, cur: Seq<Node>, x: int)
    requires
        rframe(a, n0, ir0, id, cur),
        !super::free(cur, x),
        x >= 0,
    ensures
        x >= n0.len() || kid_ir(a, ir0, id, x) || !super::free(n0, x),
{
    reveal(rframe);
    reveal(frame);
    if 0 <= x < n0.len() && super::free(n0, x) && !kid_ir(a, ir0, id, x) {
        assert(super::free(cur, x));
    }
}

/// A conditional group of the ids gathered: the "yes" branch's, the "no"
/// branch's, the callout's, then the assertion's.
proof fn lemma_cond_kind(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    id: ast::NodeId,
    cur: Seq<Node>,
    ks: Seq<NodeId>,
    sl: Seq<int>,
    used: Set<int>,
    kind: NodeKind,
)
    requires
        avail(a, n0, ir0, id),
        cpicks(a, n0, ir0, id, cur, ks, sl, used),
        kind matches NodeKind::Conditional(c) && {
            let nn: int = if c.no is Some { 1 } else { 0 };
            let na: int = if c.cond is Assertion { 1 } else { 0 };
            let nc: int = if c.cond matches Condition::Assertion { callout: Some(_), .. } { 1 } else { 0 };
            &&& ks.len() == 1 + nn + na + nc
            &&& ks[0] == c.yes
            &&& (c.no matches Some(n) ==> ks[1] == n)
            &&& (c.cond matches Condition::Assertion { callout, assertion } ==> {
                &&& ks[ks.len() - 1] == assertion
                &&& (callout matches Some(x) ==> ks[ks.len() - 2] == x)
            })
        },
    ensures
        kind_ok(a, n0, ir0, cur, ir0, id, Some(kind)),
{
    let c = kind->Conditional_0;
    let kk = super::kids(&kind);
    let pm: Seq<int> = if c.no is Some {
        if c.cond matches Condition::Assertion { callout: Some(_), .. } {
            seq![0, 1, 3, 2]
        } else if c.cond is Assertion {
            seq![0, 1, 2]
        } else {
            seq![0, 1]
        }
    } else {
        if c.cond matches Condition::Assertion { callout: Some(_), .. } {
            seq![0, 2, 1]
        } else if c.cond is Assertion {
            seq![0, 1]
        } else {
            seq![0]
        }
    };
    assert(pm.len() == kk.len());
    assert forall|j: int| 0 <= j < pm.len() implies 0 <= #[trigger] pm[j] < ks.len() && kk[j] == ks[pm[j]] by {}
    lemma_cpicks_kind(a, n0, ir0, id, cur, ks, sl, used, kind, pm);
}

/// [`kind_ok`] with the kind's node added and `id` recorded as it, or with
/// no kind, is [`linked`].
proof fn lemma_linked(
    a: &Ast,
    n0: Seq<Node>,
    ir0: Seq<Option<NodeId>>,
    n1: Seq<Node>,
    ir1: Seq<Option<NodeId>>,
    id: ast::NodeId,
    k: Option<NodeKind>,
    n2: Seq<Node>,
    ir2: Seq<Option<NodeId>>,
)
    requires
        kind_ok(a, n0, ir0, n1, ir1, id, k),
        k is Some ==> n1.len() <= usize::MAX,
        super::below_all(n1),
        match k {
            Some(kind) => {
                &&& super::children_below(&kind, n1.len() as int)
                &&& n2.len() == n1.len() + 1
                &&& n2.drop_last() == n1
                &&& n2.last().kind == kind
                &&& id.spec_index() < ir1.len()
                &&& ir2 == ir1.update(id.spec_index() as int, Some(NodeId::spec_new(n1.len() as usize)))
            },
            None => n2 == n1 && ir2 == ir1,
        },
    ensures
        linked(a, n0, ir0, n2, ir2, id),
{
    reveal(kind_ok);
    reveal(avail);
    reveal(picks);
    reveal(kids_ok);
    reveal(frame);
    reveal(kind_fresh);
    reveal(cpicks);
    reveal(rframe);
    reveal(linked);
    match k {
        Some(kind) => {
            let nn = n2.last();
            assert(n2 =~= n1.push(nn));
            let ks = super::kids(&kind);
            super::lemma_tree_push(n1, nn);
            NodeId::lemma_index(NodeId::spec_new(n1.len() as usize), n1.len() as usize);
            assert forall|c: int| 0 <= c < n0.len() && #[trigger] super::free(n0, c) && !kid_ir(a, ir0, id, c) implies super::free(
                n2,
                c,
            ) by {
                assert(super::free(n1, c));
                assert forall|j: int| 0 <= j < ks.len() implies ks[j].spec_index() != c by {
                    let x = ks[j].spec_index() as int;
                    assert(x >= n0.len() || kid_ir(a, ir0, id, x) || !super::free(n0, x));
                }
            }
            assert(irx(ir2, id) == n1.len());
        },
        None => {},
    }
}

// The build loop's side: the walk's history (`ent`: the slot each entered
// node was entered from; `ex`: the nodes left) ties the walker's tags to the
// builder's map ([`tinv`]).

/// The tag `t` of a work that enters `x`: the root's, or a child slot of
/// the node it names, which comes after `x`.
spec fn wtag(a: &Ast, x: ast::NodeId, t: (int, int)) -> bool {
    ||| (t == (-1int, 0int) && x == a.root)
    ||| (0 <= t.0 < a.nodes@.len() && 0 <= t.1 < akids_at(a, t.0).len() && akids_at(a, t.0)[t.1] == x && x.spec_index() < t.0)
}

/// Child slot `s` (`x`) of the node `q` whose `Exit` is work `i` was
/// entered from that slot, or a work above `i` will enter it.
spec fn slot_ok(st: Seq<Work>, tg: Seq<(int, int)>, ent: Map<int, (int, int)>, i: int, q: int, x: ast::NodeId, s: int) -> bool {
    ||| (ent.contains_key(x.spec_index() as int) && ent[x.spec_index() as int] == (q, s))
    ||| exists|i2: int| i < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (q, s)
}

/// AST node `x` was entered from a slot of a node already left: its IR
/// node is linked, or will never be.
spec fn taken(ent: Map<int, (int, int)>, ex: Set<int>, x: int) -> bool {
    ent.contains_key(x) && ex.contains(ent[x].0)
}

/// The IR index AST index `x` lowered to.
spec fn irxi(ir_of: Seq<Option<NodeId>>, x: int) -> int {
    ir_of[x]->Some_0.spec_index() as int
}

/// The build loop's forest invariant: the arena is a forest, every node
/// not taken that has an IR node has a free one of its own, and the walk's
/// works enter each child slot of a node not left yet once.
#[verifier::opaque]
spec fn tinv(w: Walker, b: Builder, ent: Map<int, (int, int)>, ex: Set<int>) -> bool {
    let st = w.stack@;
    let tg = w.tags@;
    let v = w.visited@;
    let a = w.ast;
    let n = a.nodes@.len() as int;
    &&& tg.len() == st.len()
    &&& v.len() == n
    &&& b.ast == a
    &&& b.ir_of@.len() == n
    &&& super::tree(b.nodes@)
    &&& forall|i: int| 0 <= i < st.len() && (#[trigger] st[i]) is Enter ==> wtag(a, st[i]->Enter_id, tg[i])
    &&& forall|i: int|
        0 <= i < st.len() && (#[trigger] st[i]) is Exit ==> {
            let q = st[i]->Exit_0.spec_index() as int;
            &&& q < n && v[q] && !ex.contains(q)
            &&& forall|s: int| 0 <= s < akids_at(a, q).len() ==> #[trigger] slot_ok(st, tg, ent, i, q, akids_at(a, q)[s], s)
        }
    &&& forall|i1: int, i2: int|
        0 <= i1 < i2 < st.len() && (#[trigger] st[i1]) is Exit && (#[trigger] st[i2]) is Exit ==> st[i1]->Exit_0.spec_index()
            != st[i2]->Exit_0.spec_index()
    &&& forall|x: int|
        #[trigger] ent.contains_key(x) ==> {
            let t = ent[x];
            &&& 0 <= x < n && v[x]
            &&& 0 <= t.0 < n && 0 <= t.1 < akids_at(a, t.0).len() && akids_at(a, t.0)[t.1].spec_index() == x && x < t.0
        }
    &&& forall|q: int|
        #[trigger] ex.contains(q) ==> 0 <= q < n && v[q] && forall|s: int|
            0 <= s < akids_at(a, q).len() ==> ent.contains_key(#[trigger] akids_at(a, q)[s].spec_index() as int) && ent[akids_at(
                a,
                q,
            )[s].spec_index() as int] == (q, s)
    &&& forall|x: int|
        0 <= x < n && (#[trigger] b.ir_of@[x]) is Some && !taken(ent, ex, x) ==> {
            &&& super::free(b.nodes@, irxi(b.ir_of@, x))
            &&& forall|y: int|
                0 <= y < n && y != x && (#[trigger] b.ir_of@[y]) is Some && irxi(b.ir_of@, y) == irxi(b.ir_of@, x) ==> taken(
                    ent,
                    ex,
                    y,
                )
        }
}

/// What [`tinv`] says of the stack's tags and the arena.
proof fn lemma_tinv_facts(w: Walker, b: Builder, ent: Map<int, (int, int)>, ex: Set<int>)
    requires
        tinv(w, b, ent, ex),
    ensures
        w.tags@.len() == w.stack@.len(),
        super::tree(b.nodes@),
{
    reveal(tinv);
}

/// A fresh walk and builder.
proof fn lemma_tinv_init(w: Walker, b: Builder)
    requires
        wfresh(w),
        b.fresh(),
        b.ast == w.ast,
    ensures
        tinv(w, b, Map::empty(), Set::empty()),
{
    reveal(tinv);
    reveal(wfresh);
    assert(w.stack@[0] == Work::Enter { id: w.ast.root, reset: false });
    assert(w.tags@[0] == (-1int, 0int));
}

/// Leaving node `id`, the work below the `(?|` works on top: its children
/// were entered from its slots, so their nodes are free and distinct.
#[verifier::spinoff_prover]
proof fn lemma_tinv_avail(w: Walker, b: Builder, ent: Map<int, (int, int)>, ex: Set<int>, id: ast::NodeId)
    requires
        tinv(w, b, ent, ex),
        skip_resets(w.stack@) > 0,
        w.stack@[skip_resets(w.stack@) - 1] == Work::Exit(id),
        forall|x: int| 0 <= x < b.ir_of@.len() ==> ((#[trigger] b.ir_of@[x]) matches Some(i) ==> i.spec_index() < b.nodes@.len()),
    ensures
        avail(w.ast, b.nodes@, b.ir_of@, id),
{
    reveal(tinv);
    reveal(avail);
    let st = w.stack@;
    let tg = w.tags@;
    let a = w.ast;
    let l = skip_resets(st);
    let q = id.spec_index() as int;
    let ks = akids(a, id);
    lemma_skip_resets(st);
    assert(st[l - 1] is Exit);
    // Every slot was entered from `id`: nothing above it enters a node.
    assert forall|s: int| 0 <= s < ks.len() implies ent.contains_key(#[trigger] ks[s].spec_index() as int) && ent[ks[s].spec_index() as int] == (q, s) by {
        assert(slot_ok(st, tg, ent, l - 1, q, akids_at(a, q)[s], s));
        if !(ent.contains_key(ks[s].spec_index() as int) && ent[ks[s].spec_index() as int] == (q, s)) {
            let i2 = choose|i2: int| l - 1 < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (q, s);
            assert(st[i2] is ResetBranch || st[i2] is ResetEnd);
        }
    }
    assert forall|s: int| 0 <= s < ks.len() && hl(b.ir_of@, ks[s]) implies super::free(b.nodes@, #[trigger] irx(b.ir_of@, ks[s])) && irx(b.ir_of@, ks[s]) < b.nodes@.len() by {
        let x = ks[s].spec_index() as int;
        assert(ent.contains_key(x));
        assert(!taken(ent, ex, x));
        assert(b.ir_of@[x] is Some);
    }
    assert forall|s1: int, s2: int|
        0 <= s1 < ks.len() && 0 <= s2 < ks.len() && s1 != s2 && hl(b.ir_of@, ks[s1]) && hl(b.ir_of@, ks[s2]) implies #[trigger] irx(
            b.ir_of@,
            ks[s1],
        ) != #[trigger] irx(b.ir_of@, ks[s2]) by {
        let x1 = ks[s1].spec_index() as int;
        let x2 = ks[s2].spec_index() as int;
        assert(ent.contains_key(x1) && ent.contains_key(x2));
        assert(x1 != x2);
        assert(!taken(ent, ex, x1) && !taken(ent, ex, x2));
        assert(b.ir_of@[x1] is Some && b.ir_of@[x2] is Some);
    }
}

/// [`tinv`] after leaving node `id` ([`linked`]).
#[verifier::spinoff_prover]
proof fn lemma_tinv_exit(
    w0: Walker,
    w1: Walker,
    b0: Builder,
    b1: Builder,
    ent: Map<int, (int, int)>,
    ex: Set<int>,
    id: ast::NodeId,
)
    requires
        tinv(w0, b0, ent, ex),
        skip_resets(w0.stack@) > 0,
        w0.stack@[skip_resets(w0.stack@) - 1] == Work::Exit(id),
        w1.stack@ == w0.stack@.subrange(0, skip_resets(w0.stack@) - 1),
        w1.tags@ == w0.tags@.subrange(0, skip_resets(w0.stack@) - 1),
        w1.visited@ == w0.visited@,
        w1.ast == w0.ast,
        b1.ast == b0.ast,
        forall|x: int| 0 <= x < b0.ir_of@.len() ==> ((#[trigger] b0.ir_of@[x]) matches Some(i) ==> i.spec_index() < b0.nodes@.len()),
        avail(w0.ast, b0.nodes@, b0.ir_of@, id),
        linked(w0.ast, b0.nodes@, b0.ir_of@, b1.nodes@, b1.ir_of@, id),
    ensures
        tinv(w1, b1, ent, ex.insert(id.spec_index() as int)),
{
    reveal(tinv);
    reveal(linked);
    reveal(frame);
    let st = w0.stack@;
    let tg = w0.tags@;
    let s1 = w1.stack@;
    let t1 = w1.tags@;
    let a = w0.ast;
    let n = a.nodes@.len() as int;
    let l = skip_resets(st);
    let p = id.spec_index() as int;
    let ks = akids(a, id);
    let ex2 = ex.insert(p);
    lemma_skip_resets(st);
    assert(st[l - 1] is Exit);
    // `id`'s slots were all entered from it.
    assert forall|s: int| 0 <= s < ks.len() implies ent.contains_key(#[trigger] ks[s].spec_index() as int) && ent[ks[s].spec_index() as int] == (p, s) by {
        assert(slot_ok(st, tg, ent, l - 1, p, akids_at(a, p)[s], s));
        if !(ent.contains_key(ks[s].spec_index() as int) && ent[ks[s].spec_index() as int] == (p, s)) {
            let i2 = choose|i2: int| l - 1 < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (p, s);
            assert(st[i2] is ResetBranch || st[i2] is ResetEnd);
        }
    }
    // The works left.
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Enter implies wtag(a, s1[i]->Enter_id, t1[i]) by {
        assert(s1[i] == st[i] && t1[i] == tg[i]);
    }
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Exit implies {
        let q = s1[i]->Exit_0.spec_index() as int;
        &&& q < n && w1.visited@[q] && !ex2.contains(q)
        &&& forall|s: int| 0 <= s < akids_at(a, q).len() ==> #[trigger] slot_ok(s1, t1, ent, i, q, akids_at(a, q)[s], s)
    } by {
        assert(s1[i] == st[i]);
        let q = s1[i]->Exit_0.spec_index() as int;
        assert(st[i] is Exit && st[l - 1] is Exit && i < l - 1);
        assert(q != p);
        assert forall|s: int| 0 <= s < akids_at(a, q).len() implies #[trigger] slot_ok(s1, t1, ent, i, q, akids_at(a, q)[s], s) by {
            assert(slot_ok(st, tg, ent, i, q, akids_at(a, q)[s], s));
            if !(ent.contains_key(akids_at(a, q)[s].spec_index() as int) && ent[akids_at(a, q)[s].spec_index() as int] == (q, s)) {
                let i2 = choose|i2: int| i < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (q, s);
                if i2 >= l - 1 {
                    if i2 >= l {
                        assert(st[i2] is ResetBranch || st[i2] is ResetEnd);
                    }
                }
                assert(i2 < l - 1);
                assert(s1[i2] == st[i2] && t1[i2] == tg[i2]);
            }
        }
    }
    assert forall|i1: int, i2: int|
        0 <= i1 < i2 < s1.len() && (#[trigger] s1[i1]) is Exit && (#[trigger] s1[i2]) is Exit implies s1[i1]->Exit_0.spec_index()
            != s1[i2]->Exit_0.spec_index() by {
        assert(s1[i1] == st[i1] && s1[i2] == st[i2]);
    }
    assert forall|q: int| #[trigger] ex2.contains(q) implies 0 <= q < n && w1.visited@[q] && forall|s: int|
        0 <= s < akids_at(a, q).len() ==> ent.contains_key(#[trigger] akids_at(a, q)[s].spec_index() as int) && ent[akids_at(
            a,
            q,
        )[s].spec_index() as int] == (q, s) by {
        if q == p {
            assert forall|s: int| 0 <= s < akids_at(a, q).len() implies ent.contains_key(#[trigger] akids_at(a, q)[s].spec_index() as int)
                && ent[akids_at(a, q)[s].spec_index() as int] == (q, s) by {
                assert(ks[s] == akids_at(a, q)[s]);
            }
        }
    }
    // The builder: a node not taken now was not taken before.
    let ir0 = b0.ir_of@;
    let ir1 = b1.ir_of@;
    assert forall|x: int| 0 <= x < n && (#[trigger] ir1[x]) is Some && !taken(ent, ex2, x) implies {
        &&& super::free(b1.nodes@, irxi(ir1, x))
        &&& forall|y: int| 0 <= y < n && y != x && (#[trigger] ir1[y]) is Some && irxi(ir1, y) == irxi(ir1, x) ==> taken(ent, ex2, y)
    } by {
        assert(!taken(ent, ex, x));
        if x == p && !(ir1[x] == ir0[x]) {
            let v = irxi(ir1, x);
            assert(hl(ir1, id) && v == irx(ir1, id));
            assert forall|y: int| 0 <= y < n && y != x && (#[trigger] ir1[y]) is Some && irxi(ir1, y) == irxi(ir1, x) implies taken(ent, ex2, y) by {
                assert(ir1[y] == ir0[y]);
                assert(irxi(ir0, y) < b0.nodes@.len());
                if !taken(ent, ex, y) {
                    let s = choose|s: int| 0 <= s < akids(a, id).len() && hl(ir0, akids(a, id)[s]) && #[trigger] irx(ir0, akids(a, id)[s]) == v;
                    let z = ks[s].spec_index() as int;
                    assert(ent.contains_key(z) && ent[z] == (p, s));
                    assert(!taken(ent, ex, z));
                    assert(ir0[z] is Some);
                    assert(irxi(ir0, z) == v);
                    if y != z {
                        assert(taken(ent, ex, z));
                    } else {
                        assert(taken(ent, ex2, y));
                    }
                }
            }
        } else {
            assert(ir1[x] == ir0[x]);
            let c = irxi(ir0, x);
            assert(c < b0.nodes@.len());
            assert(super::free(b0.nodes@, c));
            // `c` is no child slot's node: those are taken now.
            if kid_ir(a, ir0, id, c) {
                let s = choose|s: int| 0 <= s < akids(a, id).len() && hl(ir0, akids(a, id)[s]) && #[trigger] irx(ir0, akids(a, id)[s]) == c;
                let z = ks[s].spec_index() as int;
                assert(ent.contains_key(z) && ent[z] == (p, s));
                assert(ir0[z] is Some);
                if z == x {
                    assert(taken(ent, ex2, x));
                } else {
                    assert(!taken(ent, ex, z));
                    assert(irxi(ir0, z) == c);
                }
            }
            assert(super::free(b1.nodes@, c));
            assert forall|y: int| 0 <= y < n && y != x && (#[trigger] ir1[y]) is Some && irxi(ir1, y) == irxi(ir1, x) implies taken(ent, ex2, y) by {
                if y == p && !(ir1[y] == ir0[y]) {
                    let v = irxi(ir1, y);
                    if v >= b0.nodes@.len() {
                    } else {
                        assert(kid_ir(a, ir0, id, v));
                        let s = choose|s: int| 0 <= s < akids(a, id).len() && hl(ir0, akids(a, id)[s]) && #[trigger] irx(ir0, akids(a, id)[s]) == v;
                        let z = ks[s].spec_index() as int;
                        assert(ent.contains_key(z) && ent[z] == (p, s));
                        assert(ir0[z] is Some);
                        if z == x {
                            assert(taken(ent, ex2, x));
                        } else {
                            assert(!taken(ent, ex, z));
                            assert(irxi(ir0, z) == c);
                        }
                    }
                } else {
                    assert(ir1[y] == ir0[y]);
                }
            }
        }
    }
}

/// [`tinv`] after a work that leaves nothing and enters nothing (a
/// branch's start), the builder's arena and map unchanged.
#[verifier::spinoff_prover]
proof fn lemma_tinv_pop(w0: Walker, w1: Walker, b0: Builder, b1: Builder, ent: Map<int, (int, int)>, ex: Set<int>)
    requires
        tinv(w0, b0, ent, ex),
        skip_resets(w0.stack@) > 0,
        w0.stack@[skip_resets(w0.stack@) - 1] is Branch,
        w1.stack@ == w0.stack@.subrange(0, skip_resets(w0.stack@) - 1),
        w1.tags@ == w0.tags@.subrange(0, skip_resets(w0.stack@) - 1),
        w1.visited@ == w0.visited@,
        w1.ast == w0.ast,
        b1.ast == b0.ast,
        b1.nodes@ == b0.nodes@,
        b1.ir_of@ == b0.ir_of@,
    ensures
        tinv(w1, b1, ent, ex),
{
    reveal(tinv);
    let st = w0.stack@;
    let tg = w0.tags@;
    let s1 = w1.stack@;
    let t1 = w1.tags@;
    let a = w0.ast;
    let l = skip_resets(st);
    lemma_skip_resets(st);
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Enter implies wtag(a, s1[i]->Enter_id, t1[i]) by {
        assert(s1[i] == st[i] && t1[i] == tg[i]);
    }
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Exit implies {
        let q = s1[i]->Exit_0.spec_index() as int;
        &&& q < a.nodes@.len() && w1.visited@[q] && !ex.contains(q)
        &&& forall|s: int| 0 <= s < akids_at(a, q).len() ==> #[trigger] slot_ok(s1, t1, ent, i, q, akids_at(a, q)[s], s)
    } by {
        assert(s1[i] == st[i]);
        let q = s1[i]->Exit_0.spec_index() as int;
        assert forall|s: int| 0 <= s < akids_at(a, q).len() implies #[trigger] slot_ok(s1, t1, ent, i, q, akids_at(a, q)[s], s) by {
            assert(slot_ok(st, tg, ent, i, q, akids_at(a, q)[s], s));
            if !(ent.contains_key(akids_at(a, q)[s].spec_index() as int) && ent[akids_at(a, q)[s].spec_index() as int] == (q, s)) {
                let i2 = choose|i2: int| i < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (q, s);
                if i2 >= l {
                    assert(st[i2] is ResetBranch || st[i2] is ResetEnd);
                }
                assert(i2 < l - 1);
                assert(s1[i2] == st[i2] && t1[i2] == tg[i2]);
            }
        }
    }
    assert forall|i1: int, i2: int|
        0 <= i1 < i2 < s1.len() && (#[trigger] s1[i1]) is Exit && (#[trigger] s1[i2]) is Exit implies s1[i1]->Exit_0.spec_index()
            != s1[i2]->Exit_0.spec_index() by {
        assert(s1[i1] == st[i1] && s1[i2] == st[i2]);
    }
}

/// [`tinv`] after entering node `id` ([`entered_tags`]), the builder's
/// arena and map unchanged; `id` is recorded as entered from its work's
/// slot.
#[verifier::spinoff_prover]
proof fn lemma_tinv_enter(
    w0: Walker,
    w1: Walker,
    b0: Builder,
    b1: Builder,
    ent: Map<int, (int, int)>,
    ex: Set<int>,
    id: ast::NodeId,
) -> (ent2: Map<int, (int, int)>)
    requires
        tinv(w0, b0, ent, ex),
        skip_resets(w0.stack@) > 0,
        w0.stack@[skip_resets(w0.stack@) - 1] matches Work::Enter { id: x, .. } && x == id,
        entered_tags(
            w0.stack@.subrange(0, skip_resets(w0.stack@) - 1),
            w0.tags@.subrange(0, skip_resets(w0.stack@) - 1),
            w1,
            id,
            w0.visited@,
        ),
        w1.ast == w0.ast,
        b1.ast == b0.ast,
        b1.nodes@ == b0.nodes@,
        b1.ir_of@ == b0.ir_of@,
    ensures
        tinv(w1, b1, ent2, ex),
        ent2 == (if w0.tags@[skip_resets(w0.stack@) - 1].0 >= 0 {
            ent.insert(id.spec_index() as int, w0.tags@[skip_resets(w0.stack@) - 1])
        } else {
            ent
        }),
{
    reveal(tinv);
    reveal(entered_tags);
    reveal(works_tagged);
    reveal(slots_from);
    let st = w0.stack@;
    let tg = w0.tags@;
    let s1 = w1.stack@;
    let t1 = w1.tags@;
    let v0 = w0.visited@;
    let v1 = w1.visited@;
    let a = w0.ast;
    let n = a.nodes@.len() as int;
    let l = skip_resets(st);
    let b = l - 1;
    let p = id.spec_index() as int;
    let t = tg[b];
    let ent2 = if t.0 >= 0 { ent.insert(p, t) } else { ent };
    lemma_skip_resets(st);
    assert(st[b] is Enter);
    assert(wtag(a, id, t));
    assert(s1.subrange(0, b) == st.subrange(0, b));
    assert(t1.subrange(0, b) == tg.subrange(0, b));
    assert forall|i: int| 0 <= i < b implies #[trigger] s1[i] == st[i] && t1[i] == tg[i] by {
        assert(s1.subrange(0, b)[i] == s1[i]);
        assert(st.subrange(0, b)[i] == st[i]);
        assert(t1.subrange(0, b)[i] == t1[i]);
        assert(tg.subrange(0, b)[i] == tg[i]);
    }
    // `id` was not entered before, so no node left names it.
    assert(!ent.contains_key(p));
    if t.0 >= 0 {
        assert(!ex.contains(t.0)) by {
            if ex.contains(t.0) {
                assert(ent.contains_key(akids_at(a, t.0)[t.1].spec_index() as int));
            }
        };
    }
    // The works.
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Enter implies wtag(a, s1[i]->Enter_id, t1[i]) by {
        if i < b {
            assert(st[i] is Enter);
        } else {
            assert(i > b);
        }
    }
    assert forall|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]) is Exit implies {
        let q = s1[i]->Exit_0.spec_index() as int;
        &&& q < n && v1[q] && !ex.contains(q)
        &&& forall|s: int| 0 <= s < akids_at(a, q).len() ==> #[trigger] slot_ok(s1, t1, ent2, i, q, akids_at(a, q)[s], s)
    } by {
        if i < b {
            let q = s1[i]->Exit_0.spec_index() as int;
            assert(st[i] is Exit);
            assert(v0[q]);
            assert forall|s: int| 0 <= s < akids_at(a, q).len() implies #[trigger] slot_ok(s1, t1, ent2, i, q, akids_at(a, q)[s], s) by {
                let x = akids_at(a, q)[s];
                assert(slot_ok(st, tg, ent, i, q, x, s));
                if ent.contains_key(x.spec_index() as int) && ent[x.spec_index() as int] == (q, s) {
                    assert(x.spec_index() != p) by {
                        if x.spec_index() == p {
                            assert(ent.contains_key(p));
                        }
                    };
                    assert(ent2.contains_key(x.spec_index() as int) && ent2[x.spec_index() as int] == (q, s));
                } else {
                    let i2 = choose|i2: int| i < i2 < st.len() && st[i2] is Enter && #[trigger] tg[i2] == (q, s);
                    if i2 >= l {
                        assert(st[i2] is ResetBranch || st[i2] is ResetEnd);
                    }
                    if i2 == b {
                        // The work taken entered `id` from this slot.
                        assert(t == (q, s));
                        assert(akids_at(a, q)[s] == id);
                        assert(ent2.contains_key(p) && ent2[p] == (q, s));
                    } else {
                        assert(s1[i2] == st[i2] && t1[i2] == tg[i2]);
                    }
                }
            }
        } else if i == b {
            assert(s1[b] == Work::Exit(id));
            assert forall|s: int| 0 <= s < akids_at(a, p).len() implies #[trigger] slot_ok(s1, t1, ent2, i, p, akids_at(a, p)[s], s) by {
                assert(slot_at(s1, t1, b + 1, p, s));
            }
        } else {
            assert(!(s1[i] is Exit));
        }
    }
    assert forall|i1: int, i2: int|
        0 <= i1 < i2 < s1.len() && (#[trigger] s1[i1]) is Exit && (#[trigger] s1[i2]) is Exit implies s1[i1]->Exit_0.spec_index()
            != s1[i2]->Exit_0.spec_index() by {
        if i2 > b {
            assert(!(s1[i2] is Exit));
        }
        if i2 == b {
            assert(st[i1] is Exit);
            assert(v0[st[i1]->Exit_0.spec_index() as int]);
        }
        if i2 < b {
            assert(st[i1] is Exit && st[i2] is Exit);
        }
    }
    assert forall|x: int| #[trigger] ent2.contains_key(x) implies {
        let tt = ent2[x];
        &&& 0 <= x < n && v1[x]
        &&& 0 <= tt.0 < n && 0 <= tt.1 < akids_at(a, tt.0).len() && akids_at(a, tt.0)[tt.1].spec_index() == x && x < tt.0
    } by {
        if x != p {
            assert(ent.contains_key(x));
            assert(v0[x]);
        }
    }
    assert forall|q: int| #[trigger] ex.contains(q) implies 0 <= q < n && v1[q] && forall|s: int|
        0 <= s < akids_at(a, q).len() ==> ent2.contains_key(#[trigger] akids_at(a, q)[s].spec_index() as int) && ent2[akids_at(
            a,
            q,
        )[s].spec_index() as int] == (q, s) by {
        assert(v0[q]);
        assert forall|s: int| 0 <= s < akids_at(a, q).len() implies ent2.contains_key(#[trigger] akids_at(a, q)[s].spec_index() as int)
            && ent2[akids_at(a, q)[s].spec_index() as int] == (q, s) by {
            assert(ent.contains_key(akids_at(a, q)[s].spec_index() as int));
        }
    }
    assert forall|x: int| 0 <= x < n && (#[trigger] b1.ir_of@[x]) is Some && !taken(ent2, ex, x) implies {
        &&& super::free(b1.nodes@, irxi(b1.ir_of@, x))
        &&& forall|y: int|
            0 <= y < n && y != x && (#[trigger] b1.ir_of@[y]) is Some && irxi(b1.ir_of@, y) == irxi(b1.ir_of@, x) ==> taken(ent2, ex, y)
    } by {
        assert(!taken(ent, ex, x));
        assert forall|y: int|
            0 <= y < n && y != x && (#[trigger] b1.ir_of@[y]) is Some && irxi(b1.ir_of@, y) == irxi(b1.ir_of@, x) implies taken(ent2, ex, y) by {
            assert(taken(ent, ex, y));
        }
    }
    ent2
}

/// What [`Walker::enter`] pushes for node `id` of a [`gkind`]: its `Exit`
/// and, for a `Concat`, its items' `Enter`s, for an `Alternation`, its
/// branches' `Enter`s and `Branch`es, or for a `Repeat` or a group, its
/// child's `Enter`.
spec fn entered_works(a: &Ast, id: ast::NodeId) -> Seq<Work> {
    match &a.nodes@[id.spec_index() as int].kind {
        ast::NodeKind::Concat(items) => seq![Work::Exit(id)] + rev_enters(items@),
        ast::NodeKind::Alternation(items) => seq![Work::Exit(id)] + alt_enters(items@),
        ast::NodeKind::Repeat(r) => seq![Work::Exit(id), Work::Enter { id: r.child, reset: false }],
        ast::NodeKind::Group(g) => seq![Work::Exit(id), Work::Enter { id: g.child, reset: false }],
        _ => seq![Work::Exit(id)],
    }
}

/// A work of a sequence's walk as [`run_walk`] has it: entering a node that
/// exists and is not walked yet, or leaving one that exists.
spec fn run_work(x: Work, v: Seq<bool>) -> bool {
    match x {
        Work::Enter { id, reset } => !reset && id.spec_index() < v.len() && !v[id.spec_index() as int],
        Work::Exit(id) => id.spec_index() < v.len(),
        _ => false,
    }
}

/// Two works do not enter the same node.
spec fn enters_differ(x: Work, y: Work) -> bool {
    match (x, y) {
        (Work::Enter { id: a, .. }, Work::Enter { id: b, .. }) => a.spec_index() != b.spec_index(),
        _ => true,
    }
}

/// A walk of a sequence's AST that meets no AST error as it goes on: each
/// node it will enter is unwalked and queued once, each it will leave
/// exists, and until it enters the root it has queued and walked nothing
/// else. A repeat's child, the node before it, is queued only once the
/// repeat is walked ([`queued_ok`]), and walked only after it. Both
/// passes of lowering keep it ([`lemma_run_walk_step`]).
spec fn run_walk(w: Walker) -> bool {
    let n = w.ast.nodes@.len();
    let r = w.ast.root.spec_index() as int;
    let s = w.stack@;
    let v = w.visited@;
    &&& v.len() == n
    &&& 0 <= r < n
    &&& forall|i: int| 0 <= i < s.len() ==> run_work(#[trigger] s[i], v)
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> enters_differ(#[trigger] s[i], #[trigger] s[j])
    &&& forall|i: int| 0 <= i < s.len() ==> queued_ok(w.ast, #[trigger] s[i], v)
    &&& forall|y: int| 0 < y < n && (#[trigger] w.ast.nodes@[y]).kind is Repeat ==> (v[y - 1] ==> v[y])
    &&& !v[r] ==> s == seq![Work::Enter { id: w.ast.root, reset: false }] && forall|k: int| 0 <= k < n ==> !(#[trigger] v[k])
}

/// A work that enters the node just before a repeat, the repeat's child
/// in a sequence, comes once the repeat is walked.
spec fn queued_ok(a: &Ast, x: Work, v: Seq<bool>) -> bool {
    match x {
        Work::Enter { id, .. } => {
            let k = id.spec_index() as int;
            k + 1 < a.nodes@.len() && a.nodes@[k + 1].kind is Repeat ==> v[k + 1]
        },
        _ => true,
    }
}

/// A walk not started yet, of an AST with a root, is a [`run_walk`].
proof fn lemma_run_walk_fresh(w: Walker)
    requires
        crate::subset::ast_is_rseq(w.ast),
        w.stack@ == seq![Work::Enter { id: w.ast.root, reset: false }],
        w.visited@.len() == w.ast.nodes@.len(),
        forall|k: int| 0 <= k < w.visited@.len() ==> !(#[trigger] w.visited@[k]),
    ensures
        run_walk(w),
{
    let r = w.ast.root.spec_index() as int;
    assert(queued_ok(w.ast, w.stack@[0], w.visited@)) by {
        if r + 1 < w.ast.nodes@.len() {
            assert(false);
        }
    }
}

/// A [`run_walk`] has only plain works ([`plain_works`]).
proof fn lemma_run_walk_plain(w: Walker)
    requires
        run_walk(w),
    ensures
        plain_works(w.stack@),
{
    assert forall|i: int| 0 <= i < w.stack@.len() implies (#[trigger] w.stack@[i] is Exit || w.stack@[i] is Branch
        || w.stack@[i] matches Work::Enter { reset: false, .. }) by {
        assert(run_work(w.stack@[i], w.visited@));
    }
}

/// A [`run_walk`] with work left can take its next step
/// ([`Walker::next_ok`]).
proof fn lemma_run_next_ok(w: Walker)
    requires
        crate::subset::ast_is_rseq(w.ast),
        run_walk(w),
        w.stack@.len() > 0,
    ensures
        w.next_ok(),
{
    let s = w.stack@;
    let a = w.ast;
    let r = a.root.spec_index() as int;
    assert(run_work(s[s.len() - 1], w.visited@));
    if let Work::Enter { id, reset } = s.last() {
        let k = id.spec_index() as int;
        if crate::subset::ast_pre(a) <= k < r {
            assert(crate::subset::ast_sitem(&a.nodes@[k]) || crate::subset::ast_rep_at(a, k));
        } else if k < r {
            assert(a.nodes@[0].kind is SetOptions);
        } else if a.nodes@[r].kind is Concat {
            crate::subset::lemma_rseq_items(a);
        }
    }
}

/// One step of a [`run_walk`] keeps it: `w0` before it, `w1` after, as
/// [`Walker::next`] says for a node of no group kind.
#[verifier::spinoff_prover]
proof fn lemma_run_walk_step(w0: Walker, w1: Walker)
    requires
        crate::subset::ast_is_rseq(w0.ast),
        run_walk(w0),
        w0.stack@.len() > 0,
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Exit(id) ==> w1.stack@ == w0.stack@.drop_last() && w1.visited@ == w0.visited@,
        w0.stack@.last() matches Work::Enter { id, reset } ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id)
            && w1.visited@ == w0.visited@.update(id.spec_index() as int, true),
    ensures
        run_walk(w1),
{
    let a = w0.ast;
    let n = a.nodes@.len() as int;
    let r = a.root.spec_index() as int;
    let s0 = w0.stack@;
    let v0 = w0.visited@;
    let s1 = w1.stack@;
    let v1 = w1.visited@;
    let top = s0.last();
    assert(run_work(s0[s0.len() - 1], v0));
    assert(queued_ok(a, s0[s0.len() - 1], v0));
    match top {
        Work::Exit(id) => {
            assert(v0[r]);
            assert forall|i: int| 0 <= i < s1.len() implies run_work(#[trigger] s1[i], v1) && queued_ok(a, s1[i], v1) by {
                assert(s1[i] == s0[i]);
            }
            assert forall|i: int, j: int| 0 <= i < j < s1.len() implies enters_differ(#[trigger] s1[i], #[trigger] s1[j]) by {
                assert(s1[i] == s0[i] && s1[j] == s0[j]);
            }
        },
        Work::Enter { id, reset } => {
            let k = id.spec_index() as int;
            if k == r {
                assert(s0 == seq![Work::Enter { id: a.root, reset: false }]);
                assert(s0.drop_last() =~= Seq::<Work>::empty());
                assert forall|x: int| 0 <= x < n && x != r implies !(#[trigger] v1[x]) by {
                    assert(!v0[x]);
                }
                match &a.nodes@[r].kind {
                    ast::NodeKind::Concat(citems) => {
                        let items = citems@;
                        crate::subset::lemma_rseq_items(a);
                        assert(s1 =~= seq![Work::Exit(id)] + rev_enters(items));
                        assert forall|i: int| 0 <= i < s1.len() implies run_work(#[trigger] s1[i], v1) && queued_ok(a, s1[i], v1) by {
                            if i > 0 {
                                let q = items.len() - 1 - (i - 1);
                                assert(s1[i] == rev_enters(items)[i - 1]);
                                assert(rev_enters(items)[i - 1] == Work::Enter { id: items[q], reset: false });
                                assert(items[q].spec_index() < r);
                            }
                        }
                        assert forall|i: int, j: int| 0 <= i < j < s1.len() implies enters_differ(#[trigger] s1[i], #[trigger] s1[j]) by {
                            if i > 0 {
                                let qi = items.len() - 1 - (i - 1);
                                let qj = items.len() - 1 - (j - 1);
                                assert(s1[i] == rev_enters(items)[i - 1]);
                                assert(s1[j] == rev_enters(items)[j - 1]);
                                assert(rev_enters(items)[i - 1] == Work::Enter { id: items[qi], reset: false });
                                assert(rev_enters(items)[j - 1] == Work::Enter { id: items[qj], reset: false });
                                assert(items[qj].spec_index() < items[qi].spec_index());
                            }
                        }
                    },
                    ast::NodeKind::Repeat(rr) => {
                        assert(crate::subset::ast_rep_at(a, 1));
                        assert(s1 =~= seq![Work::Exit(id), Work::Enter { id: rr.child, reset: false }]);
                        assert(run_work(s1[1], v1));
                        assert(queued_ok(a, s1[1], v1));
                    },
                    _ => {
                        assert(s1 =~= seq![Work::Exit(id)]);
                    },
                }
                assert(v1[r]);
            } else {
                assert(v0[r]);
                assert(k < r);
                if k >= crate::subset::ast_pre(a) {
                    assert(crate::subset::ast_sitem(&a.nodes@[k]) || crate::subset::ast_rep_at(a, k));
                } else {
                    assert(a.nodes@[0].kind is SetOptions);
                }
                let d = s0.drop_last();
                assert forall|i: int| 0 <= i < d.len() implies run_work(#[trigger] d[i], v1) && queued_ok(a, d[i], v1) by {
                    assert(d[i] == s0[i]);
                    assert(enters_differ(s0[i], s0[s0.len() - 1]));
                    assert(run_work(s0[i], v0));
                    assert(queued_ok(a, s0[i], v0));
                }
                if let ast::NodeKind::Repeat(rr) = a.nodes@[k].kind {
                    assert(crate::subset::ast_rep_at(a, k));
                    let c = Work::Enter { id: rr.child, reset: false };
                    assert(s1 =~= d.push(Work::Exit(id)).push(c));
                    assert(v0[k - 1] ==> v0[k]);
                    assert(run_work(c, v1));
                    assert(queued_ok(a, c, v1));
                    assert forall|i: int| 0 <= i < s1.len() implies run_work(#[trigger] s1[i], v1) && queued_ok(a, s1[i], v1) by {
                        if i < d.len() {
                            assert(s1[i] == d[i]);
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < j < s1.len() implies enters_differ(#[trigger] s1[i], #[trigger] s1[j]) by {
                        if j < d.len() {
                            assert(s1[i] == s0[i] && s1[j] == s0[j]);
                        } else if j == d.len() + 1 && i < d.len() {
                            assert(s1[i] == s0[i]);
                            assert(queued_ok(a, s0[i], v0));
                        }
                    }
                } else {
                    assert(entered_works(a, id) == seq![Work::Exit(id)]);
                    assert(s1 =~= d.push(Work::Exit(id)));
                    assert forall|i: int| 0 <= i < s1.len() implies run_work(#[trigger] s1[i], v1) && queued_ok(a, s1[i], v1) by {
                        if i < d.len() {
                            assert(s1[i] == d[i]);
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < j < s1.len() implies enters_differ(#[trigger] s1[i], #[trigger] s1[j]) by {
                        if j < d.len() {
                            assert(s1[i] == s0[i] && s1[j] == s0[j]);
                        }
                    }
                }
                assert(v1[r]);
            }
            assert forall|y: int| 0 < y < n && (#[trigger] a.nodes@[y]).kind is Repeat implies (v1[y - 1] ==> v1[y]) by {
                if y != k && y - 1 == k {
                    assert(v0[k + 1]);
                } else if y != k {
                    assert(v1[y - 1] == v0[y - 1] && v1[y] == v0[y]);
                }
            }
        },
        _ => {},
    }
}

/// The works `s` of a walk of a pattern of alternatives and groups,
/// read from the top, leave the nodes from `c` on, one at a time in index
/// order: an `Exit` leaves node `c`; an `Enter` walks the subtree of the
/// nodes from `c` up to its node, read as a body
/// ([`crate::subset::gw`]), none of them walked yet (`v`); a `Branch`
/// leaves none.
spec fn wex(nodes: Seq<ast::Node>, v: Seq<bool>, s: Seq<Work>, c: int) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        c == nodes.len()
    } else {
        match s.last() {
            Work::Exit(id) => id.spec_index() == c && c < nodes.len() && wex(nodes, v, s.drop_last(), c + 1),
            Work::Branch => wex(nodes, v, s.drop_last(), c),
            Work::Enter { id, reset } => {
                &&& !reset
                &&& crate::subset::gw(nodes, id.spec_index() as int, c, 2)
                &&& forall|e: int| c <= e <= id.spec_index() ==> !(#[trigger] v[e])
                &&& wex(nodes, v, s.drop_last(), id.spec_index() as int + 1)
            },
            _ => false,
        }
    }
}

/// The walk of a pattern of alternatives and groups not started yet.
spec fn gfresh(w: Walker) -> bool {
    &&& w.stack@ == seq![Work::Enter { id: w.ast.root, reset: false }]
    &&& w.visited@.len() == w.ast.nodes@.len()
    &&& forall|k: int| 0 <= k < w.visited@.len() ==> !(#[trigger] w.visited@[k])
}

/// A walk's next node to leave is a node, or the end.
proof fn lemma_wex_bounds(nodes: Seq<ast::Node>, v: Seq<bool>, s: Seq<Work>, c: int)
    requires
        wex(nodes, v, s, c),
    ensures
        0 <= c <= nodes.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        match s.last() {
            Work::Branch => lemma_wex_bounds(nodes, v, s.drop_last(), c),
            Work::Enter { id, .. } => crate::subset::lemma_gw_class(nodes, id.spec_index() as int, c, 2),
            _ => {},
        }
    }
}

/// [`wex`] reads only the nodes it has yet to leave.
proof fn lemma_wex_frame(nodes: Seq<ast::Node>, v1: Seq<bool>, v2: Seq<bool>, s: Seq<Work>, c: int)
    requires
        wex(nodes, v1, s, c),
        v1.len() == nodes.len(),
        v2.len() == nodes.len(),
        forall|e: int| c <= e < nodes.len() ==> v1[e] == v2[e],
    ensures
        wex(nodes, v2, s, c),
    decreases s.len(),
{
    if s.len() > 0 {
        match s.last() {
            Work::Exit(id) => lemma_wex_frame(nodes, v1, v2, s.drop_last(), c + 1),
            Work::Branch => lemma_wex_frame(nodes, v1, v2, s.drop_last(), c),
            Work::Enter { id, .. } => {
                let k = id.spec_index() as int;
                crate::subset::lemma_gw_class(nodes, k, c, 2);
                assert forall|e: int| c <= e <= k implies !(#[trigger] v2[e]) by {
                    assert(!v1[e]);
                }
                lemma_wex_frame(nodes, v1, v2, s.drop_last(), k + 1);
            },
            _ => {},
        }
    }
}

/// The walk of a pattern of alternatives and groups not started yet is a
/// [`wex`] from node 0.
proof fn lemma_wex_fresh(w: Walker)
    requires
        crate::subset::ast_is_gseq(w.ast),
        gfresh(w),
    ensures
        wex(w.ast.nodes@, w.visited@, w.stack@, 0),
{
    let s = w.stack@;
    let r = w.ast.root.spec_index() as int;
    assert(s.drop_last() =~= Seq::<Work>::empty());
    assert(s.last() == Work::Enter { id: w.ast.root, reset: false });
    assert(wex(w.ast.nodes@, w.visited@, s.drop_last(), r + 1));
    assert forall|e: int| 0 <= e <= r implies !(#[trigger] w.visited@[e]) by {}
}

/// A `Concat`'s items, entered first to last, walk the nodes of their
/// chain ([`crate::subset::gws`]) and then go on as `base` does.
proof fn lemma_wex_concat(nodes: Seq<ast::Node>, v: Seq<bool>, base: Seq<Work>, ids: Seq<ast::NodeId>, lo: int, hi: int)
    requires
        crate::subset::gws(nodes, ids, lo, hi, 0),
        wex(nodes, v, base, hi),
        forall|e: int| lo <= e < hi ==> !(#[trigger] v[e]),
    ensures
        wex(nodes, v, base + rev_enters(ids), lo),
    decreases ids.len(),
{
    if ids.len() == 0 {
        assert(base + rev_enters(ids) =~= base);
    } else {
        let x = ids.last();
        let s = crate::subset::gmid(ids.drop_last(), lo);
        let b1 = base.push(Work::Enter { id: x, reset: false });
        crate::subset::lemma_piece_up(nodes, x.spec_index() as int, s);
        assert(b1.drop_last() =~= base);
        assert(wex(nodes, v, b1, s));
        lemma_wex_concat(nodes, v, b1, ids.drop_last(), lo, s);
        assert(base + rev_enters(ids) =~= b1 + rev_enters(ids.drop_last()));
    }
}

/// An `Alternation`'s branches, each after its `Branch`, first to last,
/// walk the nodes of their chain ([`crate::subset::gws`]) and then go on
/// as `base` does.
proof fn lemma_wex_alt(nodes: Seq<ast::Node>, v: Seq<bool>, base: Seq<Work>, ids: Seq<ast::NodeId>, lo: int, hi: int)
    requires
        crate::subset::gws(nodes, ids, lo, hi, 1),
        wex(nodes, v, base, hi),
        forall|e: int| lo <= e < hi ==> !(#[trigger] v[e]),
    ensures
        wex(nodes, v, base + alt_enters(ids), lo),
    decreases ids.len(),
{
    if ids.len() == 0 {
        assert(base + alt_enters(ids) =~= base);
    } else {
        let x = ids.last();
        let s = crate::subset::gmid(ids.drop_last(), lo);
        let b1 = base.push(Work::Enter { id: x, reset: false });
        let b2 = b1.push(Work::Branch);
        crate::subset::lemma_alt_up(nodes, x.spec_index() as int, s);
        assert(b1.drop_last() =~= base);
        assert(b2.drop_last() =~= b1);
        assert(wex(nodes, v, b1, s));
        assert(wex(nodes, v, b2, s));
        lemma_wex_alt(nodes, v, b2, ids.drop_last(), lo, s);
        assert(base + alt_enters(ids) =~= b2 + alt_enters(ids.drop_last()));
    }
}

/// Entering the node on top of a [`wex`] walk keeps it: the node's
/// children walk its subtree's other nodes, and then its `Exit` leaves
/// it.
#[verifier::spinoff_prover]
proof fn lemma_wex_enter(a: &Ast, v: Seq<bool>, s: Seq<Work>, c: int)
    requires
        wex(a.nodes@, v, s, c),
        v.len() == a.nodes@.len(),
        s.len() > 0,
        s.last() is Enter,
    ensures
        wex(a.nodes@, v.update(s.last()->Enter_id.spec_index() as int, true), s.drop_last() + entered_works(a, s.last()->Enter_id), c),
{
    let nodes = a.nodes@;
    let id = s.last()->Enter_id;
    let k = id.spec_index() as int;
    let v1 = v.update(k, true);
    let rest = s.drop_last();
    crate::subset::lemma_gw_class(nodes, k, c, 2);
    lemma_wex_frame(nodes, v, v1, rest, k + 1);
    let base = rest.push(Work::Exit(id));
    assert(base.drop_last() =~= rest);
    assert(wex(nodes, v1, base, k));
    assert forall|e: int| c <= e < k implies !(#[trigger] v1[e]) by {
        assert(!v[e]);
    }
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            lemma_wex_alt(nodes, v1, base, bs@, c, k);
            assert(rest + entered_works(a, id) =~= base + alt_enters(bs@));
        },
        ast::NodeKind::Concat(items) => {
            lemma_wex_concat(nodes, v1, base, items@, c, k);
            assert(rest + entered_works(a, id) =~= base + rev_enters(items@));
        },
        ast::NodeKind::Group(g) => {
            let b1 = base.push(Work::Enter { id: g.child, reset: false });
            assert(b1.drop_last() =~= base);
            assert(rest + entered_works(a, id) =~= b1);
            assert(wex(nodes, v1, b1, c));
        },
        ast::NodeKind::Repeat(r) => {
            if crate::subset::gopt_at(nodes, k) {
                // An optional group: the group, a piece of the same nodes.
                assert(crate::subset::gw(nodes, k - 1, c, 0));
                crate::subset::lemma_piece_up(nodes, k - 1, c);
            } else {
                assert(crate::subset::gw(nodes, k - 1, k - 1, 0));
                crate::subset::lemma_piece_up(nodes, k - 1, k - 1);
            }
            let b1 = base.push(Work::Enter { id: r.child, reset: false });
            assert(b1.drop_last() =~= base);
            assert(rest + entered_works(a, id) =~= b1);
            assert(wex(nodes, v1, b1, c));
        },
        _ => {
            assert(rest + entered_works(a, id) =~= base);
        },
    }
}

/// A [`wex`] walk with work left can take its next step
/// ([`Walker::next_ok`]).
proof fn lemma_wex_next_ok(w: Walker, c: int)
    requires
        wex(w.ast.nodes@, w.visited@, w.stack@, c),
        w.visited@.len() == w.ast.nodes@.len(),
        w.stack@.len() > 0,
        w.stack@.last() matches Work::Enter { id, .. } && id.spec_index() < w.ast.nodes@.len()
            && crate::subset::acap(w.ast.nodes@[id.spec_index() as int]) ==> w.bracount < MAX_GROUP_NUMBER,
    ensures
        w.next_ok(),
{
    if let Work::Enter { id, .. } = w.stack@.last() {
        let k = id.spec_index() as int;
        let nodes = w.ast.nodes@;
        crate::subset::lemma_gw_class(nodes, k, c, 2);
        match nodes[k].kind {
            ast::NodeKind::Alternation(bs) => crate::subset::lemma_gws_lt(nodes, bs@, c, k, 1),
            ast::NodeKind::Concat(items) => {
                assert(crate::subset::gw(nodes, k, c, 1));
                crate::subset::lemma_gws_lt(nodes, items@, c, k, 0);
            },
            _ => {},
        }
    }
}

/// One step of a [`wex`] walk keeps it, as [`Walker::next`] says: `w0`
/// before it, `w1` after; the next node to leave is the one after the
/// node it leaves, if it leaves one.
proof fn lemma_wex_step(w0: Walker, w1: Walker, c: int) -> (c1: int)
    requires
        wex(w0.ast.nodes@, w0.visited@, w0.stack@, c),
        w0.visited@.len() == w0.ast.nodes@.len(),
        w0.stack@.len() > 0,
        w1.ast == w0.ast,
        w0.stack@.last() is Exit || w0.stack@.last() is Branch ==> w1.stack@ == w0.stack@.drop_last() && w1.visited@ == w0.visited@,
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && gkind(&w0.ast.nodes@[id.spec_index() as int].kind)
            ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id) && w1.visited@ == w0.visited@.update(
            id.spec_index() as int,
            true,
        )),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && id.spec_index() < w0.ast.nodes@.len()
            && crate::subset::acap(w0.ast.nodes@[id.spec_index() as int]) ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id)
            && w1.visited@ == w0.visited@.update(id.spec_index() as int, true)),
        w0.stack@.last() matches Work::Enter { id, .. } && id.spec_index() < w0.ast.nodes@.len()
            && crate::subset::acap(w0.ast.nodes@[id.spec_index() as int]) ==> w0.bracount < MAX_GROUP_NUMBER,
    ensures
        wex(w1.ast.nodes@, w1.visited@, w1.stack@, c1),
        w1.visited@.len() == w1.ast.nodes@.len(),
        c1 == if w0.stack@.last() is Exit { c + 1 } else { c },
{
    lemma_wex_next_ok(w0, c);
    if w0.stack@.last() is Enter {
        lemma_wex_enter(w0.ast, w0.visited@, w0.stack@, c);
        c
    } else if w0.stack@.last() is Exit {
        c + 1
    } else {
        c
    }
}

/// The groups the works `s` will leave: their `Exit`s of a group node.
spec fn ngroups(nodes: Seq<ast::Node>, s: Seq<Work>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ngroups(nodes, s.drop_last()) + if s.last() matches Work::Exit(id) && id.spec_index() < nodes.len()
            && nodes[id.spec_index() as int].kind is Group {
            1nat
        } else {
            0nat
        }
    }
}

/// Works that leave no node leave no group.
proof fn lemma_ngroups_noexit(nodes: Seq<ast::Node>, s: Seq<Work>, t: Seq<Work>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Exit),
    ensures
        ngroups(nodes, s + t) == ngroups(nodes, s),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
    } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        assert((s + t).last() == t[t.len() - 1]);
        assert forall|i: int| 0 <= i < t.drop_last().len() implies !(#[trigger] t.drop_last()[i] is Exit) by {
            assert(t.drop_last()[i] == t[i]);
        }
        lemma_ngroups_noexit(nodes, s, t.drop_last());
    }
}

/// [`alt_enters`] leaves no node.
proof fn lemma_alt_enters_noexit(items: Seq<ast::NodeId>)
    ensures
        forall|i: int| 0 <= i < alt_enters(items).len() ==> !(#[trigger] alt_enters(items)[i] is Exit),
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_alt_enters_noexit(items.drop_last());
        let h = seq![Work::Enter { id: items.last(), reset: false }, Work::Branch];
        assert forall|i: int| 0 <= i < alt_enters(items).len() implies !(#[trigger] alt_enters(items)[i] is Exit) by {
            if i >= 2 {
                assert(alt_enters(items)[i] == alt_enters(items.drop_last())[i - 2]);
            }
        }
    }
}

/// Entering a node adds one group to leave, its own, if it is a group.
proof fn lemma_ngroups_enter(a: &Ast, s: Seq<Work>)
    requires
        s.len() > 0,
        s.last() is Enter,
        s.last()->Enter_id.spec_index() < a.nodes@.len(),
    ensures
        ngroups(a.nodes@, s.drop_last() + entered_works(a, s.last()->Enter_id)) == ngroups(a.nodes@, s) + if a.nodes@[s.last()->Enter_id.spec_index() as int].kind is Group {
            1nat
        } else {
            0nat
        },
{
    let nodes = a.nodes@;
    let id = s.last()->Enter_id;
    let rest = s.drop_last();
    let base = rest.push(Work::Exit(id));
    assert(base.drop_last() =~= rest);
    let t = entered_works(a, id).drop_first();
    assert(entered_works(a, id) =~= seq![Work::Exit(id)] + t);
    assert(rest + entered_works(a, id) =~= base + t);
    match nodes[id.spec_index() as int].kind {
        ast::NodeKind::Alternation(bs) => {
            lemma_alt_enters_noexit(bs@);
            assert(t =~= alt_enters(bs@));
        },
        ast::NodeKind::Concat(items) => {
            assert(t =~= rev_enters(items@));
        },
        _ => {},
    }
    lemma_ngroups_noexit(nodes, base, t);
}

/// The capturing groups the works `s` will enter, read from the top: the
/// groups ([`crate::subset::gcaps`]) of each `Enter`'s subtree, read as a
/// body.
spec fn wcaps(nodes: Seq<ast::Node>, s: Seq<Work>) -> Seq<int>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        (match s.last() {
            Work::Enter { id, .. } => crate::subset::gcaps(nodes, id.spec_index() as int, 2),
            _ => Seq::empty(),
        }) + wcaps(nodes, s.drop_last())
    }
}

/// [`wcaps`] of one work.
proof fn lemma_wcaps_one(nodes: Seq<ast::Node>, w: Work)
    ensures
        wcaps(nodes, seq![w]) == match w {
            Work::Enter { id, .. } => crate::subset::gcaps(nodes, id.spec_index() as int, 2),
            _ => Seq::empty(),
        },
{
    assert(seq![w].drop_last() =~= Seq::<Work>::empty());
    assert(seq![w].last() == w);
    reveal_with_fuel(wcaps, 2);
    let own = match w {
        Work::Enter { id, .. } => crate::subset::gcaps(nodes, id.spec_index() as int, 2),
        _ => Seq::<int>::empty(),
    };
    assert(own + Seq::<int>::empty() =~= own);
}

/// [`wcaps`] of works `y` pushed over works `x`: `y`'s first.
proof fn lemma_wcaps_cat(nodes: Seq<ast::Node>, x: Seq<Work>, y: Seq<Work>)
    ensures
        wcaps(nodes, x + y) == wcaps(nodes, y) + wcaps(nodes, x),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
        assert(wcaps(nodes, y) + wcaps(nodes, x) =~= wcaps(nodes, x));
    } else {
        lemma_wcaps_cat(nodes, x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
        let own = match y.last() {
            Work::Enter { id, .. } => crate::subset::gcaps(nodes, id.spec_index() as int, 2),
            _ => Seq::empty(),
        };
        assert(own + (wcaps(nodes, y.drop_last()) + wcaps(nodes, x)) =~= (own + wcaps(nodes, y.drop_last())) + wcaps(nodes, x));
    }
}

/// The `Enter`s of a `Concat`'s items, first on top, will enter the
/// items' capturing groups in order.
proof fn lemma_wcaps_rev(nodes: Seq<ast::Node>, items: Seq<ast::NodeId>, lo: int, hi: int)
    requires
        crate::subset::gws(nodes, items, lo, hi, 0),
    ensures
        wcaps(nodes, rev_enters(items)) == crate::subset::gcapss(nodes, items, hi, 0),
    decreases items.len(),
{
    if items.len() == 0 {
        assert(rev_enters(items) =~= Seq::<Work>::empty());
    } else {
        let x = items.last();
        let s = crate::subset::gmid(items.drop_last(), lo);
        lemma_wcaps_rev(nodes, items.drop_last(), lo, s);
        crate::subset::lemma_gws_lt(nodes, items.drop_last(), lo, s, 0);
        crate::subset::lemma_gcapss_hi(nodes, items.drop_last(), s, hi, 0);
        crate::subset::lemma_gcaps_class(nodes, x.spec_index() as int, s, 0);
        crate::subset::lemma_gw_class(nodes, x.spec_index() as int, s, 0);
        crate::subset::lemma_piece_up(nodes, x.spec_index() as int, s);
        crate::subset::lemma_gcaps_class(nodes, x.spec_index() as int, s, 2);
        assert(rev_enters(items) =~= seq![Work::Enter { id: x, reset: false }] + rev_enters(items.drop_last()));
        lemma_wcaps_cat(nodes, seq![Work::Enter { id: x, reset: false }], rev_enters(items.drop_last()));
        lemma_wcaps_one(nodes, Work::Enter { id: x, reset: false });
    }
}

/// An `Alternation`'s branches, each after its `Branch`, first on top,
/// will enter the branches' capturing groups in order.
proof fn lemma_wcaps_alt(nodes: Seq<ast::Node>, items: Seq<ast::NodeId>, lo: int, hi: int)
    requires
        crate::subset::gws(nodes, items, lo, hi, 1),
    ensures
        wcaps(nodes, alt_enters(items)) == crate::subset::gcapss(nodes, items, hi, 1),
    decreases items.len(),
{
    if items.len() > 0 {
        let x = items.last();
        let s = crate::subset::gmid(items.drop_last(), lo);
        lemma_wcaps_alt(nodes, items.drop_last(), lo, s);
        crate::subset::lemma_gws_lt(nodes, items.drop_last(), lo, s, 1);
        crate::subset::lemma_gcapss_hi(nodes, items.drop_last(), s, hi, 1);
        crate::subset::lemma_alt_up(nodes, x.spec_index() as int, s);
        crate::subset::lemma_gw_class(nodes, x.spec_index() as int, s, 1);
        crate::subset::lemma_gcaps_class(nodes, x.spec_index() as int, s, 2);
        let two = seq![Work::Enter { id: x, reset: false }, Work::Branch];
        lemma_wcaps_cat(nodes, two, alt_enters(items.drop_last()));
        assert(two =~= seq![Work::Enter { id: x, reset: false }] + seq![Work::Branch]);
        lemma_wcaps_cat(nodes, seq![Work::Enter { id: x, reset: false }], seq![Work::Branch]);
        lemma_wcaps_one(nodes, Work::Enter { id: x, reset: false });
        lemma_wcaps_one(nodes, Work::Branch);
        assert(wcaps(nodes, two) =~= crate::subset::gcaps(nodes, x.spec_index() as int, 2));
    }
}

/// Entering the node on top of a [`wex`] walk leaves the capturing groups
/// its works will enter as they were but for the node's own, if it is
/// one ([`crate::subset::acap`]).
proof fn lemma_wcaps_enter(a: &Ast, v: Seq<bool>, s: Seq<Work>, c: int)
    requires
        wex(a.nodes@, v, s, c),
        s.len() > 0,
        s.last() is Enter,
    ensures
        ({
            let k = s.last()->Enter_id.spec_index() as int;
            wcaps(a.nodes@, s) == (if crate::subset::acap(a.nodes@[k]) {
                seq![k]
            } else {
                Seq::empty()
            }) + wcaps(a.nodes@, s.drop_last() + entered_works(a, s.last()->Enter_id))
        }),
{
    let nodes = a.nodes@;
    let id = s.last()->Enter_id;
    let k = id.spec_index() as int;
    let rest = s.drop_last();
    let ew = entered_works(a, id);
    lemma_wcaps_cat(nodes, rest, ew);
    crate::subset::lemma_gw_class(nodes, k, c, 2);
    crate::subset::lemma_gcaps_class(nodes, k, c, 2);
    let own: Seq<int> = if crate::subset::acap(nodes[k]) {
        seq![k]
    } else {
        Seq::empty()
    };
    let ex = seq![Work::Exit(id)];
    lemma_wcaps_one(nodes, Work::Exit(id));
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            lemma_wcaps_alt(nodes, bs@, c, k);
            lemma_wcaps_cat(nodes, ex, alt_enters(bs@));
            assert(wcaps(nodes, ew) =~= crate::subset::gcapss(nodes, bs@, k, 1));
            assert(!crate::subset::acap(nodes[k]));
        },
        ast::NodeKind::Concat(items) => {
            lemma_wcaps_rev(nodes, items@, c, k);
            lemma_wcaps_cat(nodes, ex, rev_enters(items@));
            assert(wcaps(nodes, ew) =~= crate::subset::gcapss(nodes, items@, k, 0));
            assert(!crate::subset::acap(nodes[k]));
        },
        ast::NodeKind::Group(g) => {
            let en = seq![Work::Enter { id: g.child, reset: false }];
            assert(ew =~= ex + en);
            lemma_wcaps_cat(nodes, ex, en);
            lemma_wcaps_one(nodes, Work::Enter { id: g.child, reset: false });
        },
        ast::NodeKind::Repeat(r) => {
            let en = seq![Work::Enter { id: r.child, reset: false }];
            assert(ew =~= ex + en);
            lemma_wcaps_cat(nodes, ex, en);
            lemma_wcaps_one(nodes, Work::Enter { id: r.child, reset: false });
            if crate::subset::gopt_at(nodes, k) {
                // An optional group: its capturing groups are the group's.
                assert(crate::subset::gw(nodes, k - 1, c, 0));
                crate::subset::lemma_piece_up(nodes, k - 1, c);
                crate::subset::lemma_gcaps_class(nodes, k - 1, c, 2);
                assert(crate::subset::gcaps(nodes, k, 0) == crate::subset::gcaps(nodes, k - 1, 0));
            } else {
                assert(crate::subset::gw(nodes, k - 1, k - 1, 0));
                crate::subset::lemma_piece_up(nodes, k - 1, k - 1);
                crate::subset::lemma_gcaps_class(nodes, k - 1, k - 1, 2);
                assert(crate::subset::ast_gitem(&nodes[k - 1]));
            }
            assert(!crate::subset::acap(nodes[k]));
        },
        _ => {
            assert(!crate::subset::acap(nodes[k]));
        },
    }
}

impl<'a> Walker<'a> {
    /// Entering node `id` meets no AST error: it exists and is not walked
    /// yet, it is of no capturing or special group kind ([`gkind`]), and
    /// its children come before it.
    spec fn enter_ok(self, id: ast::NodeId) -> bool {
        let n = self.ast.nodes@.len();
        &&& self.visited@.len() == n
        &&& id.spec_index() < n
        &&& !self.visited@[id.spec_index() as int]
        &&& (gkind(&self.ast.nodes@[id.spec_index() as int].kind) || (crate::subset::acap(self.ast.nodes@[id.spec_index() as int])
            && self.bracount < MAX_GROUP_NUMBER))
        &&& (self.ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Concat(items) ==> forall|k: int|
            0 <= k < items@.len() ==> (#[trigger] items@[k]).spec_index() < id.spec_index())
        &&& (self.ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Alternation(items) ==> forall|k: int|
            0 <= k < items@.len() ==> (#[trigger] items@[k]).spec_index() < id.spec_index())
        &&& (self.ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Repeat(r) ==> r.child.spec_index()
            < id.spec_index())
        &&& (self.ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(g) ==> g.child.spec_index()
            < id.spec_index())
    }

    /// The next work meets no AST error: it leaves a node that exists,
    /// starts a branch, or enters a node as [`enter_ok`](Self::enter_ok)
    /// says.
    spec fn next_ok(self) -> bool {
        &&& self.stack@.len() > 0
        &&& match self.stack@.last() {
            Work::Exit(id) => id.spec_index() < self.ast.nodes@.len(),
            Work::Enter { id, reset } => self.enter_ok(id),
            Work::Branch => true,
            _ => false,
        }
    }

    /// The walk is further on: fewer nodes left, or as many and less work.
    spec fn further(self, old: Self) -> bool {
        ||| unvisited(self.visited@) < unvisited(old.visited@)
        ||| (unvisited(self.visited@) == unvisited(old.visited@) && self.stack@.len() < old.stack@.len())
    }

    fn new(ast: &'a Ast, opts: &LowerOptions<'_>) -> (r: Result<Walker<'a>, ParseError>)
        ensures
            r matches Ok(w) ==> w.ast == ast && w.bracount == 0
                && w.stack@ == seq![Work::Enter { id: ast.root, reset: false }],
            r matches Ok(w) ==> w.visited@.len() == ast.nodes@.len() && forall|k: int| 0 <= k < w.visited@.len() ==> !(#[trigger] w.visited@[k]),
            r matches Ok(w) ==> wfresh(w),
            crate::subset::heap_only(r),
    {
        // Room for a typical pattern's walk; a deeper one grows the stack.
        let mut stack = try_with_capacity(ast.nodes.len().min(256), 0)?;
        try_push(
            &mut stack,
            Work::Enter {
                id: ast.root,
                reset: false,
            },
            0,
        )?;
        let visited = try_filled(ast.nodes.len(), false)?;
        proof {
            assert forall|k: int| 0 <= k < visited@.len() implies !(#[trigger] visited@[k]) by {
                assert(cloned(false, visited@[k]));
            }
        }
        let w = Walker {
            ast,
            stack,
            visited,
            bracount: 0,
            resets: Vec::new(),
            pattern_len: opts.pattern.len(),
            tags: Ghost(Seq::<(int, int)>::empty().push((-1int, 0int))),
        };
        proof {
            reveal(wfresh);
            assert(w.stack@ =~= seq![Work::Enter { id: ast.root, reset: false }]);
            assert(wfresh(w));
        }
        Ok(w)
    }

    /// Rewinds to the start of the pattern for another walk, keeping the
    /// buffers.
    fn restart(&mut self, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), ParseError>)
        ensures
            final(self).ast == old(self).ast,
            r is Ok ==> final(self).bracount == 0
                && final(self).stack@ == seq![Work::Enter { id: old(self).ast.root, reset: false }],
            final(self).visited@.len() == old(self).visited@.len(),
            forall|k: int| 0 <= k < final(self).visited@.len() ==> !(#[trigger] final(self).visited@[k]),
            crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n == old(m).n + old(self).visited@.len(),
            r is Ok && old(self).visited@.len() == old(self).ast.nodes@.len() ==> wfresh(*final(self)),
    {
        self.stack.clear();
        self.tags = Ghost(Seq::empty());
        // A loop, not `fill`, whose contract gives the values only for
        // the types it names.
        let mut k: usize = 0;
        while k < self.visited.len()
            invariant
                self.ast == old(self).ast,
                self.visited@.len() == old(self).visited@.len(),
                self.tags@ == Seq::<(int, int)>::empty(),
                k <= self.visited@.len(),
                forall|j: int| 0 <= j < k ==> !(#[trigger] self.visited@[j]),
                m.p == old(m).p && m.e == old(m).e,
                m.n == old(m).n + k,
            decreases self.visited@.len() - k,
        {
            self.visited[k] = false;
            k += 1;
            proof {
                m.n = m.n + 1;
            }
        }
        self.bracount = 0;
        self.resets.clear();
        let r = self.push(Work::Enter {
            id: self.ast.root,
            reset: false,
        }, Ghost((-1int, 0int)));
        proof {
            reveal(wfresh);
            assert(r is Ok ==> self.tags@ =~= seq![(-1int, 0int)]);
            assert(r is Ok && old(self).visited@.len() == old(self).ast.nodes@.len() ==> wfresh(*self));
        }
        r
    }

    fn node(&self, id: ast::NodeId) -> (r: Result<&'a ast::Node, ParseError>)
        ensures
            id.spec_index() < self.ast.nodes@.len() ==> r is Ok,
            r matches Ok(n) ==> id.spec_index() < self.ast.nodes@.len() && *n == self.ast.nodes@[id.spec_index() as int],
    {
        self.ast.get(id).ok_or_else(internal)
    }

    fn push(&mut self, work: Work, Ghost(tag): Ghost<(int, int)>) -> (r: Result<(), ParseError>)
        ensures
            final(self).visited@ == old(self).visited@,
            final(self).ast == old(self).ast,
            r is Ok ==> final(self).stack@.len() == old(self).stack@.len() + 1,
            r is Ok ==> final(self).stack@ == old(self).stack@.push(work),
            r is Ok ==> final(self).tags@ == old(self).tags@.push(tag),
            r is Err ==> final(self).stack@ == old(self).stack@,
            final(self).bracount == old(self).bracount,
            crate::subset::heap_only(r),
    {
        let r = try_push(&mut self.stack, work, 0);
        self.tags = Ghost(if r is Ok { self.tags@.push(tag) } else { self.tags@ });
        r
    }

    /// Marks a node as walked; walking one twice is an AST error.
    fn mark(&mut self, id: ast::NodeId) -> (r: Result<(), ParseError>)
        ensures
            final(self).ast == old(self).ast,
            final(self).stack@ == old(self).stack@,
            final(self).tags@ == old(self).tags@,
            final(self).visited@.len() == old(self).visited@.len(),
            r is Ok ==> unvisited(final(self).visited@) + 1 == unvisited(old(self).visited@),
            r is Err ==> final(self).visited@ == old(self).visited@,
            r is Ok ==> final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true),
            r is Ok ==> id.spec_index() < old(self).visited@.len() && !old(self).visited@[id.spec_index() as int],
            id.spec_index() < old(self).visited@.len() && !old(self).visited@[id.spec_index() as int] ==> r is Ok,
            final(self).bracount == old(self).bracount,
    {
        let ghost v0 = self.visited@;
        let i = id.index();
        let seen = self.visited.get_mut(i).ok_or_else(internal)?;
        if *seen {
            return Err(internal());
        }
        *seen = true;
        proof {
            lemma_unvisited_mark(v0, i as int);
            assert(self.visited@ =~= v0.update(i as int, true));
        }
        Ok(())
    }

    /// Queues `child` of `parent`, which must come before it in the arena.
    fn push_child(&mut self, parent: ast::NodeId, child: ast::NodeId, Ghost(tag): Ghost<(int, int)>) -> (r: Result<(), ParseError>)
        ensures
            final(self).visited@ == old(self).visited@,
            final(self).ast == old(self).ast,
            r is Ok ==> final(self).stack@ == old(self).stack@.push(Work::Enter { id: child, reset: false }),
            r is Ok ==> final(self).tags@ == old(self).tags@.push(tag) && child.spec_index() < parent.spec_index(),
            r is Err ==> final(self).stack@ == old(self).stack@,
            final(self).bracount == old(self).bracount,
            child.spec_index() < parent.spec_index() ==> crate::subset::heap_only(r),
    {
        if child.index() >= parent.index() {
            return Err(internal());
        }
        self.push(Work::Enter {
            id: child,
            reset: false,
        }, Ghost(tag))
    }

    /// Queues `items` of `parent`, each preceded by a branch reset if
    /// `reset` and by a [`Event::Branch`] if `branches`.
    fn push_children(
        &mut self,
        parent: ast::NodeId,
        items: &[ast::NodeId],
        reset: bool,
        branches: bool,
        Ghost(owner): Ghost<int>,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<(), ParseError>)
        ensures
            final(self).visited@ == old(self).visited@,
            final(self).ast == old(self).ast,
            final(self).bracount == old(self).bracount,
            // The forest shape: each item entered from its slot of `owner`.
            r is Ok && old(self).tags@.len() == old(self).stack@.len() ==> tagged(
                final(self).stack@,
                final(self).tags@,
                old(self).stack@,
                old(self).tags@,
                owner,
                items@,
                parent.spec_index() as int,
                0,
                items@.len() as int,
            ),
            r is Ok && !reset && !branches ==> final(self).stack@ == old(self).stack@ + rev_enters(items@),
            r is Ok && !reset && branches ==> final(self).stack@ == old(self).stack@ + alt_enters(items@),
            r is Ok && !reset && plain_works(old(self).stack@) ==> plain_works(final(self).stack@),
            (forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < parent.spec_index())
                ==> crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n + ssum(old(self).ast.nodes@, final(self).stack@, old(m).p, old(m).e)
                <= old(m).n + ssum(old(self).ast.nodes@, old(self).stack@, old(m).p, old(m).e) + 7 * items@.len() + 2 * csum(
                    old(self).ast.nodes@,
                    items@,
                ),
            final(m).n >= old(m).n,
    {
        let ghost below = forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < parent.spec_index();
        let ghost nodes = self.ast.nodes@;
        let ghost p = m.p;
        let ghost e = m.e;
        let ghost cs = csum(nodes, items@);
        let ghost eq = old(self).tags@.len() == old(self).stack@.len();
        let ghost b0 = old(self).stack@.len() as int;
        let ghost pi = parent.spec_index() as int;
        proof {
            assert(items@.take(items@.len() as int) =~= items@);
            if eq {
                lemma_tagged_start(old(self).stack@, old(self).tags@, owner, items@, pi, items@.len() as int);
            }
        }
        let mut k = items.len();
        while k > 0
            invariant
                eq == (old(self).tags@.len() == old(self).stack@.len()),
                b0 == old(self).stack@.len(),
                pi == parent.spec_index(),
                eq ==> tagged(self.stack@, self.tags@, old(self).stack@, old(self).tags@, owner, items@, pi, k as int, items@.len() as int),
                cs == csum(nodes, items@),
                below == (forall|j: int| 0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < parent.spec_index()),
                k <= items@.len(),
                self.visited@ == old(self).visited@,
                self.ast == old(self).ast,
                self.bracount == old(self).bracount,
                !reset && !branches ==> self.stack@ == old(self).stack@ + rev_enters(items@).subrange(0, items@.len() - k),
                !reset && branches ==> self.stack@ == old(self).stack@ + alt_enters(items@.subrange(k as int, items@.len() as int)),
                !reset && plain_works(old(self).stack@) ==> plain_works(self.stack@),
                nodes == old(self).ast.nodes@,
                m.p == p && m.e == e && p == old(m).p && e == old(m).e,
                m.n + ssum(nodes, self.stack@, p, e) + 7 * k + 2 * csum(nodes, items@.take(k as int)) <= old(m).n + ssum(
                    nodes,
                    old(self).stack@,
                    p,
                    e,
                ) + 7 * items@.len() + 2 * cs,
                m.n >= old(m).n,
            decreases k,
        {
            k -= 1;
            let item = items[k];
            let ghost s0 = self.stack@;
            proof {
                m.n = m.n + 1;
                lemma_csum_take(nodes, items@, k as int);
            }
            let ghost t0 = self.tags@;
            self.push_child(parent, item, Ghost((owner, k as int)))?;
            proof {
                if eq {
                    lemma_tagged_push(s0, t0, old(self).stack@, old(self).tags@, owner, items@, pi, k + 1, items@.len() as int, k as int, false);
                }
                lemma_ssum_push(nodes, s0, Work::Enter { id: item, reset: false }, p, e);
                if !reset && !branches {
                    assert(rev_enters(items@).subrange(0, items@.len() - k) =~= rev_enters(items@).subrange(0, items@.len() - k - 1).push(Work::Enter { id: item, reset: false }));
                    assert(self.stack@ =~= old(self).stack@ + rev_enters(items@).subrange(0, items@.len() - k));
                }
            }
            if reset {
                let ghost s1 = self.stack@;
                let ghost t1 = self.tags@;
                self.push(Work::ResetBranch, Ghost((-1int, -1int)))?;
                proof {
                    if eq {
                        lemma_tagged_mark(s1, t1, old(self).stack@, old(self).tags@, owner, items@, pi, k as int, items@.len() as int, Work::ResetBranch);
                    }
                    lemma_ssum_push(nodes, s1, Work::ResetBranch, p, e);
                }
            }
            if branches {
                let ghost s2 = self.stack@;
                let ghost t2 = self.tags@;
                self.push(Work::Branch, Ghost((-1int, -1int)))?;
                proof {
                    if eq {
                        lemma_tagged_mark(s2, t2, old(self).stack@, old(self).tags@, owner, items@, pi, k as int, items@.len() as int, Work::Branch);
                    }
                    lemma_ssum_push(nodes, s2, Work::Branch, p, e);
                }
            }
            proof {
                if !reset && branches {
                    let sub = items@.subrange(k as int, items@.len() as int);
                    lemma_alt_enters_first(sub);
                    assert(sub.drop_first() =~= items@.subrange(k + 1, items@.len() as int));
                    assert(self.stack@ =~= old(self).stack@ + alt_enters(sub));
                }
            }
        }
        proof {
            reveal(csum);
            assert(items@.take(0) =~= Seq::<ast::NodeId>::empty());
            if !reset && !branches {
                assert(rev_enters(items@).subrange(0, items@.len() as int) =~= rev_enters(items@));
            }
            if !reset && branches {
                assert(items@.subrange(0, items@.len() as int) =~= items@);
            }
        }
        Ok(())
    }

    fn next(&mut self, Tracked(m): Tracked<&mut Meter>) -> (r: Result<Option<Event<'a>>, ParseError>)
        ensures
            final(self).ast == old(self).ast,
            r matches Ok(Some(_)) ==> final(self).further(*old(self)),
            old(self).stack@.len() == 0 ==> ((r matches Ok(None)) && final(self).stack@.len() == 0
                && final(self).bracount == old(self).bracount && final(self).visited@ == old(self).visited@),
            old(self).stack@.len() > 0 ==> (old(self).stack@.last() matches Work::Exit(id) ==> (r is Ok ==> {
                &&& r matches Ok(Some(Event::Exit(i2, nd)))
                &&& i2 == id && id.spec_index() < old(self).ast.nodes@.len()
                &&& *nd == old(self).ast.nodes@[id.spec_index() as int]
                &&& final(self).stack@ == old(self).stack@.drop_last()
                &&& final(self).bracount == old(self).bracount
                &&& final(self).visited@ == old(self).visited@
            })),
            old(self).stack@.len() > 0 ==> (old(self).stack@.last() matches Work::Enter { id, reset } ==> (r is Ok ==> {
                &&& r matches Ok(Some(Event::Enter(i2, nd)))
                &&& i2 == id && id.spec_index() < old(self).ast.nodes@.len()
                &&& *nd == old(self).ast.nodes@[id.spec_index() as int]
                &&& (simple_kind(&nd.kind) ==> final(self).stack@ == old(self).stack@.drop_last() + entered_works(old(self).ast, id)
                    && final(self).bracount == old(self).bracount
                    && final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true))
                &&& (!reset && gkind(&nd.kind) ==> final(self).stack@ == old(self).stack@.drop_last() + entered_works(old(self).ast, id)
                    && final(self).bracount == old(self).bracount
                    && final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true))
                &&& (!reset && crate::subset::acap(*nd) ==> final(self).stack@ == old(self).stack@.drop_last() + entered_works(old(self).ast, id)
                    && final(self).bracount == old(self).bracount + 1
                    && final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true))
            })),
            old(self).stack@.len() > 0 ==> (old(self).stack@.last() is Branch ==> {
                &&& r matches Ok(Some(Event::Branch))
                &&& final(self).stack@ == old(self).stack@.drop_last()
                &&& final(self).bracount == old(self).bracount
                &&& final(self).visited@ == old(self).visited@
            }),
            r matches Ok(Some(Event::Enter(i, nd))) ==> i.spec_index() < old(self).ast.nodes@.len() && *nd == old(self).ast.nodes@[i.spec_index() as int],
            r matches Ok(Some(Event::Exit(i, nd))) ==> i.spec_index() < old(self).ast.nodes@.len() && *nd == old(self).ast.nodes@[i.spec_index() as int],
            r is Ok && nc_groups(old(self).ast) && plain_works(old(self).stack@) ==> plain_works(final(self).stack@)
                && final(self).bracount == old(self).bracount,
            final(self).visited@.len() == old(self).visited@.len(),
            old(self).next_ok() ==> crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n + wpot(*final(self), old(m).p, old(m).e) + echarge(old(self).ast.nodes@, r, old(m).p, old(m).e)
                <= old(m).n + wpot(*old(self), old(m).p, old(m).e),
            final(m).n >= old(m).n,
            // PW6: an `Enter` event walks a node not walked before, so a
            // walk's numbering names at most its nodes.
            r is Ok ==> unvisited(final(self).visited@) <= unvisited(old(self).visited@),
            r matches Ok(Some(Event::Enter(_, _))) ==> unvisited(final(self).visited@) < unvisited(old(self).visited@),
            // The forest shape: the work it took, and what an `Enter`
            // queued, tagged.
            old(self).tags@.len() == old(self).stack@.len() ==> next_tagged(*old(self), *final(self), r),
    {
        let ghost first = old(self).stack@.len() > 0 && !(old(self).stack@.last() is ResetBranch) && !(old(self).stack@.last() is ResetEnd);
        let ghost nodes = self.ast.nodes@;
        let ghost p = m.p;
        let ghost e = m.e;
        let ghost eq = old(self).tags@.len() == old(self).stack@.len();
        proof {
            assert(old(self).stack@.subrange(0, old(self).stack@.len() as int) =~= old(self).stack@);
            if eq {
                assert(old(self).tags@.subrange(0, old(self).stack@.len() as int) =~= old(self).tags@);
            }
        }
        loop
            invariant
                self.ast == old(self).ast,
                self.visited@ == old(self).visited@,
                self.stack@.len() <= old(self).stack@.len(),
                self.stack@ == old(self).stack@.subrange(0, self.stack@.len() as int),
                skip_resets(self.stack@) == skip_resets(old(self).stack@),
                eq == (old(self).tags@.len() == old(self).stack@.len()),
                eq ==> self.tags@ == old(self).tags@.subrange(0, self.stack@.len() as int),
                first == (old(self).stack@.len() > 0 && !(old(self).stack@.last() is ResetBranch) && !(old(self).stack@.last() is ResetEnd)),
                first ==> self.stack@ == old(self).stack@ && self.bracount == old(self).bracount,
                old(self).stack@.len() == 0 ==> self.stack@.len() == 0 && self.bracount == old(self).bracount,
                nc_groups(old(self).ast) && plain_works(old(self).stack@) ==> first || old(self).stack@.len() == 0,
                nodes == old(self).ast.nodes@,
                m.p == p && m.e == e && p == old(m).p && e == old(m).e,
                m.n + wpot(*self, p, e) <= old(m).n + wpot(*old(self), p, e),
                m.n >= old(m).n,
            ensures
                self.ast == old(self).ast,
                !first,
                skip_resets(old(self).stack@) == 0,
                old(self).stack@.len() == 0 ==> self.stack@.len() == 0 && self.bracount == old(self).bracount,
                self.visited@ == old(self).visited@,
                nc_groups(old(self).ast) && plain_works(old(self).stack@) ==> old(self).stack@.len() == 0,
                m.p == p && m.e == e,
                m.n + wpot(*self, p, e) <= old(m).n + wpot(*old(self), p, e),
                m.n >= old(m).n,
            decreases self.stack@.len(),
        {
            let ghost s0 = self.stack@;
            let ghost t0 = self.tags@;
            let Some(work) = self.stack.pop() else { break };
            self.tags = Ghost(t0.drop_last());
            proof {
                assert(s0.len() > 0);
                lemma_ssum_pop(nodes, s0, p, e);
                m.n = m.n + 1;
                assert(self.stack@ =~= old(self).stack@.subrange(0, self.stack@.len() as int));
                if eq {
                    assert(self.tags@ =~= old(self).tags@.subrange(0, self.stack@.len() as int));
                }
                if !(work is ResetBranch) && !(work is ResetEnd) {
                    assert(skip_resets(s0) == s0.len());
                }
            }
            match work {
                Work::ResetBranch => {
                    let (start, max) = self.resets.last_mut().ok_or_else(internal)?;
                    *max = (*max).max(self.bracount);
                    self.bracount = *start;
                }
                Work::ResetEnd => {
                    let (_, max) = self.resets.pop().ok_or_else(internal)?;
                    self.bracount = self.bracount.max(max);
                }
                Work::Exit(id) => {
                    proof {
                        assert(old(self).stack@[s0.len() - 1] == s0[s0.len() - 1]);
                        assert(self.stack@ =~= old(self).stack@.subrange(0, s0.len() - 1));
                        if eq {
                            assert(self.tags@ =~= old(self).tags@.subrange(0, s0.len() - 1));
                        }
                    }
                    return Ok(Some(Event::Exit(id, self.node(id)?)));
                },
                Work::Branch => {
                    proof {
                        assert(old(self).stack@[s0.len() - 1] == s0[s0.len() - 1]);
                        assert(self.stack@ =~= old(self).stack@.subrange(0, s0.len() - 1));
                        if eq {
                            assert(self.tags@ =~= old(self).tags@.subrange(0, s0.len() - 1));
                        }
                    }
                    return Ok(Some(Event::Branch));
                },
                Work::Enter { id, reset } => {
                    proof {
                        assert(old(self).stack@[s0.len() - 1] == s0[s0.len() - 1]);
                        assert(self.stack@ =~= old(self).stack@.subrange(0, s0.len() - 1));
                        if eq {
                            assert(self.tags@ =~= old(self).tags@.subrange(0, s0.len() - 1));
                        }
                    }
                    let node = self.enter(id, reset, Tracked(m))?;
                    return Ok(Some(Event::Enter(id, node)));
                }
            }
        }
        Ok(None)
    }

    #[verifier::spinoff_prover]
    fn enter(&mut self, id: ast::NodeId, reset: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Result<&'a ast::Node, ParseError>)
        ensures
            final(self).ast == old(self).ast,
            r is Ok ==> unvisited(final(self).visited@) < unvisited(old(self).visited@),
            r matches Ok(nd) ==> id.spec_index() < old(self).ast.nodes@.len() && *nd == old(self).ast.nodes@[id.spec_index() as int],
            r matches Ok(nd) ==> (simple_kind(&nd.kind) ==> final(self).stack@ == old(self).stack@ + entered_works(old(self).ast, id)
                && final(self).bracount == old(self).bracount),
            r is Ok && !reset && nc_groups(old(self).ast) && plain_works(old(self).stack@) ==> plain_works(final(self).stack@)
                && final(self).bracount == old(self).bracount,
            r matches Ok(nd) ==> (simple_kind(&nd.kind) ==> final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true)),
            r matches Ok(nd) ==> (!reset && gkind(&nd.kind) ==> final(self).stack@ == old(self).stack@ + entered_works(old(self).ast, id)
                && final(self).bracount == old(self).bracount
                && final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true)),
            r matches Ok(nd) ==> (!reset && crate::subset::acap(*nd) ==> final(self).stack@ == old(self).stack@ + entered_works(old(self).ast, id)
                && final(self).bracount == old(self).bracount + 1
                && final(self).visited@ == old(self).visited@.update(id.spec_index() as int, true)),
            final(self).visited@.len() == old(self).visited@.len(),
            old(self).enter_ok(id) ==> crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n + wpot(*final(self), old(m).p, old(m).e) + (if r is Ok {
                bnode(old(self).ast.nodes@, old(self).ast.nodes@[id.spec_index() as int], old(m).p, old(m).e)
            } else {
                0
            }) <= old(m).n + wpot(*old(self), old(m).p, old(m).e) + 2 * icc(old(self).ast.nodes@, id),
            final(m).n >= old(m).n,
            // The forest shape: `id`'s children queued, each from its slot.
            r is Ok && old(self).tags@.len() == old(self).stack@.len() ==> entered_tags(
                old(self).stack@,
                old(self).tags@,
                *final(self),
                id,
                old(self).visited@,
            ),
    {
        let ghost nodes = self.ast.nodes@;
        let ghost p = m.p;
        let ghost e = m.e;
        let ghost top = old(m).n + wpot(*old(self), p, e) + 2 * icc(nodes, id);
        let ghost eq = old(self).tags@.len() == old(self).stack@.len();
        let ghost ii = id.spec_index() as int;
        let node = self.node(id)?;
        let ghost v0 = self.visited@;
        let ghost s0 = self.stack@;
        self.mark(id)?;
        let ghost b = bnode(nodes, *node, p, e);
        proof {
            lemma_upot_mark(nodes, v0, id.spec_index() as int, p, e);
            assert(m.n + wpot(*self, p, e) + ncost(nodes, *node, p, e) == old(m).n + wpot(*old(self), p, e));
            lemma_bnode(nodes, *node, p, e);
            lemma_icc(nodes, id);
            assert(icc(nodes, id) == class::class_cost(nodes, *node));
        }
        self.push(Work::Exit(id), Ghost((-1int, -1int)))?;
        let ghost wx = *self;
        proof {
            lemma_ssum_push(nodes, s0, Work::Exit(id), p, e);
            // Left for the children: seven per item and branch, six, and
            // the classes they enter.
            assert(m.n + wpot(*self, p, e) + b + 7 * (nitems(*node) + citems(nodes, *node)) + 6 + 2 * kcc(nodes, *node)
                <= top);
        }
        match &node.kind {
            ast::NodeKind::Concat(items) => {
                proof {
                    reveal(kcc);
                }
                self.push_children(id, items, false, false, Ghost(ii), Tracked(m))?;
                proof {
                    if eq {
                        lemma_akids_list(self.ast, id, items@);
                        lemma_tagged_of(self.stack@, self.tags@, wx.stack@, wx.tags@, ii, items@, akids(self.ast, id), ii);
                    }
                }
            },
            ast::NodeKind::Alternation(items) => {
                proof {
                    reveal(kcc);
                }
                self.push_children(id, items, reset, true, Ghost(ii), Tracked(m))?;
                proof {
                    if eq {
                        lemma_akids_list(self.ast, id, items@);
                        lemma_tagged_of(self.stack@, self.tags@, wx.stack@, wx.tags@, ii, items@, akids(self.ast, id), ii);
                    }
                }
            },
            ast::NodeKind::Repeat(r) => {
                proof {
                    reveal(kcc);
                }
                let ghost s1 = self.stack@;
                self.push_child(id, r.child, Ghost((ii, 0int)))?;
                proof {
                    lemma_ssum_push(nodes, s1, Work::Enter { id: r.child, reset: false }, p, e);
                    if eq {
                        lemma_akids_one(self.ast, id);
                        lemma_tag_one(wx.stack@, wx.tags@, Work::Enter { id: r.child, reset: false }, ii, akids(self.ast, id), ii);
                    }
                }
            },
            ast::NodeKind::Group(g) => {
                proof {
                    reveal(kcc);
                    assert(kcc(nodes, *node) == icc(nodes, g.child) + cond_cc(nodes, g.kind));
                }
                if let Some(name) = capture_name(node) {
                    if self.bracount >= MAX_GROUP_NUMBER {
                        let offset = match name {
                            Some(name) => name_end(name),
                            None => node.span.start.saturating_add(1),
                        };
                        return Err(ParseError {
                            code: codes::ERROR_TOO_MANY_CAPTURES,
                            offset: offset.min(self.pattern_len),
                        });
                    }
                    self.bracount += 1;
                }
                match &g.kind {
                    GroupKind::BranchReset => {
                        try_push(&mut self.resets, (self.bracount, self.bracount), 0)?;
                        let ghost s1 = self.stack@;
                        self.push(Work::ResetEnd, Ghost((-1int, -1int)))?;
                        proof {
                            lemma_ssum_push(nodes, s1, Work::ResetEnd, p, e);
                        }
                        if g.child.index() >= id.index() {
                            return Err(internal());
                        }
                        let ghost s2 = self.stack@;
                        self.push(Work::Enter {
                            id: g.child,
                            reset: true,
                        }, Ghost((ii, 0int)))?;
                        proof {
                            lemma_ssum_push(nodes, s2, Work::Enter { id: g.child, reset: true }, p, e);
                            if eq {
                                lemma_akids_one(self.ast, id);
                                lemma_tag_reset(wx.stack@, wx.tags@, g.child, ii, akids(self.ast, id));
                            }
                        }
                    }
                    GroupKind::Conditional(cond) => self.enter_conditional(id, Ghost(node), g, cond, Tracked(m))?,
                    _ => {
                        let ghost s1 = self.stack@;
                        self.push_child(id, g.child, Ghost((ii, 0int)))?;
                        proof {
                            lemma_ssum_push(nodes, s1, Work::Enter { id: g.child, reset: false }, p, e);
                            if eq {
                                lemma_akids_one(self.ast, id);
                                lemma_tag_one(wx.stack@, wx.tags@, Work::Enter { id: g.child, reset: false }, ii, akids(self.ast, id), ii);
                            }
                        }
                    },
                }
            }
            _ => {
                proof {
                    if eq {
                        lemma_akids_none(self.ast, id);
                        lemma_tag_none(wx.stack@, wx.tags@, ii, akids(self.ast, id));
                    }
                }
            }
        }
        proof {
            if eq {
                lemma_entered_tags(s0, old(self).tags@, wx, *self, id, v0);
            }
        }
        Ok(node)
    }

    /// [`enter`](Self::enter)'s pushes for a conditional group `node`
    /// (node `id`, a ghost here): its body alternation's branches in its
    /// own stead (marking the body walked), or its body, and its
    /// assertion and callout. PW6 (#1168): within what its share leaves
    /// for its children, and the body's share. Inlined, as the code was
    /// in `enter` before the split (#1168).
    #[inline(always)]
    fn enter_conditional(
        &mut self,
        id: ast::NodeId,
        Ghost(node): Ghost<&ast::Node>,
        g: &ast::Group,
        cond: &ast::Condition,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<(), ParseError>)
        requires
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
            node.kind matches ast::NodeKind::Group(b) && *b == *g,
            g.kind == GroupKind::Conditional(*cond),
            old(self).stack@.len() > 0 && old(self).stack@.last() == Work::Exit(id),
        ensures
            final(self).ast == old(self).ast,
            final(self).visited@.len() == old(self).visited@.len(),
            final(self).bracount == old(self).bracount,
            r is Ok ==> unvisited(final(self).visited@) <= unvisited(old(self).visited@),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n >= old(m).n,
            final(m).n + wpot(*final(self), old(m).p, old(m).e) <= old(m).n + wpot(*old(self), old(m).p, old(m).e) + 7
                * citems(old(self).ast.nodes@, *node) + 6 + 2 * kcc(old(self).ast.nodes@, *node),
            // The forest shape: the branches, the assertion and the
            // callout queued, each from its slot.
            r is Ok ==> forall|k: int| 0 <= k < old(self).visited@.len() && #[trigger] old(self).visited@[k] ==> final(self).visited@[k],
            r is Ok && old(self).tags@.len() == old(self).stack@.len() ==> tagged_upto(
                final(self).stack@,
                final(self).tags@,
                old(self).stack@,
                old(self).tags@,
                id.spec_index() as int,
                akids(old(self).ast, id),
                akids(old(self).ast, id).len() as int,
            ),
    {
        let ghost nodes = self.ast.nodes@;
        let ghost p = m.p;
        let ghost e = m.e;
        let ghost eq = old(self).tags@.len() == old(self).stack@.len();
        let ghost ii = id.spec_index() as int;
        let ghost ak = akids(self.ast, id);
        let ghost st0 = old(self).stack@;
        let ghost tg0 = old(self).tags@;
        proof {
            reveal(kcc);
            assert(kcc(nodes, *node) == icc(nodes, g.child) + cond_cc(nodes, g.kind));
        }
        if g.child.index() >= id.index() {
            return Err(internal());
        }
        let body = self.node(g.child)?;
        let ghost nb = cbranches(self.ast, g.child).len() as int;
        proof {
            lemma_akids_cond(self.ast, id, *g, *cond);
        }
        if let ast::NodeKind::Alternation(items) = &body.kind {
            let ghost v1 = self.visited@;
            self.mark(g.child)?;
            proof {
                lemma_upot_mark(nodes, v1, g.child.spec_index() as int, p, e);
                assert(citems(nodes, *node) == items@.len());
                // The body's share holds its branches' classes.
                assert(kcc(nodes, *body) == csum(nodes, items@));
            }
            self.push_children(g.child, items, false, true, Ghost(ii), Tracked(m))?;
            proof {
                if eq {
                    assert(cbranches(self.ast, g.child) == items@);
                    lemma_tagged_of(self.stack@, self.tags@, st0, tg0, ii, items@, ak, g.child.spec_index() as int);
                }
            }
            // The first branch keeps the running offset an
            // assertion condition's string callout sets: in
            // upstream, the callout and the assertion are
            // that branch's first items.
            if matches!(self.stack.last(), Some(Work::Branch)) {
                let ghost s3 = self.stack@;
                let ghost t3 = self.tags@;
                self.stack.pop();
                self.tags = Ghost(t3.drop_last());
                proof {
                    assert(s3.len() > 0);
                    lemma_ssum_pop(nodes, s3, p, e);
                    if eq {
                        lemma_tagged_base(s3, t3, st0, tg0, ii, ak, ii, 0, nb);
                        assert(s3.len() > st0.len()) by {
                            if s3.len() == st0.len() {
                                assert(s3.subrange(0, st0.len() as int) =~= s3);
                                assert(s3.last() == st0.last());
                            }
                        };
                        lemma_tagged_pop(s3, t3, st0, tg0, ii, ak, nb);
                    }
                }
            }
        } else {
            let ghost s1 = self.stack@;
            let ghost t1 = self.tags@;
            self.push_child(id, g.child, Ghost((ii, 0int)))?;
            proof {
                lemma_ssum_push(nodes, s1, Work::Enter { id: g.child, reset: false }, p, e);
                if eq {
                    lemma_tagged_start(st0, tg0, ii, ak, ii, 0);
                    assert(cbranches(self.ast, g.child) == seq![g.child]);
                    assert(ak[0] == g.child);
                    lemma_tagged_push(s1, t1, st0, tg0, ii, ak, ii, 0, 0, 0, false);
                }
            }
        }
        if let ast::Condition::Assertion { callout, assertion } = cond {
            let ghost s4 = self.stack@;
            let ghost t4 = self.tags@;
            self.push_child(id, *assertion, Ghost((ii, nb)))?;
            proof {
                lemma_ssum_push(nodes, s4, Work::Enter { id: *assertion, reset: false }, p, e);
                if eq {
                    assert(ak[nb] == *assertion);
                    lemma_tagged_push(s4, t4, st0, tg0, ii, ak, ii, 0, nb, nb, false);
                }
            }
            if let Some(c) = callout {
                let ghost s5 = self.stack@;
                let ghost t5 = self.tags@;
                self.push_child(id, *c, Ghost((ii, nb + 1)))?;
                proof {
                    lemma_ssum_push(nodes, s5, Work::Enter { id: *c, reset: false }, p, e);
                    if eq {
                        assert(ak[nb + 1] == *c);
                        lemma_tagged_push(s5, t5, st0, tg0, ii, ak, ii, 0, nb + 1, nb + 1, false);
                    }
                }
            }
        }
        Ok(())
    }
}

// ---- Pass 1: numbering ----

#[derive(Debug)]
struct Numbering {
    /// The group number of each AST node that is a capturing group, else 0.
    groups: Vec<u32>,
    names: NameTable,
    captures: u32,
    dupnames: bool,
}

/// The numbering `groups`, `captures` of a pattern of alternatives and
/// groups `a`: its capturing groups ([`crate::subset::gcaps`]) numbered
/// 1 on in the order of their `(`, one number for each node.
spec fn gnumbered(a: &Ast, groups: Seq<u32>, captures: u32) -> bool {
    let cs = crate::subset::gcaps(a.nodes@, a.root.spec_index() as int, 2);
    &&& groups.len() == a.nodes@.len()
    &&& captures as int == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] groups[cs[i]] == (i + 1) as u32
}

/// A pattern of alternatives and groups whose capturing groups the walk
/// can number ([`crate::subset::gcaps_ok`]), with a fresh walker on it.
spec fn gnum_start(ast: &Ast, w: Walker) -> bool {
    &&& crate::subset::ast_is_gseq(ast)
    &&& crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int)
    &&& w.ast == ast
    &&& gfresh(w)
    &&& w.bracount == 0
}

/// The walk `w` of a pattern of alternatives and groups has counted the
/// first `bracount` of its capturing groups, and its works will enter
/// the rest.
spec fn wbr(ast: &Ast, w: Walker) -> bool {
    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
    &&& w.bracount as int <= cs.len()
    &&& wcaps(ast.nodes@, w.stack@) == cs.subrange(w.bracount as int, cs.len() as int)
}

/// A walk entering a capturing group next has counted fewer than all, and
/// the group is the next one.
proof fn lemma_wbr_top(ast: &Ast, w: Walker, c: int)
    requires
        wex(ast.nodes@, w.visited@, w.stack@, c),
        wbr(ast, w),
        w.stack@.len() > 0,
        w.stack@.last() matches Work::Enter { id, .. } && crate::subset::acap(ast.nodes@[id.spec_index() as int]),
    ensures
        ({
            let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
            &&& (w.bracount as int) < cs.len()
            &&& cs[w.bracount as int] == w.stack@.last()->Enter_id.spec_index()
        }),
{
    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
    let b = w.bracount as int;
    let id = w.stack@.last()->Enter_id;
    let k = id.spec_index() as int;
    lemma_wcaps_enter(ast, w.visited@, w.stack@, c);
    let w1c = wcaps(ast.nodes@, w.stack@.drop_last() + entered_works(ast, id));
    assert(wcaps(ast.nodes@, w.stack@) == seq![k] + w1c);
    assert((seq![k] + w1c)[0] == k);
    assert(cs.subrange(b, cs.len() as int).len() > 0);
    assert(cs.subrange(b, cs.len() as int)[0] == cs[b]);
}

/// One step of a [`wex`] walk keeps [`wbr`]: entering a capturing group
/// counts it, and nothing else does. In a z3 instance of its own: in the
/// module's shared one its cost swings with what is verified before it.
#[verifier::spinoff_prover]
proof fn lemma_wbr_step(ast: &Ast, w0: Walker, w1: Walker, c: int)
    requires
        wex(ast.nodes@, w0.visited@, w0.stack@, c),
        wbr(ast, w0),
        w0.stack@.len() > 0,
        w0.stack@.last() is Exit || w0.stack@.last() is Branch ==> w1.stack@ == w0.stack@.drop_last() && w1.bracount == w0.bracount,
        w0.stack@.last() matches Work::Enter { id, .. } ==> (id.spec_index() < ast.nodes@.len() && {
            let k = id.spec_index() as int;
            &&& w1.stack@ == w0.stack@.drop_last() + entered_works(ast, id)
            &&& (crate::subset::acap(ast.nodes@[k]) ==> w1.bracount == w0.bracount + 1)
            &&& (!crate::subset::acap(ast.nodes@[k]) ==> w1.bracount == w0.bracount)
        }),
    ensures
        wbr(ast, w1),
{
    let nodes = ast.nodes@;
    let cs = crate::subset::gcaps(nodes, ast.root.spec_index() as int, 2);
    let b = w0.bracount as int;
    let s0 = w0.stack@;
    if s0.last() is Enter {
        let k = s0.last()->Enter_id.spec_index() as int;
        lemma_wcaps_enter(ast, w0.visited@, s0, c);
        let w1c = wcaps(nodes, w1.stack@);
        if crate::subset::acap(nodes[k]) {
            lemma_wbr_top(ast, w0, c);
            assert(w1c =~= (seq![k] + w1c).drop_first());
            assert(cs.subrange(b + 1, cs.len() as int) =~= cs.subrange(b, cs.len() as int).drop_first());
        } else {
            assert(Seq::<int>::empty() + w1c =~= w1c);
        }
    } else {
        lemma_wcaps_cat(nodes, s0.drop_last(), seq![s0.last()]);
        assert(s0.drop_last() + seq![s0.last()] =~= s0);
        lemma_wcaps_one(nodes, s0.last());
        assert(Seq::<int>::empty() + wcaps(nodes, s0.drop_last()) =~= wcaps(nodes, s0.drop_last()));
    }
}

/// The first `b` capturing groups `cs` are numbered 1 on in `groups`, and
/// walked (`v`).
#[verifier::opaque]
spec fn numbered_to(groups: Seq<u32>, cs: Seq<int>, v: Seq<bool>, b: int) -> bool {
    forall|i: int|
        #![trigger cs[i]]
        0 <= i < b ==> 0 <= cs[i] < groups.len() && cs[i] < v.len() && groups[cs[i]] == (i + 1) as u32 && v[cs[i]]
}

/// [`numbered_to`] with a node walked that was not: the groups numbered
/// keep their numbers, and that one is the next group, numbered.
proof fn lemma_numbered_next(groups: Seq<u32>, cs: Seq<int>, v: Seq<bool>, b: int, k: int)
    requires
        numbered_to(groups, cs, v, b),
        0 <= b < cs.len(),
        cs[b] == k,
        0 <= k < groups.len(),
        k < v.len(),
        !v[k],
    ensures
        numbered_to(groups.update(k, (b + 1) as u32), cs, v.update(k, true), b + 1),
{
    reveal(numbered_to);
    let g1 = groups.update(k, (b + 1) as u32);
    let v1 = v.update(k, true);
    assert forall|i: int| 0 <= i < b + 1 implies 0 <= #[trigger] cs[i] < g1.len() && cs[i] < v1.len() && g1[cs[i]] == (i + 1) as u32 && v1[cs[i]] by {
        if i < b {
            assert(0 <= cs[i] < groups.len() && cs[i] < v.len() && groups[cs[i]] == (i + 1) as u32 && v[cs[i]]);
            assert(cs[i] != k);
        }
    }
}

/// [`numbered_to`] with one more node walked.
proof fn lemma_numbered_walk(groups: Seq<u32>, cs: Seq<int>, v: Seq<bool>, b: int, k: int)
    requires
        numbered_to(groups, cs, v, b),
    ensures
        numbered_to(groups, cs, v.update(k, true), b),
{
    reveal(numbered_to);
    let v1 = v.update(k, true);
    assert forall|i: int| 0 <= i < b implies 0 <= #[trigger] cs[i] < groups.len() && cs[i] < v1.len() && groups[cs[i]] == (i + 1) as u32 && v1[cs[i]] by {
        assert(0 <= cs[i] < groups.len() && cs[i] < v.len() && groups[cs[i]] == (i + 1) as u32 && v[cs[i]]);
    }
}

/// Where the numbering walk of a pattern of alternatives and groups is:
/// it has counted the first `bracount` capturing groups, each numbered and
/// walked, and the works left will enter the rest.
spec fn gnum_at(ast: &Ast, w: Walker, groups: Seq<u32>) -> bool {
    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
    let b = w.bracount as int;
    &&& groups.len() == ast.nodes@.len()
    &&& b <= cs.len()
    &&& wcaps(ast.nodes@, w.stack@) == cs.subrange(b, cs.len() as int)
    &&& numbered_to(groups, cs, w.visited@, b)
}

/// The numbering walk starts with nothing counted.
proof fn lemma_gnum_start(ast: &Ast, w: Walker, groups: Seq<u32>)
    requires
        gnum_start(ast, w),
        groups.len() == ast.nodes@.len(),
    ensures
        gnum_at(ast, w, groups),
{
    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
    lemma_wcaps_one(ast.nodes@, Work::Enter { id: ast.root, reset: false });
    assert(cs.subrange(0, cs.len() as int) =~= cs);
    reveal(numbered_to);
}

/// One step of the numbering walk keeps [`gnum_at`]: an `Exit` or a
/// `Branch` enters nothing, and entering a node counts it if it is a
/// capturing group, numbered `bracount` once counted.
#[verifier::spinoff_prover]
proof fn lemma_gnum_step(ast: &Ast, w0: Walker, w1: Walker, groups0: Seq<u32>, groups1: Seq<u32>, c: int)
    requires
        crate::subset::ast_is_gseq(ast),
        w0.ast == ast,
        w1.ast == ast,
        wex(ast.nodes@, w0.visited@, w0.stack@, c),
        w0.visited@.len() == ast.nodes@.len(),
        gnum_at(ast, w0, groups0),
        w0.stack@.len() > 0,
        w0.stack@.last() is Exit || w0.stack@.last() is Branch ==> w1.stack@ == w0.stack@.drop_last() && w1.visited@ == w0.visited@
            && w1.bracount == w0.bracount && groups1 == groups0,
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && id.spec_index() < ast.nodes@.len() && {
            let k = id.spec_index() as int;
            &&& w1.stack@ == w0.stack@.drop_last() + entered_works(ast, id)
            &&& w1.visited@ == w0.visited@.update(k, true)
            &&& (crate::subset::acap(ast.nodes@[k]) ==> w1.bracount == w0.bracount + 1 && groups1 == groups0.update(k, w1.bracount))
            &&& (!crate::subset::acap(ast.nodes@[k]) ==> w1.bracount == w0.bracount && groups1 == groups0)
        }),
    ensures
        gnum_at(ast, w1, groups1),
{
    let nodes = ast.nodes@;
    let cs = crate::subset::gcaps(nodes, ast.root.spec_index() as int, 2);
    let b = w0.bracount as int;
    let s0 = w0.stack@;
    if s0.last() is Enter {
        let k = s0.last()->Enter_id.spec_index() as int;
        lemma_wcaps_enter(ast, w0.visited@, s0, c);
        let w1c = wcaps(nodes, w1.stack@);
        if crate::subset::acap(nodes[k]) {
            assert(wcaps(nodes, s0) == seq![k] + w1c);
            assert((seq![k] + w1c)[0] == k);
            assert(cs.subrange(b, cs.len() as int).len() > 0);
            assert(cs.subrange(b, cs.len() as int)[0] == cs[b]);
            assert(w1c =~= (seq![k] + w1c).drop_first());
            assert(cs.subrange(b + 1, cs.len() as int) =~= cs.subrange(b, cs.len() as int).drop_first());
            lemma_numbered_next(groups0, cs, w0.visited@, b, k);
        } else {
            assert(Seq::<int>::empty() + w1c =~= w1c);
            lemma_numbered_walk(groups0, cs, w0.visited@, b, k);
        }
    } else {
        lemma_wcaps_cat(nodes, s0.drop_last(), seq![s0.last()]);
        assert(s0.drop_last() + seq![s0.last()] =~= s0);
        lemma_wcaps_one(nodes, s0.last());
        assert(Seq::<int>::empty() + wcaps(nodes, s0.drop_last()) =~= wcaps(nodes, s0.drop_last()));
    }
}

fn number_groups(
    walker: &mut Walker<'_>,
    ast: &Ast,
    opts: &LowerOptions<'_>,
    Tracked(m): Tracked<&mut Meter>,
) -> (r: Result<Numbering, ParseError>)
    ensures
        r matches Ok(n) ==> (nc_groups(ast) && old(walker).ast == ast && plain_works(old(walker).stack@) && old(walker).bracount == 0
            ==> n.captures == 0 && n.names.spec_entries().len() == 0),
        final(walker).ast == old(walker).ast,
        final(walker).visited@.len() == old(walker).visited@.len(),
        crate::subset::ast_is_rseq(ast) && old(walker).ast == ast && run_walk(*old(walker)) && old(walker).bracount == 0
            ==> crate::subset::heap_only(r),
        gnum_start(ast, *old(walker)) ==> crate::subset::heap_only(r),
        r matches Ok(n) ==> (gnum_start(ast, *old(walker)) ==> gnumbered(ast, n.groups@, n.captures)
            && n.names.spec_entries().len() == 0),
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + wpot(*old(walker), old(m).p, old(m).e) + 3 + nbound(old(walker).visited@.len()),
        r matches Ok(n) ==> n.names.spec_entries().len() <= ncap(old(walker).visited@.len()),
{
    let ghost p = m.p;
    let ghost e = m.e;
    let ghost base = m.n + wpot(*walker, p, e);
    // PW6: the names' work. Each add is on a node entered for the first
    // time, so there are at most `v` of them, and each scans at most the
    // names so far and one more.
    let ghost v: nat = walker.visited@.len();
    let ghost u0: nat = unvisited(walker.visited@);
    let ghost mut adds: nat = 0;
    proof {
        lemma_unvisited_le(walker.visited@);
        assert(times(0, ncap(v) + 1) == 0) by {
            reveal(times);
        }
    }
    let ghost run = crate::subset::ast_is_rseq(ast) && walker.ast == ast && run_walk(*walker) && walker.bracount == 0;
    let ghost grun = gnum_start(ast, *walker);
    let ghost mut c: int = 0;
    proof {
        if run {
            lemma_run_no_groups(ast);
            lemma_run_walk_plain(*walker);
        }
        if grun {
            lemma_wex_fresh(*walker);
            crate::subset::lemma_gseq_nodes(ast);
        }
    }
    let ghost plain = nc_groups(ast) && walker.ast == ast && plain_works(walker.stack@) && walker.bracount == 0;
    let mut groups = try_filled(ast.nodes.len(), 0u32)?;
    let mut names = NameCollector::new();
    proof {
        if grun {
            lemma_gnum_start(ast, *walker, groups@);
        }
    }
    loop
        invariant_except_break
            m.n + wpot(*walker, p, e) <= base + times(adds, ncap(v) + 1),
        invariant
            walker.ast == old(walker).ast,
            walker.visited@.len() == old(walker).visited@.len(),
            v == old(walker).visited@.len(),
            u0 <= v,
            names.count() <= adds,
            names.count() <= super::names::MAX_NAME_COUNT,
            adds + unvisited(walker.visited@) <= u0,
            plain == (nc_groups(ast) && old(walker).ast == ast && plain_works(old(walker).stack@) && old(walker).bracount == 0),
            plain ==> walker.ast == ast && plain_works(walker.stack@) && walker.bracount == 0 && names.count() == 0,
            run == (crate::subset::ast_is_rseq(ast) && old(walker).ast == ast && run_walk(*old(walker)) && old(walker).bracount == 0),
            run ==> plain && run_walk(*walker),
            grun == gnum_start(ast, *old(walker)),
            grun ==> walker.ast == ast && wex(ast.nodes@, walker.visited@, walker.stack@, c) && walker.visited@.len() == ast.nodes@.len(),
            grun ==> gnum_at(ast, *walker, groups@) && names.count() == 0,
            grun ==> forall|e: int| 0 <= e < ast.nodes@.len() ==> #[trigger] crate::subset::gnode(ast.nodes@, e),
            m.p == p && m.e == e && p == old(m).p && e == old(m).e,
            base == old(m).n + wpot(*old(walker), p, e),
        ensures
            walker.ast == old(walker).ast,
            walker.visited@.len() == old(walker).visited@.len(),
            plain ==> walker.bracount == 0 && names.count() == 0,
            grun ==> names.count() == 0 && gnumbered(ast, groups@, walker.bracount),
            m.p == p && m.e == e,
            m.n <= base + 1 + times(adds, ncap(v) + 1),
            names.count() <= adds,
            names.count() <= super::names::MAX_NAME_COUNT,
            adds <= v,
        decreases unvisited(walker.visited@), walker.stack@.len(),
    {
        let ghost w0 = *walker;
        let ghost g0 = groups@;
        proof {
            if run && w0.stack@.len() > 0 {
                lemma_run_next_ok(w0);
            }
            if grun && w0.stack@.len() > 0 {
                if let Work::Enter { id, .. } = w0.stack@.last() {
                    let k = id.spec_index() as int;
                    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
                    crate::subset::lemma_gw_class(ast.nodes@, k, c, 2);
                    if crate::subset::acap(ast.nodes@[k]) {
                        lemma_wcaps_enter(ast, w0.visited@, w0.stack@, c);
                        let w1c = wcaps(ast.nodes@, w0.stack@.drop_last() + entered_works(ast, id));
                        assert(wcaps(ast.nodes@, w0.stack@) == seq![k] + w1c);
                        assert((seq![k] + w1c).len() > 0);
                        assert(cs.subrange(w0.bracount as int, cs.len() as int).len() > 0);
                        assert(w0.bracount < cs.len());
                        assert(cs.len() <= MAX_GROUP_NUMBER);
                    }
                }
                lemma_wex_next_ok(w0, c);
            }
        }
        let ghost n_top = m.n;
        proof {
            // This round, charged before the call that may fail.
            m.n = m.n + 1;
        }
        let ev = match walker.next(Tracked(m)) {
            Ok(ev) => ev,
            Err(err) => {
                proof {
                    // The failed round is counted, within the walk's
                    // last slot.
                    assert(m.n >= n_top + 1 && m.n <= base + 1 + times(adds, ncap(v) + 1));
                    lemma_nbound_adds(v, adds);
                }
                return Err(err);
            },
        };
        proof {
            if run && w0.stack@.len() > 0 {
                lemma_run_walk_step(w0, *walker);
            }
        }
        let Some(event) = ev else {
            proof {
                if grun {
                    let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
                    assert(walker.stack@.len() == 0);
                    assert(cs.subrange(walker.bracount as int, cs.len() as int).len() == 0);
                    reveal(numbered_to);
                    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] groups@[cs[i]] == (i + 1) as u32 by {
                        assert(0 <= cs[i] < groups@.len());
                    }
                }
            }
            break;
        };
        let Event::Enter(id, node) = event else {
            proof {
                if grun {
                    lemma_gnum_step(ast, w0, *walker, g0, groups@, c);
                    c = lemma_wex_step(w0, *walker, c);
                }
            }
            continue;
        };
        proof {
            if grun {
                let k = id.spec_index() as int;
                assert(crate::subset::gnode(ast.nodes@, k));
            }
        }
        let Some(name) = capture_name(node) else {
            proof {
                if grun {
                    lemma_gnum_step(ast, w0, *walker, g0, groups@, c);
                    c = lemma_wex_step(w0, *walker, c);
                }
            }
            continue;
        };
        let group = walker.bracount;
        if let Some(slot) = groups.get_mut(id.index()) {
            *slot = group;
        }
        if let Some(name) = name {
            let dupnames = node.options.compile & opt::DUPNAMES != 0;
            let offset = name_end(name).min(opts.pattern.len());
            let tracked mut st = crate::sort::Steps { n: 0 };
            let added = names.add_counted(&name.text, group, dupnames, offset, Tracked(&mut st));
            proof {
                // The call into names.rs, a step from the event's budget,
                // and its scan, at most the names so far and one more,
                // from the names' budget: a node entered for the first
                // time, so at most `v` adds.
                lemma_bnode(walker.ast.nodes@, *node, p, e);
                assert(st.n <= ncap(v) + 1);
                m.n = m.n + 1 + st.n;
                lemma_times_succ(adds, ncap(v) + 1);
                adds = adds + 1;
                lemma_nbound_adds(v, adds);
            }
            added?;
        }
        proof {
            if grun {
                assert(groups@ == g0.update(id.spec_index() as int, group));
                lemma_gnum_step(ast, w0, *walker, g0, groups@, c);
                c = lemma_wex_step(w0, *walker, c);
            }
        }
    }
    // The two calls into names.rs, a step each, and their rounds.
    proof {
        m.n = m.n + 2;
    }
    let ghost count: nat = names.count() as nat;
    let tracked mut sh = crate::sort::Steps { n: 0 };
    let dupnames = names.has_duplicates_counted(Tracked(&mut sh));
    let tracked mut sf = crate::sort::Steps { n: 0 };
    let finished = names.finish_counted(Tracked(&mut sf));
    proof {
        m.n = m.n + sh.n + sf.n;
        lemma_nbound(v, adds, count, sh.n, sf.n);
    }
    Ok(Numbering {
        groups,
        names: finished?,
        captures: walker.bracount,
        dupnames,
    })
}

/// The capturing groups ([`crate::subset::acap`]) among the first `i`
/// nodes, in index order, each as its `(`'s offset and its index: what
/// [`number_in_text_order`]'s scan collects of a pattern of alternatives
/// and groups.
spec fn olist(nodes: Seq<ast::Node>, i: int) -> Seq<(usize, usize)>
    decreases i,
{
    if i <= 0 {
        Seq::empty()
    } else {
        olist(nodes, i - 1) + if crate::subset::acap(nodes[i - 1]) {
            seq![(nodes[i - 1].span.start, (i - 1) as usize)]
        } else {
            Seq::empty()
        }
    }
}

/// [`olist`] holds each capturing group below `i` once.
proof fn lemma_olist(nodes: Seq<ast::Node>, i: int)
    requires
        0 <= i <= nodes.len(),
        nodes.len() <= usize::MAX,
    ensures
        olist(nodes, i).no_duplicates(),
        forall|x: (usize, usize)| #[trigger] olist(nodes, i).contains(x) <==> (x.1 < i && crate::subset::acap(nodes[x.1 as int])
            && x.0 == nodes[x.1 as int].span.start),
        forall|j: int| 0 <= j < olist(nodes, i).len() ==> (#[trigger] olist(nodes, i)[j]).1 < i,
    decreases i,
{
    if i > 0 {
        lemma_olist(nodes, i - 1);
        let a = olist(nodes, i - 1);
        let own: Seq<(usize, usize)> = if crate::subset::acap(nodes[i - 1]) {
            seq![(nodes[i - 1].span.start, (i - 1) as usize)]
        } else {
            Seq::empty()
        };
        let s = olist(nodes, i);
        assert(s == a + own);
        assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).1 < i by {
            if j < a.len() {
                assert(s[j] == a[j]);
            }
        }
        assert forall|x: (usize, usize)| #[trigger] s.contains(x) <==> (x.1 < i && crate::subset::acap(nodes[x.1 as int])
            && x.0 == nodes[x.1 as int].span.start) by {
            if s.contains(x) {
                let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
                if j < a.len() {
                    assert(a[j] == x);
                    assert(a.contains(x));
                }
            }
            if x.1 < i && crate::subset::acap(nodes[x.1 as int]) && x.0 == nodes[x.1 as int].span.start {
                if x.1 < i - 1 {
                    assert(a.contains(x));
                    let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
                    assert(s[j] == x);
                } else {
                    assert(s[a.len() as int] == x);
                }
            }
        }
        assert forall|p: int, q: int| 0 <= p < s.len() && 0 <= q < s.len() && p != q implies s[p] != s[q] by {
            if p < a.len() && q < a.len() {
                assert(s[p] == a[p] && s[q] == a[q]);
            } else if p < a.len() {
                assert(s[p] == a[p]);
                assert(a[p].1 < i - 1);
            } else if q < a.len() {
                assert(s[q] == a[q]);
                assert(a[q].1 < i - 1);
            }
        }
    }
}

/// Two runs of pairs with no repeats and the same elements have the same
/// elements counted.
proof fn lemma_same_counts(a: Seq<(usize, usize)>, b: Seq<(usize, usize)>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|x: (usize, usize)| a.contains(x) <==> b.contains(x),
    ensures
        a.to_multiset() == b.to_multiset(),
{
    broadcast use vstd::seq_lib::to_multiset_contains;
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates();
    assert forall|x: (usize, usize)| a.to_multiset().count(x) == b.to_multiset().count(x) by {
        if a.contains(x) {
            assert(a.to_multiset().contains(x));
            assert(b.to_multiset().contains(x));
        }
    }
    assert(a.to_multiset() =~= b.to_multiset());
}

/// Two runs of pairs in their lexicographic order ([`crate::sort::PairOrder`])
/// with the same elements counted are the same.
proof fn lemma_sorted_same(a: Seq<(usize, usize)>, b: Seq<(usize, usize)>)
    requires
        crate::sort::sorted_by(&crate::sort::PairOrder, a),
        crate::sort::sorted_by(&crate::sort::PairOrder, b),
        a.to_multiset() == b.to_multiset(),
    ensures
        a == b,
    decreases a.len(),
{
    broadcast use vstd::seq_lib::to_multiset_contains;
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    if a.len() == 0 {
        assert(b.len() == 0);
        assert(a =~= b);
    } else {
        let n = a.len() - 1;
        let x = a[n];
        let y = b[n];
        assert(b.contains(y));
        assert(a.to_multiset().count(y) > 0);
        let i = choose|i: int| 0 <= i < a.len() && a[i] == y;
        assert(b.contains(x)) by {
            assert(a.contains(x));
            assert(b.to_multiset().count(x) > 0);
        }
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        if i < n {
            assert(a[i].0 < a[n].0 || (a[i].0 == a[n].0 && a[i].1 <= a[n].1));
        }
        if j < n {
            assert(b[j].0 < b[n].0 || (b[j].0 == b[n].0 && b[j].1 <= b[n].1));
        }
        assert(x == y);
        assert(a.remove(n) =~= a.drop_last());
        assert(b.remove(n) =~= b.drop_last());
        assert(a.drop_last().to_multiset() == b.drop_last().to_multiset());
        lemma_sorted_same(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(x));
        assert(b =~= b.drop_last().push(y));
    }
}

/// The capturing groups of a pattern of alternatives and groups, in the
/// order of their `(`, as [`olist`] has them.
spec fn ccaps(a: &Ast) -> Seq<(usize, usize)> {
    crate::subset::gcaps(a.nodes@, a.root.spec_index() as int, 2).map_values(
        |x: int| (a.nodes@[x].span.start, x as usize),
    )
}

/// [`ccaps`] element by element.
proof fn lemma_ccaps_at(a: &Ast)
    ensures
        ccaps(a).len() == crate::subset::gcaps(a.nodes@, a.root.spec_index() as int, 2).len(),
        forall|j: int| 0 <= j < ccaps(a).len() ==> #[trigger] ccaps(a)[j] == (
            a.nodes@[crate::subset::gcaps(a.nodes@, a.root.spec_index() as int, 2)[j]].span.start,
            crate::subset::gcaps(a.nodes@, a.root.spec_index() as int, 2)[j] as usize,
        ),
{
}

/// Sorting what the scan collects of a pattern of alternatives and groups
/// whose capturing groups start in the order of their `(`
/// ([`crate::subset::gcaps_ok`]) gives them in that order: [`ccaps`].
proof fn lemma_text_order(a: &Ast, sorted: Seq<(usize, usize)>)
    requires
        crate::subset::ast_is_gseq(a),
        crate::subset::gcaps_ok(a, MAX_GROUP_NUMBER as int),
        a.nodes@.len() <= usize::MAX,
        crate::sort::sorted_by(&crate::sort::PairOrder, sorted),
        sorted.to_multiset() == olist(a.nodes@, a.nodes@.len() as int).to_multiset(),
    ensures
        sorted == ccaps(a),
{
    let n = a.nodes@.len() as int;
    let r = a.root.spec_index() as int;
    let cs = crate::subset::gcaps(a.nodes@, r, 2);
    let cc = ccaps(a);
    lemma_olist(a.nodes@, n);
    crate::subset::lemma_gcaps_in(a.nodes@, r, 0, 2);
    crate::subset::lemma_gcaps_all(a.nodes@, r, 0, 2);
    let ol = olist(a.nodes@, n);
    assert forall|p: int, q: int| 0 <= p < cc.len() && 0 <= q < cc.len() && p != q implies cc[p] != cc[q] by {
        if p < q {
            assert(a.nodes@[cs[p]].span.start < a.nodes@[cs[q]].span.start);
        } else {
            assert(a.nodes@[cs[q]].span.start < a.nodes@[cs[p]].span.start);
        }
    }
    assert forall|x: (usize, usize)| ol.contains(x) <==> cc.contains(x) by {
        if ol.contains(x) {
            assert(cs.contains(x.1 as int));
            let j = choose|j: int| 0 <= j < cs.len() && cs[j] == x.1 as int;
            assert(cc[j] == x);
        }
        if cc.contains(x) {
            let j = choose|j: int| 0 <= j < cc.len() && cc[j] == x;
            assert(cc[j] == (a.nodes@[cs[j]].span.start, cs[j] as usize));
        }
    }
    lemma_same_counts(ol, cc);
    assert forall|p: int, q: int| 0 <= p < q < cc.len() implies (#[trigger] cc[p]).0 < (#[trigger] cc[q]).0 || (cc[p].0 == cc[q].0 && cc[p].1 <= cc[q].1) by {
        assert(a.nodes@[cs[p]].span.start < a.nodes@[cs[q]].span.start);
    }
    lemma_sorted_same(sorted, cc);
}

/// Pass 1 for a pattern without `(?|`: group numbers then follow the
/// order of the groups' `(` in the pattern, which is the walk's order, so
/// a scan of the arena finds them. Returns the numbering and the numbered
/// nodes, or `None` (run the walk) for a pattern with `(?|` or one where
/// the scan meets an error, whose order only the walk knows. The caller
/// still checks that the walk of pass 2 reaches every numbered node.
fn number_in_text_order(
    ast: &Ast,
    opts: &LowerOptions<'_>,
    Tracked(m): Tracked<&mut Meter>,
) -> (r: Result<Option<(Numbering, Vec<usize>)>, ParseError>)
    ensures
        final(m).p == old(m).p && final(m).e == old(m).e,
        // PW6: a round per node, per group (twice) and per name, a step
        // for each call into sort.rs and names.rs, and their rounds.
        final(m).n <= old(m).n + tb(ast),
        r matches Ok(Some(p)) ==> p.1@.len() <= ast.nodes@.len(),
        r matches Ok(Some(p)) ==> p.0.names.spec_entries().len() <= ncap(ast.nodes@.len()),
        r matches Ok(Some(p)) ==> (nc_groups(ast) ==> p.0.captures == 0 && p.0.names.spec_entries().len() == 0),
        nc_groups(ast) ==> crate::subset::heap_only(r),
        crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int) ==> crate::subset::heap_only(r),
        r matches Ok(Some(p)) ==> (crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int)
            ==> gnumbered(ast, p.0.groups@, p.0.captures) && p.0.names.spec_entries().len() == 0),
{
    let ghost gs = crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int);
    proof {
        if gs {
            crate::subset::lemma_gseq_nodes(ast);
        }
    }
    let mut opened: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < ast.nodes.len()
        invariant
            i <= ast.nodes@.len(),
            nc_groups(ast) ==> opened@.len() == 0,
            gs == (crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int)),
            gs ==> opened@ == olist(ast.nodes@, i as int),
            gs ==> forall|e: int| 0 <= e < ast.nodes@.len() ==> #[trigger] crate::subset::gnode(ast.nodes@, e),
            opened@.len() <= i,
            m.p == old(m).p && m.e == old(m).e,
            m.n == old(m).n + i,
        decreases ast.nodes@.len() - i,
    {
        proof {
            m.n = m.n + 1;
        }
        let node = &ast.nodes[i];
        i += 1;
        let i = i - 1;
        proof {
            if gs {
                assert(crate::subset::gnode(ast.nodes@, i as int));
            }
        }
        if let ast::NodeKind::Group(g) = &node.kind {
            if matches!(g.kind, GroupKind::BranchReset) {
                return Ok(None);
            }
            if capture_name(node).is_some() {
                try_push(&mut opened, (node.span.start, i), 0)?;
            }
        }
        proof {
            if gs {
                assert(olist(ast.nodes@, i + 1) == olist(ast.nodes@, i as int) + if crate::subset::acap(ast.nodes@[i as int]) {
                    seq![(ast.nodes@[i as int].span.start, i)]
                } else {
                    Seq::empty()
                });
                if crate::subset::acap(ast.nodes@[i as int]) {
                    assert(opened@ =~= olist(ast.nodes@, i + 1));
                } else {
                    assert(opened@ =~= olist(ast.nodes@, i + 1));
                }
            }
        }
    }
    let ghost collected = opened@;
    let ghost nn: nat = ast.nodes@.len();
    let tracked mut st = crate::sort::Steps { n: 0 };
    crate::sort::heap_sort_counted(&crate::sort::PairOrder, opened.as_mut_slice(), Tracked(&mut st));
    proof {
        assert(ast.nodes@.len() == ast.nodes.len());
        assert(opened@.len() <= ast.nodes@.len());
        // The call into sort.rs, a step, and its rounds.
        reveal(sbound);
        crate::sort::lemma_sort_bound_mono(opened@.len() as int, nn as int);
        m.n = m.n + 1 + st.n;
        assert(m.n <= old(m).n + nn + 1 + sbound(nn));
    }
    let ghost m2: int = m.n as int;
    proof {
        if gs {
            lemma_text_order(ast, opened@);
            crate::subset::lemma_gcaps_in(ast.nodes@, ast.root.spec_index() as int, 0, 2);
            lemma_ccaps_at(ast);
        }
    }
    // Two groups at one offset (`windows` and `any`).
    let mut k: usize = 1;
    while k < opened.len()
        invariant
            1 <= k,
            nc_groups(ast) ==> opened@.len() == 0,
            gs == (crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int)),
            gs ==> opened@ == ccaps(ast),
            opened@.len() <= ast.nodes@.len(),
            k <= opened@.len() || k == 1,
            m.p == old(m).p && m.e == old(m).e,
            m.n + 1 == m2 + k,
            m2 <= old(m).n + ast.nodes@.len() + 1 + sbound(nn),
            nn == ast.nodes@.len(),
        decreases opened@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if opened[k - 1].0 == opened[k].0 {
            return Ok(None);
        }
        k += 1;
    }
    let mut groups = try_filled(ast.nodes.len(), 0u32)?;
    let mut names = NameCollector::new();
    let mut numbered = try_with_capacity(opened.len(), 0)?;
    let mut count = 0u32;
    let ghost m3: int = m.n as int;
    proof {
        assert(m3 <= old(m).n + ast.nodes@.len() + 1 + opened@.len() + sbound(nn));
        assert(times(0, ncap(nn) + 1) == 0) by {
            reveal(times);
        }
    }
    let mut k: usize = 0;
    while k < opened.len()
        invariant
            opened@.len() <= ast.nodes@.len(),
            m.p == old(m).p && m.e == old(m).e,
            nn == ast.nodes@.len(),
            m.n <= m3 + 2 * k + times(k as nat, ncap(nn) + 1),
            m3 <= old(m).n + ast.nodes@.len() + 1 + opened@.len() + sbound(nn),
            names.count() <= k,
            names.count() <= super::names::MAX_NAME_COUNT,
            k <= opened@.len(),
            count as int == k,
            numbered@.len() == k,
            crate::room::spec_capacity(&numbered) >= opened@.len(),
            groups@.len() == ast.nodes@.len(),
            opened@.len() == 0 ==> count == 0 && names.count() == 0,
            nc_groups(ast) ==> opened@.len() == 0,
            gs == (crate::subset::ast_is_gseq(ast) && crate::subset::gcaps_ok(ast, MAX_GROUP_NUMBER as int)),
            gs ==> opened@ == ccaps(ast) && names.count() == 0,
            gs ==> forall|j: int| 0 <= j < k ==> #[trigger] groups@[opened@[j].1 as int] == (j + 1) as u32,
            gs ==> forall|e: int| 0 <= e < ast.nodes@.len() ==> #[trigger] crate::subset::gnode(ast.nodes@, e),
            gs ==> forall|j: int| 0 <= j < crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2).len()
                ==> 0 <= #[trigger] crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2)[j] <= ast.root.spec_index()
                && crate::subset::acap(ast.nodes@[crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2)[j]]),
        decreases opened@.len() - k,
    {
        proof {
            m.n = m.n + 1;
            // This round's add, if any, is the `k + 1`th at most.
            lemma_times_succ(k as nat, ncap(nn) + 1);
            lemma_nbound_adds(nn, (k + 1) as nat);
        }
        let i = opened[k].1;
        proof {
            if gs {
                lemma_ccaps_at(ast);
                let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
                assert(opened@[k as int] == ccaps(ast)[k as int]);
                assert(ast.nodes@.len() == ast.nodes.len());
                assert(0 <= cs[k as int] <= ast.root.spec_index());
                assert(i as int == cs[k as int]);
                assert(crate::subset::acap(ast.nodes@[i as int]));
            }
        }
        // The walk reports too many groups, at the group past the limit.
        if count >= MAX_GROUP_NUMBER {
            return Ok(None);
        }
        let ghost g0 = groups@;
        count += 1;
        let Some(node) = ast.nodes.get(i) else {
            return Err(internal());
        };
        let Some(slot) = groups.get_mut(i) else {
            return Err(internal());
        };
        *slot = count;
        crate::room::push_within(&mut numbered, i);
        if let Some(Some(name)) = capture_name(node) {
            let dupnames = node.options.compile & opt::DUPNAMES != 0;
            let offset = name_end(name).min(opts.pattern.len());
            let tracked mut sa = crate::sort::Steps { n: 0 };
            let added = names.add_counted(&name.text, count, dupnames, offset, Tracked(&mut sa));
            proof {
                // The call into names.rs, a step, and its scan, at most
                // the names so far and one more.
                m.n = m.n + 1 + sa.n;
            }
            if added.is_err() {
                return Ok(None);
            }
        }
        proof {
            if gs {
                lemma_ccaps_at(ast);
            }
        }
        proof {
            if gs {
                let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
                assert(opened@[k as int] == (ast.nodes@[cs[k as int]].span.start, cs[k as int] as usize));
                assert forall|j: int| 0 <= j < k + 1 implies #[trigger] groups@[opened@[j].1 as int] == (j + 1) as u32 by {
                    if j < k {
                        assert(g0[opened@[j].1 as int] == (j + 1) as u32);
                        assert(opened@[j] == ccaps(ast)[j]);
                        assert(0 <= cs[j] <= ast.root.spec_index());
                        assert(cs[j] != cs[k as int]) by {
                            assert(ast.nodes@[cs[j]].span.start < ast.nodes@[cs[k as int]].span.start);
                        }
                    }
                }
            }
        }
        k += 1;
    }
    // The two calls into names.rs, a step each, and their rounds.
    let ghost adds: nat = k as nat;
    let ghost ncount: nat = names.count() as nat;
    let tracked mut sh = crate::sort::Steps { n: 0 };
    let dupnames = names.has_duplicates_counted(Tracked(&mut sh));
    let tracked mut sf = crate::sort::Steps { n: 0 };
    let finished = names.finish_counted(Tracked(&mut sf));
    proof {
        m.n = m.n + 2 + sh.n + sf.n;
        lemma_nbound(nn, adds, ncount, sh.n, sf.n);
    }
    let Ok(names) = finished else {
        return Ok(None);
    };
    proof {
        if gs {
            lemma_ccaps_at(ast);
        }
    }
    proof {
        if gs {
            let cs = crate::subset::gcaps(ast.nodes@, ast.root.spec_index() as int, 2);
            assert forall|j: int| 0 <= j < cs.len() implies #[trigger] groups@[cs[j]] == (j + 1) as u32 by {
                assert(opened@[j] == (ast.nodes@[cs[j]].span.start, cs[j] as usize));
                assert(groups@[opened@[j].1 as int] == (j + 1) as u32);
            }
        }
    }
    Ok(Some((
        Numbering {
            groups,
            names,
            captures: count,
            dupnames,
        },
        numbered,
    )))
}

// ---- Pass 2: building ----

/// A condition resolved when the walk enters its group, completed when it
/// leaves.
#[derive(Debug)]
enum PendingCond {
    Ready(Condition),
    /// An assertion condition: the exit step lowers the group's own
    /// assertion and callout.
    Assertion,
}

/// What the enter step of a group hands to its exit step.
#[derive(Debug)]
enum Pending {
    Cond(PendingCond),
    Scan(Box<[u32]>),
}

/// What pass 2 hands to [`lower_with_tables`]: the IR and the errors it
/// recorded (module documentation).
#[derive(Debug)]
struct Built {
    ir: Ir,
    /// The first compile-phase error.
    compile_error: Option<ParseError>,
    /// The first error of upstream's real compile pass.
    branch_error: Option<ParseError>,
    /// The backreferences and calls whose group does not exist, with their
    /// error, for the lookbehind check.
    bad_refs: Vec<(NodeId, ParseError)>,
    /// The class nodes written `[]` (upstream's `META_CLASS_EMPTY`), in
    /// node order, for the lookbehind check.
    empty_classes: Vec<NodeId>,
}

#[derive(Debug)]
struct Builder<'a, 'p> {
    ast: &'a Ast,
    pattern: &'p [u8],
    opts: LowerOptions<'p>,
    groups: Vec<u32>,
    names: NameTable,
    captures: u32,
    nodes: Vec<Node>,
    /// The IR node of each AST node built so far. `None` for option
    /// settings, which become nothing.
    ir_of: Vec<Option<NodeId>>,
    pending: Vec<Pending>,
    facts: Facts,
    /// Unicode data and the character tables shared by the pattern's
    /// classes.
    classes: class::Cache<'p>,
    /// Upstream's running `offset` of `compile_branch()`, for each branch
    /// being built, innermost last: the root's, then one for each open
    /// group, reset to 0 when the group's next branch starts. Items set it
    /// as upstream's compile phase does: a numbered or named backreference
    /// or call (where upstream recorded the reference), a string callout
    /// (its delimiter), and the condition of `(?(n)` (its `(`) and
    /// `(?(DEFINE)`. A conditional group with too many branches reports
    /// the value of the branch it is in.
    offsets: Vec<usize>,
    /// For each group below 10, the offset after the first numbered
    /// backreference to it (upstream's `small_ref_offset`): where upstream
    /// reports any backreference to that group.
    small_refs: [Option<usize>; 10],
    compile_error: Option<ParseError>,
    branch_error: Option<ParseError>,
    bad_refs: Vec<(NodeId, ParseError)>,
    /// [`Built::empty_classes`].
    empty_classes: Vec<NodeId>,
    /// The assertions (lookarounds and scan-substring groups) open around
    /// the node being built: upstream's `assert_depth`, for `\K`.
    assert_depth: u32,
    /// The error of the backreference or call being built, attached to its
    /// node in `bad_refs` once the node exists.
    node_error: Option<ParseError>,
    /// The shape of the class being built, recorded in `class_shapes` once
    /// its node exists.
    node_shape: Option<ClassShape>,
    /// [`Ir::class_shapes`].
    class_shapes: Vec<(NodeId, ClassShape)>,
}

/// The pieces of a sequence's root: a `Concat`'s items, or the root
/// itself, its only one (an `Empty` root among them).
spec fn run_items(a: &Ast) -> Seq<ast::NodeId> {
    match &a.nodes@[a.root.spec_index() as int].kind {
        ast::NodeKind::Concat(items) => items@,
        _ => seq![a.root],
    }
}

/// The work a sequence's walk has left from piece `t` of its root on: the
/// root's `Exit` and the pieces' `Enter`s for a `Concat`; none for a root
/// that is its only piece.
spec fn run_rest(a: &Ast, t: int) -> Seq<Work> {
    match &a.nodes@[a.root.spec_index() as int].kind {
        ast::NodeKind::Concat(items) => seq![Work::Exit(a.root)] + rev_enters(items@.subrange(t, items@.len() as int)),
        _ => Seq::empty(),
    }
}

/// The child of the repeat that piece `t` of a sequence ends with.
spec fn rep_child(a: &Ast, t: int) -> ast::NodeId {
    a.nodes@[run_items(a)[t].spec_index() as int].kind->Repeat_0.child
}

/// AST node `k + s` of a sequence, `s` its option setting's nodes
/// ([`crate::subset::ast_pre`]), is lowered to node `k` of the arena,
/// with its span and options: an item to an item node of its token (a
/// class to a sequence's class set), a repeat to a repeat of node `k - 1`
/// with its counts and its greed (`UNGREEDY` applied), a `Concat` to a
/// `Concat` of its pieces' nodes, `Empty` to an empty node.
spec fn built_node(b: Builder, k: int) -> bool {
    let s = crate::subset::ast_pre(b.ast);
    let an = b.ast.nodes@[k + s];
    let n = b.nodes@[k];
    &&& n.span == an.span
    &&& n.options == an.options
    &&& match an.kind {
        ast::NodeKind::Repeat(rr) => n.kind == NodeKind::Repeat(
            Repeat {
                child: NodeId::spec_new((k - 1) as usize),
                min: rr.min,
                max: rr.max,
                greed: crate::subset::rep_greed(rr.greed, an.options.compile),
            },
        ),
        ast::NodeKind::Concat(items) => n.kind matches NodeKind::Concat(out) && out@.len() + s == items@.len() && forall|j: int|
            0 <= j < out@.len() ==> #[trigger] out@[j] == NodeId::spec_new((items@[j + s].spec_index() - s) as usize),
        ast::NodeKind::Empty => n.kind == NodeKind::Empty,
        _ => crate::subset::ir_item(&n.kind) && crate::subset::item_tok(n) == crate::subset::ast_item_tok(&an) && (n.kind matches NodeKind::Class(
            s,
        ) ==> crate::subset::ascii_set(&*s)),
    }
}

/// The first `t` AST nodes of a sequence past its option setting are
/// lowered, in order ([`built_node`]).
spec fn built_upto(b: Builder, t: int) -> bool {
    let s = crate::subset::ast_pre(b.ast);
    &&& b.nodes@.len() >= t
    &&& t + s <= b.ast.nodes@.len()
    &&& forall|k: int| 0 <= k < t ==> #[trigger] built_node(b, k)
    &&& forall|e: int| s <= e < t + s ==> #[trigger] b.ir_of@[e] == Some(NodeId::spec_new((e - s) as usize))
}

/// The arena's length once a sequence's walk has lowered everything:
/// every node, or with an option setting, every node but it, and but the
/// root when it has one piece; none when it is the option setting alone.
spec fn built_len(a: &Ast) -> int {
    let r = a.root.spec_index() as int;
    if crate::subset::ast_pre(a) == 0 {
        r + 1
    } else if a.nodes@[r].kind matches ast::NodeKind::Concat(items) && items@.len() >= 3 {
        r
    } else if a.nodes@[r].kind is Concat {
        r - 1
    } else {
        0
    }
}

/// The arena's length before piece `t` of a sequence's root `items`, `s`
/// its option setting's nodes: none before the option setting.
spec fn arena_at(items: Seq<ast::NodeId>, t: int, s: int) -> int {
    if t < s {
        0
    } else {
        crate::subset::piece_start(items, t) - s
    }
}

/// A sequence's walk lowers nothing only for the option setting alone,
/// the root, node 0, whose slot in `ir_of` it leaves empty.
proof fn lemma_built_len(a: &Ast)
    requires
        crate::subset::ast_is_rseq(a),
    ensures
        built_len(a) >= 0,
        built_len(a) == 0 ==> a.nodes@[a.root.spec_index() as int].kind is SetOptions && a.root.spec_index() == 0
            && crate::subset::ast_pre(a) == 1,
{
    let r = a.root.spec_index() as int;
    lemma_run_items(a);
    if let ast::NodeKind::Concat(citems) = &a.nodes@[r].kind {
        let items = citems@;
        let m = items.len() as int;
        assert(items[m - 1].spec_index() >= crate::subset::piece_start(items, m - 1));
        assert(crate::subset::piece_start(items, m - 1) >= 1);
    }
}

/// A node that is no class, added with no shape, keeps a sequence's
/// shapes as [`crate::subset::shapes_ok`] says.
proof fn lemma_shapes_plain(nodes: Seq<Node>, shapes: Seq<(NodeId, ClassShape)>, n: Node)
    requires
        crate::subset::shapes_ok(nodes, shapes),
        !(n.kind is Class),
    ensures
        crate::subset::shapes_ok(nodes.push(n), shapes),
{
    crate::subset::lemma_ir_dig(&n);
    let b = nodes.push(n);
    assert forall|i: int| 0 <= i < shapes.len() implies (#[trigger] shapes[i]).0.spec_index() < b.len() && crate::subset::gshape(
        shapes[i].1,
    ) && crate::subset::shape_node(b, shapes[i]) by {
        assert(b[shapes[i].0.spec_index() as int] == nodes[shapes[i].0.spec_index() as int]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::pair_node(b[k]) implies exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::partner_shape(shapes[i].1) by {
        assert(b[k] == nodes[k]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_dig(&b[k]) implies exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && shapes[i].1 == ClassShape::Type(CharType::Digit) by {
        assert(b[k] == nodes[k]);
    }
    crate::subset::lemma_ir_not(&n);
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_not(&b[k]) implies exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::not_shape(shapes[i].1) by {
        assert(b[k] == nodes[k]);
    }
}

/// A class node added for a class item of a sequence (`items`,
/// `negated`), with the shape it records (`lit_shape`'s), keeps a
/// sequence's shapes as [`crate::subset::shapes_ok`] says.
proof fn lemma_shapes_class(
    nodes: Seq<Node>,
    shapes: Seq<(NodeId, ClassShape)>,
    n: Node,
    items: Seq<ClassItem>,
    negated: bool,
    shapes2: Seq<(NodeId, ClassShape)>,
)
    requires
        crate::subset::shapes_ok(nodes, shapes),
        crate::subset::cls_good(items, negated),
        n.kind matches NodeKind::Class(set) && crate::subset::set_chars(&*set) == crate::subset::class_view_of(items, negated),
        !crate::subset::ir_dig(&n),
        nodes.len() <= usize::MAX,
        !negated && items.len() == 2 && items[0] is Literal && items[1] is Literal ==> shapes2 == shapes.push(
            (
                NodeId::spec_new(nodes.len() as usize),
                ClassShape::Literals {
                    first: crate::subset::item_char(items[0]),
                    second: Some(crate::subset::item_char(items[1])),
                },
            ),
        ),
        !(!negated && items.len() == 2 && items[0] is Literal && items[1] is Literal) ==> shapes2 == shapes,
    ensures
        crate::subset::shapes_ok(nodes.push(n), shapes2),
{
    let b = nodes.push(n);
    let j = nodes.len() as int;
    NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
    crate::subset::lemma_good_no_not(items, negated, &n);
    let two = !negated && items.len() == 2 && items[0] is Literal && items[1] is Literal;
    if negated {
        crate::subset::lemma_pair_negated(items);
    }
    if two {
        let a = crate::subset::item_char(items[0]);
        let c = crate::subset::item_char(items[1]);
        assert(crate::subset::good_item(items[0]) && crate::subset::good_item(items[1]));
        assert(items == seq![ClassItem::Literal(a), ClassItem::Literal(c)]);
        crate::subset::lemma_pair_two(items, a, c);
    }
    assert(crate::subset::pair_node(n) ==> two);
    assert forall|i: int| 0 <= i < shapes2.len() implies (#[trigger] shapes2[i]).0.spec_index() < b.len()
        && crate::subset::gshape(shapes2[i].1) && crate::subset::shape_node(b, shapes2[i]) by {
        if i < shapes.len() {
            assert(shapes2[i] == shapes[i]);
            assert(b[shapes[i].0.spec_index() as int] == nodes[shapes[i].0.spec_index() as int]);
        } else {
            assert(two);
            assert(b[j] == n);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < shapes2.len() implies (#[trigger] shapes2[x]).0.spec_index()
        < (#[trigger] shapes2[y]).0.spec_index() by {
        if y >= shapes.len() {
            assert(shapes2[x] == shapes[x]);
        } else {
            assert(shapes2[x] == shapes[x] && shapes2[y] == shapes[y]);
        }
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::pair_node(b[k]) implies exists|i: int|
        0 <= i < shapes2.len() && (#[trigger] shapes2[i]).0.spec_index() == k && crate::subset::partner_shape(shapes2[i].1) by {
        if k < j {
            assert(b[k] == nodes[k]);
            let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::partner_shape(
                shapes[i].1,
            );
            assert(shapes2[i] == shapes[i]);
        } else {
            assert(b[k] == n);
            assert(shapes2[shapes.len() as int].0.spec_index() == k);
        }
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_dig(&b[k]) implies exists|i: int|
        0 <= i < shapes2.len() && (#[trigger] shapes2[i]).0.spec_index() == k && shapes2[i].1 == ClassShape::Type(CharType::Digit) by {
        assert(k < j) by {
            if k == j {
                assert(b[k] == n);
            }
        }
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && shapes[i].1 == ClassShape::Type(
            CharType::Digit,
        );
        assert(shapes2[i] == shapes[i]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_not(&b[k]) implies exists|i: int|
        0 <= i < shapes2.len() && (#[trigger] shapes2[i]).0.spec_index() == k && crate::subset::not_shape(shapes2[i].1) by {
        assert(k < j) by {
            if k == j {
                assert(b[k] == n);
            }
        }
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::not_shape(shapes[i].1);
        assert(shapes2[i] == shapes[i]);
    }
}

/// `b` is `a`, or `a` with one more shape, a two-character class's
/// ([`crate::subset::pair_shape`]).
spec fn shapes_grow(a: Seq<(NodeId, ClassShape)>, b: Seq<(NodeId, ClassShape)>) -> bool {
    ||| b == a
    ||| (b.len() == a.len() + 1 && b.drop_last() == a && crate::subset::pair_shape(b.last().1))
}

/// Growing keeps every shape a two-character class's.
proof fn lemma_shapes_grow(a: Seq<(NodeId, ClassShape)>, b: Seq<(NodeId, ClassShape)>)
    requires
        shapes_grow(a, b),
    ensures
        crate::subset::pair_shapes(a) ==> crate::subset::pair_shapes(b),
        crate::subset::gshapes(a) ==> crate::subset::gshapes(b),
{
    if b != a {
        assert forall|k: int| 0 <= k < b.len() && crate::subset::pair_shapes(a) implies crate::subset::pair_shape(#[trigger] b[k].1) by {
            if k < a.len() {
                assert(b[k] == b.drop_last()[k]);
            }
        }
        assert forall|k: int| 0 <= k < b.len() && crate::subset::gshapes(a) implies crate::subset::gshape(#[trigger] b[k].1) by {
            if k < a.len() {
                assert(b[k] == b.drop_last()[k]);
            }
        }
    }
}

/// Where [`Builder::build`] is on a sequence of pieces it started on as
/// `b0`, at piece `t` of the root, in phase `ph`: the root waits (0);
/// piece `t` waits (1, a `Concat` root only); its item has been entered
/// (2); its repeat has been entered (3), then its item (4), and the item
/// lowered (5); or all is lowered (6); or the option setting, the root's
/// first item or the root itself, has been entered (7). The first `j`
/// nodes are built, where `j` is the arena's length, from the AST's nodes
/// past the option setting, which lowers to none.
spec fn build_at(w: Walker, b: Builder, b0: Builder, t: int, ph: int) -> bool {
    let a = b0.ast;
    let root = a.root;
    let r = root.spec_index() as int;
    let items = run_items(a);
    let m = items.len() as int;
    let j = b.nodes@.len() as int;
    let p = crate::subset::ast_pre(a);
    let s = crate::subset::piece_start(items, t);
    &&& w.ast == a
    &&& b0.same_but_shapes(&b)
    &&& b.node_shape is None
    &&& crate::subset::pair_shapes(b.class_shapes@)
    &&& crate::subset::shapes_ok(b.nodes@, b.class_shapes@)
    &&& b.ir_of@.len() == a.nodes@.len()
    &&& built_upto(b, j)
    &&& p == 1 ==> b.ir_of@[0] is None
    &&& 0 <= t <= m
    &&& (ph == 0 ==> j == 0 && t == 0 && w.stack@ == seq![Work::Enter { id: root, reset: false }])
    &&& (ph == 1 ==> a.nodes@[r].kind is Concat && j == arena_at(items, t, p) && w.stack@ == run_rest(a, t))
    &&& (ph == 2 ==> t < m && t >= p && items[t].spec_index() == s && j == s - p && w.stack@ == run_rest(a, t + 1).push(
        Work::Exit(items[t]),
    ))
    &&& (ph == 3 ==> t < m && t >= p && items[t].spec_index() == s + 1 && j == s - p && w.stack@ == run_rest(a, t + 1).push(
        Work::Exit(items[t]),
    ).push(Work::Enter { id: rep_child(a, t), reset: false }))
    &&& (ph == 4 ==> t < m && t >= p && items[t].spec_index() == s + 1 && j == s - p && w.stack@ == run_rest(a, t + 1).push(
        Work::Exit(items[t]),
    ).push(Work::Exit(rep_child(a, t))))
    &&& (ph == 5 ==> t < m && t >= p && items[t].spec_index() == s + 1 && j == s - p + 1 && w.stack@ == run_rest(
        a,
        t + 1,
    ).push(Work::Exit(items[t])))
    &&& (ph == 6 ==> j == built_len(a) && w.stack@.len() == 0 && (j > 0 ==> b.ir_of@[r] == Some(
        NodeId::spec_new((j - 1) as usize),
    )))
    &&& (ph == 7 ==> p == 1 && t == 0 && j == 0 && w.stack@ == run_rest(a, 1).push(Work::Exit(items[0])))
    &&& 0 <= ph <= 7
}

/// What a sequence's root gives [`build_at`]: its pieces as
/// [`crate::subset::ast_piece`] says, ending just below the root, each
/// after the one before; the node after each is no repeat; and the nodes
/// below the root are no groups.
proof fn lemma_run_items(a: &Ast)
    requires
        crate::subset::ast_is_rseq(a),
    ensures
        ({
            let r = a.root.spec_index() as int;
            let p = crate::subset::ast_pre(a);
            let items = run_items(a);
            let m = items.len() as int;
            &&& m >= 1
            &&& 0 <= p <= 1
            &&& (a.nodes@[r].kind is Concat ==> {
                &&& m >= 2
                &&& crate::subset::piece_start(items, m) == r
                &&& forall|t: int| p <= t < m ==> #[trigger] crate::subset::ast_piece(a, items, t)
                &&& forall|t: int| 0 <= t < m ==> crate::subset::piece_start(items, t) <= (#[trigger] items[t]).spec_index() < r
                &&& p == 1 ==> items[0].spec_index() == 0
            })
            &&& (!(a.nodes@[r].kind is Concat) ==> m == 1 && items[0] == a.root)
            &&& (a.nodes@[r].kind is Empty ==> r == 0 && p == 0)
            &&& (a.nodes@[r].kind is SetOptions ==> r == 0 && p == 1)
            &&& (!(a.nodes@[r].kind is Concat) && !(a.nodes@[r].kind is SetOptions) ==> p == 0)
            &&& (!(a.nodes@[r].kind is Concat) && !(a.nodes@[r].kind is Empty) && !(a.nodes@[r].kind is SetOptions)
                ==> crate::subset::ast_piece(a, items, 0))
            &&& forall|k: int| p <= k < a.nodes@.len() ==> !(#[trigger] a.nodes@[k].kind is SetOptions)
        }),
        no_groups(a),
{
    let r = a.root.spec_index() as int;
    let p = crate::subset::ast_pre(a);
    crate::subset::lemma_rseq_no_group(a);
    if a.nodes@[r].kind is Concat {
        crate::subset::lemma_rseq_items(a);
    }
    assert forall|k: int| p <= k < a.nodes@.len() implies !(#[trigger] a.nodes@[k].kind is SetOptions) by {
        if k < r {
            assert(crate::subset::ast_sitem(&a.nodes@[k]) || crate::subset::ast_rep_at(a, k));
        }
    }
}

/// Piece `t` of a sequence's root, past its option setting: a piece of
/// the AST ([`crate::subset::ast_piece`]), the root itself when it is no
/// `Concat`. [`lemma_run_items`] without its quantified facts, for the
/// proofs those make costly.
proof fn lemma_run_piece(a: &Ast, t: int)
    requires
        crate::subset::ast_is_rseq(a),
        crate::subset::ast_pre(a) <= t < run_items(a).len(),
    ensures
        a.nodes@[a.root.spec_index() as int].kind is Concat || !(a.nodes@[a.root.spec_index() as int].kind is Empty) ==> crate::subset::ast_piece(
            a,
            run_items(a),
            t,
        ),
        !(a.nodes@[a.root.spec_index() as int].kind is Concat) ==> run_items(a) == seq![a.root],
{
    let r = a.root.spec_index() as int;
    if !(a.nodes@[r].kind is Concat) && !(a.nodes@[r].kind is Empty) {
        assert(!(a.nodes@[r].kind is SetOptions));
    }
}

/// A sequence's AST has no group.
proof fn lemma_run_no_groups(a: &Ast)
    requires
        crate::subset::ast_is_rseq(a),
    ensures
        no_groups(a),
        nc_groups(a),
{
    crate::subset::lemma_rseq_no_group(a);
}

/// The walk of a sequence ends only once all is lowered.
proof fn lemma_build_none(w0: Walker, b: Builder, b0: Builder, t: int, ph: int)
    requires
        crate::subset::ast_is_rseq(b0.ast),
        build_at(w0, b, b0, t, ph),
        w0.stack@.len() > 0 ==> !(w0.stack@.last() is Exit) && !(w0.stack@.last() is Enter),
    ensures
        ph == 6,
        b.nodes@.len() == built_len(b0.ast),
{
    let a = b0.ast;
    let items = run_items(a);
    let m = items.len() as int;
    if ph == 1 {
        if t < m {
            assert(w0.stack@.last() == rev_enters(items.subrange(t, m)).last());
        } else {
            assert(w0.stack@.last() == Work::Exit(a.root));
        }
    }
}

/// [`Builder::lowered_kind`] from what each node kind of a sequence gives.
proof fn lemma_lowered_kind<'a, 'p>(
    b0: Builder<'a, 'p>,
    b1: Builder<'a, 'p>,
    id: ast::NodeId,
    node: ast::Node,
    k: Option<NodeKind>,
)
    requires
        node.kind matches ast::NodeKind::Literal(c) ==> (crate::subset::ast_item(&node) && b0.lit_ready(&node) ==> (k matches Some(
            kk,
        ) && crate::subset::lit_lowered(kk, c, node.options.compile)) && b1 == b0),
        node.kind is Dot ==> k == Some(crate::subset::dot_kind(node.options.compile)) && b1 == b0,
        node.kind is Class ==> (crate::subset::ast_item(&node) && b0.class_ready(id, &node) && b0.node_shape is None ==> {
            &&& k matches Some(kk) && crate::subset::ir_item(&kk) && crate::subset::tok_of(kk) == crate::subset::ast_item_tok(&node)
                && (kk matches NodeKind::Class(s) ==> crate::subset::ascii_set(&*s))
            &&& b0.shaped(&b1)
            &&& b1.node_shape == class::lit_shape(b0.ast, id)
        }),
        node.kind matches ast::NodeKind::Class(c) ==> (crate::subset::ast_not(&node) && b0.class_ready(id, &node) && b0.node_shape is None
            ==> {
            &&& k matches Some(NodeKind::Class(s)) && crate::subset::not_ranges(&*s) && s.ranges@[0].0 == crate::subset::item_char(
                c.items@[0],
            )
            &&& b0.shaped(&b1)
            &&& b1.node_shape == class::lit_shape(b0.ast, id)
        }),
        node.kind is Empty ==> k == Some(NodeKind::Empty) && b1 == b0,
        node.kind matches ast::NodeKind::Concat(items) ==> (b0.concat_ready(items@) ==> {
            let li = b0.lowered_items(items@);
            &&& li.len() >= 2 ==> b1 == b0 && (k matches Some(NodeKind::Concat(out)) && out@.len() == li.len() && forall|j: int|
                0 <= j < li.len() ==> #[trigger] out@[j] == b0.ir_of@[li[j].spec_index() as int]->Some_0)
            &&& li.len() < 2 ==> k is None && b0.set_only(&b1, id, b0.ir_of@[li[0].spec_index() as int]->Some_0)
        }),
        node.kind is Repeat ==> (b0.rep_ready(&node) ==> k == Some(b0.rep_kind(&node)) && b1 == b0),
        node.kind is SetOptions ==> k is None && b1 == b0,
        node.kind matches ast::NodeKind::Alternation(items) ==> (b0.alt_ready(items@) ==> b1 == b0 && (k matches Some(
            NodeKind::Alternation(out),
        ) && out@.len() == items@.len() && forall|j: int|
            0 <= j < items@.len() ==> #[trigger] out@[j] == b0.ir_of@[items@[j].spec_index() as int]->Some_0)),
        node.kind matches ast::NodeKind::Group(g) ==> ((g.kind is NonCapture || g.kind is Capture) && b0.has_lowered(g.child) ==> b1 == b0 && k
            == Some(b0.grp_kind(id, g.kind is Capture, g.child))),
        node.kind is CharType ==> (b0.dig_ready(&node) ==> {
            &&& k matches Some(NodeKind::Class(set)) && crate::subset::dig_ranges(&*set)
            &&& b1 == Builder { node_shape: Some(ClassShape::Type(CharType::Digit)), ..b0 }
        }),
        node.kind is Assertion ==> (crate::subset::ast_anc(&node) ==> k == Some(NodeKind::Assertion(crate::subset::ast_anc_of(node)))
            && b1 == b0),
    ensures
        b0.lowered_kind(&b1, id, &node, k),
        b0.kind_ready(id, &node) && b0.node_shape is None && k is Some && !(node.kind is CharType) ==> b0.shaped(&b1),
{
    reveal(Builder::lowered_kind);
    reveal(Builder::shaped);
    if b0.kind_ready(id, &node) && b0.node_shape is None && b1 == b0 {
        assert(b1 == Builder { node_shape: b1.node_shape, ..b0 });
    }
}

/// [`Builder::ok`] reads only the class cache, the arena, `ir_of` and the
/// pending conditions.
proof fn lemma_ok_frame<'a, 'p>(a: Builder<'a, 'p>, b: Builder<'a, 'p>)
    requires
        a.ok(),
        b.classes == a.classes,
        b.nodes == a.nodes,
        b.ir_of == a.ir_of,
        b.pending == a.pending,
    ensures
        b.ok(),
{
}

/// [`Builder::exit`] on node `id` (`node`) of a sequence of pieces does
/// what [`Builder::exited`] says: `bs` on entry, `bm` before
/// `exit_kind`, `bk` after it, `b1` at the end.
proof fn lemma_exited<'a, 'p>(
    bs: Builder<'a, 'p>,
    bm: Builder<'a, 'p>,
    bk: Builder<'a, 'p>,
    b1: Builder<'a, 'p>,
    id: ast::NodeId,
    node: ast::Node,
    k: Option<NodeKind>,
)
    requires
        !(node.kind is Group) && !(node.kind is SetOptions) ==> bm == bs,
        node.kind is SetOptions && crate::subset::i_setting(bs.pattern@, node.span.start as int) ==> bm == bs,
        node.kind matches ast::NodeKind::Group(g) && (g.kind is NonCapture || g.kind is Capture) ==> bm == (Builder { offsets: bm.offsets, ..bs })
            && bm.offsets@ == bs.offsets@.drop_last(),
        bm.lowered_kind(&bk, id, &node, k),
        k is None ==> b1 == bk,
        k matches Some(kk) ==> (bk.node_error is None && !empty_class(&node) ==> bk.pushed(
            &b1,
            id,
            &node,
            kk,
        )),
    ensures
        bs.exited(&b1, id, &node),
{
    reveal(Builder::exited);
    reveal(Builder::lowered_kind);
    reveal(Builder::pushed);
    reveal(Builder::pushed_tok);
    reveal(Builder::pushed_concat);
    reveal(Builder::pushed_alt);
    reveal(Builder::same_but_shapes);
    reveal(Builder::shaped);
    if let ast::NodeKind::Group(g) = node.kind {
        if (g.kind is NonCapture || g.kind is Capture) && bs.has_lowered(g.child) && bs.node_error is None && bs.node_shape is None {
            assert(bm == (Builder { offsets: b1.offsets, ..bs }));
        }
    }
    if let ast::NodeKind::Literal(c) = node.kind {
        if crate::subset::ast_item(&node) && bs.lit_ready(&node) {
            if let Some(kk) = k {
                crate::subset::lemma_lit_lowered(kk, c, node.options.compile);
            }
        }
    }
    // The node added keeps the shapes as `shapes_ok` says: a literal or
    // `.` adds none, a class item the shape `lit_shape` gives it.
    if bs.node_error is None && bs.node_shape is None {
        if let Some(kk) = k {
            let last = b1.nodes@.last();
            if (node.kind is Literal && crate::subset::ast_item(&node) && bs.lit_ready(&node)) || node.kind is Dot {
                assert(b1.nodes@ =~= bs.nodes@.push(last));
                assert(b1.class_shapes@ == bs.class_shapes@);
                if crate::subset::shapes_ok(bs.nodes@, bs.class_shapes@) && bs.nodes@.len() <= usize::MAX {
                    lemma_shapes_plain(bs.nodes@, bs.class_shapes@, last);
                }
            }
            if let ast::NodeKind::Class(c) = node.kind {
                if crate::subset::ast_sitem(&node) && bs.class_ready(id, &node) {
                    assert(b1.nodes@ =~= bs.nodes@.push(last));
                    assert(last.kind is Class);
                    crate::subset::lemma_ir_dig(&last);
                    assert(!crate::subset::ir_dig(&last));
                    if crate::subset::shapes_ok(bs.nodes@, bs.class_shapes@) && bs.nodes@.len() <= usize::MAX {
                        lemma_shapes_class(bs.nodes@, bs.class_shapes@, last, c.items@, c.negated, b1.class_shapes@);
                    }
                }
            }
        }
    }
    if bs.node_error is None && bs.node_shape is None && node.kind is Class && crate::subset::ast_item(&node)
        && bs.class_ready(id, &node) {
        assert(bm == bs);
        if let Some(s) = bk.node_shape {
            assert(b1.class_shapes@.drop_last() =~= bs.class_shapes@);
        }
    }
    // `[^c]` adds its class and its shape.
    if bs.node_error is None && bs.node_shape is None && crate::subset::ast_not(&node) && bs.class_ready(id, &node) {
        reveal(Builder::pushed_not);
        crate::subset::lemma_ast_not(&node);
        assert(bm == bs);
        let last = b1.nodes@.last();
        assert(b1.nodes@ =~= bs.nodes@.push(last));
        assert(b1.class_shapes@ == bk.shapes_after());
        assert(last.span == node.span && last.options == node.options);
        crate::subset::lemma_ir_not(&last);
        assert(crate::subset::ir_not(&last));
        assert(bs.pushed_not(&b1, id, &node));
    }
    // `\d` adds its class and its shape, and may grow the class cache.
    if bs.node_error is None && bs.node_shape is None && node.kind is CharType && bs.dig_ready(&node) {
        reveal(Builder::pushed_dig);
        crate::subset::lemma_ast_dig(&node);
        assert(bm == bs);
        let last = b1.nodes@.last();
        assert(b1.class_shapes@ == bk.shapes_after());
        assert(last.span == node.span && last.options == node.options);
        crate::subset::lemma_ir_dig(&last);
        assert(crate::subset::ir_dig(&last));
        assert(bs.pushed_dig(&b1, id, &node));
    }
}

/// `\d`'s node, added with its shape, keeps the shapes as
/// [`crate::subset::shapes_ok`] says.
proof fn lemma_shapes_dig(nodes: Seq<Node>, shapes: Seq<(NodeId, ClassShape)>, n: Node)
    requires
        crate::subset::shapes_ok(nodes, shapes),
        crate::subset::gshapes(shapes),
        crate::subset::ir_dig(&n),
        nodes.len() <= usize::MAX,
    ensures
        crate::subset::shapes_ok(
            nodes.push(n),
            shapes.push((NodeId::spec_new(nodes.len() as usize), ClassShape::Type(CharType::Digit))),
        ),
        crate::subset::gshapes(shapes.push((NodeId::spec_new(nodes.len() as usize), ClassShape::Type(CharType::Digit)))),
{
    let b = nodes.push(n);
    let j = nodes.len() as int;
    let e = (NodeId::spec_new(j as usize), ClassShape::Type(CharType::Digit));
    let s2 = shapes.push(e);
    NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
    crate::subset::lemma_ir_dig(&n);
    if let NodeKind::Class(set) = n.kind {
        crate::subset::lemma_dig_ranges(&*set);
        crate::subset::lemma_low_not_dig(&*set);
        if crate::subset::pair_set(crate::subset::set_chars(&*set)) {
            let a = choose|a: u32| crate::subset::letter(a) && !crate::subset::odd_case(a) && #[trigger] crate::subset::pair_of(a)
                == crate::subset::set_chars(&*set);
            assert(crate::subset::pair_of(a).contains(a));
            assert(!crate::subset::dig_chars().contains(a));
        }
    }
    assert(!crate::subset::pair_node(n));
    assert forall|i: int| 0 <= i < s2.len() implies (#[trigger] s2[i]).0.spec_index() < b.len() && crate::subset::gshape(s2[i].1)
        && crate::subset::shape_node(b, s2[i]) by {
        if i < shapes.len() {
            assert(s2[i] == shapes[i]);
            assert(b[shapes[i].0.spec_index() as int] == nodes[shapes[i].0.spec_index() as int]);
        } else {
            assert(s2[i] == e);
            assert(b[j] == n);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < s2.len() implies (#[trigger] s2[x]).0.spec_index() < (#[trigger] s2[y]).0.spec_index() by {
        assert(s2[x] == shapes[x]);
        if y < shapes.len() {
            assert(s2[y] == shapes[y]);
        }
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::pair_node(b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && crate::subset::partner_shape(s2[i].1) by {
        assert(k < j);
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::partner_shape(shapes[i].1);
        assert(s2[i] == shapes[i]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_dig(&b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && s2[i].1 == ClassShape::Type(CharType::Digit) by {
        if k == j {
            assert(s2[shapes.len() as int] == e);
        } else {
            assert(b[k] == nodes[k]);
            let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && shapes[i].1 == ClassShape::Type(
                CharType::Digit,
            );
            assert(s2[i] == shapes[i]);
        }
    }
    crate::subset::lemma_ir_not(&n);
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_not(&b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && crate::subset::not_shape(s2[i].1) by {
        assert(k < j) by {
            if k == j {
                assert(b[k] == n);
            }
        }
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::not_shape(shapes[i].1);
        assert(s2[i] == shapes[i]);
    }
    assert forall|k: int| 0 <= k < s2.len() implies crate::subset::gshape(#[trigger] s2[k].1) by {
        if k < shapes.len() {
            assert(s2[k] == shapes[k]);
        }
    }
}

/// `[^c]`'s node, added with its shape, keeps the shapes as
/// [`crate::subset::shapes_ok`] says.
proof fn lemma_shapes_not(nodes: Seq<Node>, shapes: Seq<(NodeId, ClassShape)>, n: Node)
    requires
        crate::subset::shapes_ok(nodes, shapes),
        crate::subset::gshapes(shapes),
        crate::subset::ir_not(&n),
        nodes.len() <= usize::MAX,
    ensures
        crate::subset::shapes_ok(
            nodes.push(n),
            shapes.push((NodeId::spec_new(nodes.len() as usize), ClassShape::Literals { first: crate::subset::not_char(&n), second: None })),
        ),
        crate::subset::gshapes(
            shapes.push((NodeId::spec_new(nodes.len() as usize), ClassShape::Literals { first: crate::subset::not_char(&n), second: None })),
        ),
{
    broadcast use vstd::iset::lemma_iset_new;

    let b = nodes.push(n);
    let j = nodes.len() as int;
    let e = (NodeId::spec_new(j as usize), ClassShape::Literals { first: crate::subset::not_char(&n), second: None });
    let s2 = shapes.push(e);
    NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
    crate::subset::lemma_ir_not(&n);
    crate::subset::lemma_ir_dig(&n);
    if let NodeKind::Class(set) = n.kind {
        // `[^c]` holds 256, which no case pair does.
        assert(crate::subset::set_chars(&*set).contains(256u32)) by {
            if super::covers(set.ranges@, 256) {
                let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] super::in_range(set.ranges@[k], 256);
                crate::subset::lemma_cls_char(set.ranges@[0].0);
            }
        }
        if crate::subset::pair_set(crate::subset::set_chars(&*set)) {
            let a = choose|a: u32| crate::subset::letter(a) && !crate::subset::odd_case(a) && #[trigger] crate::subset::pair_of(a)
                == crate::subset::set_chars(&*set);
            assert(crate::subset::pair_of(a).contains(256u32));
        }
    }
    assert(!crate::subset::pair_node(n));
    assert(crate::subset::not_shape(e.1));
    assert forall|i: int| 0 <= i < s2.len() implies (#[trigger] s2[i]).0.spec_index() < b.len() && crate::subset::gshape(s2[i].1)
        && crate::subset::shape_node(b, s2[i]) by {
        if i < shapes.len() {
            assert(s2[i] == shapes[i]);
            assert(b[shapes[i].0.spec_index() as int] == nodes[shapes[i].0.spec_index() as int]);
        } else {
            assert(s2[i] == e);
            assert(b[j] == n);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < s2.len() implies (#[trigger] s2[x]).0.spec_index() < (#[trigger] s2[y]).0.spec_index() by {
        assert(s2[x] == shapes[x]);
        if y < shapes.len() {
            assert(s2[y] == shapes[y]);
        }
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::pair_node(b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && crate::subset::partner_shape(s2[i].1) by {
        assert(k < j);
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::partner_shape(shapes[i].1);
        assert(s2[i] == shapes[i]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_dig(&b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && s2[i].1 == ClassShape::Type(CharType::Digit) by {
        assert(k < j);
        assert(b[k] == nodes[k]);
        let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && shapes[i].1 == ClassShape::Type(
            CharType::Digit,
        );
        assert(s2[i] == shapes[i]);
    }
    assert forall|k: int| 0 <= k < b.len() && #[trigger] crate::subset::ir_not(&b[k]) implies exists|i: int|
        0 <= i < s2.len() && (#[trigger] s2[i]).0.spec_index() == k && crate::subset::not_shape(s2[i].1) by {
        if k == j {
            assert(s2[shapes.len() as int] == e);
        } else {
            assert(b[k] == nodes[k]);
            let i = choose|i: int| 0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && crate::subset::not_shape(shapes[i].1);
            assert(s2[i] == shapes[i]);
        }
    }
    assert forall|k: int| 0 <= k < s2.len() implies crate::subset::gshape(#[trigger] s2[k].1) by {
        if k < shapes.len() {
            assert(s2[k] == shapes[k]);
        }
    }
}

/// Node `node` is a class with no item, which [`Builder::add_lowered`]
/// records.
spec fn empty_class(node: &ast::Node) -> bool {
    node.kind matches ast::NodeKind::Class(c) && c.items@.len() == 0
}

/// The work left from piece `t` of a `Concat` root on is the work left
/// after it, then its `Enter` on top.
proof fn lemma_run_rest(a: &Ast, t: int)
    requires
        a.nodes@[a.root.spec_index() as int].kind is Concat,
        0 <= t < run_items(a).len(),
    ensures
        run_rest(a, t) == run_rest(a, t + 1).push(Work::Enter { id: run_items(a)[t], reset: false }),
{
    let items = run_items(a);
    let m = items.len() as int;
    assert(rev_enters(items.subrange(t, m)) =~= rev_enters(items.subrange(t + 1, m)).push(
        Work::Enter { id: items[t], reset: false },
    ));
    assert(run_rest(a, t) =~= run_rest(a, t + 1).push(Work::Enter { id: items[t], reset: false }));
}

/// Pushing a node built as [`built_node`] says keeps the arena so far
/// built: `b` is `bb` with node `j` added for AST node `j` past the
/// option setting.
proof fn lemma_built_push(bb: Builder, b: Builder, j: int)
    requires
        built_upto(bb, j),
        bb.nodes@.len() == j,
        b.ast == bb.ast,
        b.nodes@.len() == j + 1,
        b.nodes@.drop_last() == bb.nodes@,
        b.ir_of@ == bb.ir_of@.update(j + crate::subset::ast_pre(b.ast), Some(NodeId::spec_new(j as usize))),
        0 <= j,
        j + crate::subset::ast_pre(b.ast) < b.ir_of@.len(),
        b.ir_of@.len() == b.ast.nodes@.len(),
        built_node(b, j),
    ensures
        built_upto(b, j + 1),
        crate::subset::ast_pre(b.ast) == 1 && bb.ir_of@[0] is None ==> b.ir_of@[0] is None,
{
    let s = crate::subset::ast_pre(b.ast);
    assert forall|k: int| 0 <= k < j + 1 implies #[trigger] built_node(b, k) by {
        if k < j {
            assert(b.nodes@[k] == bb.nodes@[k]);
            assert(built_node(bb, k));
        }
    }
    assert forall|e: int| s <= e < j + 1 + s implies #[trigger] b.ir_of@[e] == Some(NodeId::spec_new((e - s) as usize)) by {
        if e < j + s {
            assert(bb.ir_of@[e] == Some(NodeId::spec_new((e - s) as usize)));
        }
    }
}
/// Entering a node in a sequence's walk keeps the arena; the phase moves
/// on: from the root to its first piece or its option setting, or from a
/// piece to its item or its repeat, or from a repeat to its item.
proof fn lemma_build_enter<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    t: int,
    ph: int,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        build_at(w0, bb, b0, t, ph),
        w1.ast == w0.ast,
        w0.stack@.len() > 0,
        w0.stack@.last() matches Work::Enter { id, reset } && id.spec_index() < w0.ast.nodes@.len() && (simple_kind(
            &w0.ast.nodes@[id.spec_index() as int].kind,
        ) ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id)),
        b == bb,
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    let a = b0.ast;
    let id = w0.stack@.last()->Enter_id;
    crate::subset::lemma_rseq_no_group(a);
    assert(simple_kind(&a.nodes@[id.spec_index() as int].kind));
    if ph == 0 {
        lemma_enter_root(w0, w1, bb, b0, t)
    } else if ph == 1 {
        lemma_run_items(a);
        lemma_enter_piece(w0, w1, bb, b0, t)
    } else {
        let items = run_items(a);
        assert(ph == 3) by {
            if ph == 2 || ph == 4 || ph == 5 || ph == 7 {
                assert(w0.stack@.last() is Exit);
            }
        }
        lemma_run_items(a);
        assert(id == rep_child(a, t));
        assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int)) by {
            if a.nodes@[a.root.spec_index() as int].kind is Concat {
                assert(crate::subset::ast_piece(a, items, t));
            }
        }
        assert(crate::subset::ast_sitem(&a.nodes@[id.spec_index() as int]));
        assert(entered_works(a, id) == seq![Work::Exit(id)]);
        assert(w1.stack@ =~= run_rest(a, t + 1).push(Work::Exit(items[t])).push(Work::Exit(rep_child(a, t))));
        (t, 4)
    }
}

/// [`lemma_build_enter`] at the root (phase 0).
#[verifier::spinoff_prover]
proof fn lemma_enter_root<'a, 'p>(w0: Walker<'a>, w1: Walker<'a>, bb: Builder<'a, 'p>, b0: Builder<'a, 'p>, t: int) -> (r: (
    int,
    int,
))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        build_at(w0, bb, b0, t, 0),
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Enter { id, reset } && w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id),
    ensures
        build_at(w1, bb, b0, r.0, r.1),
{
    let a = b0.ast;
    let root = a.root;
    let rr = root.spec_index() as int;
    let items = run_items(a);
    let m = items.len() as int;
    let id = w0.stack@.last()->Enter_id;
    lemma_run_items(a);
    assert(w0.stack@.drop_last() =~= Seq::<Work>::empty());
    assert(id == root);
    match &a.nodes@[rr].kind {
        ast::NodeKind::Concat(citems) => {
            assert(citems@ == items);
            assert(items.subrange(0, m) =~= items);
            assert(w1.stack@ =~= run_rest(a, 0));
            (0, 1)
        },
        ast::NodeKind::Repeat(rep) => {
            assert(crate::subset::ast_piece(a, items, 0));
            assert(run_rest(a, 1) =~= Seq::<Work>::empty());
            assert(w1.stack@ =~= run_rest(a, 1).push(Work::Exit(items[0])).push(
                Work::Enter { id: rep_child(a, 0), reset: false },
            ));
            (0, 3)
        },
        ast::NodeKind::SetOptions(_) => {
            assert(run_rest(a, 1) =~= Seq::<Work>::empty());
            assert(w1.stack@ =~= run_rest(a, 1).push(Work::Exit(items[0])));
            (0, 7)
        },
        _ => {
            assert(run_rest(a, 1) =~= Seq::<Work>::empty());
            if !(a.nodes@[rr].kind is Empty) {
                assert(crate::subset::ast_piece(a, items, 0));
            }
            assert(w1.stack@ =~= run_rest(a, 1).push(Work::Exit(items[0])));
            (0, 2)
        },
    }
}

/// [`lemma_build_enter`] at a piece of a `Concat` root, or its option
/// setting (phase 1).
#[verifier::spinoff_prover]
proof fn lemma_enter_piece<'a, 'p>(w0: Walker<'a>, w1: Walker<'a>, bb: Builder<'a, 'p>, b0: Builder<'a, 'p>, t: int) -> (r: (
    int,
    int,
))
    requires
        build_at(w0, bb, b0, t, 1),
        crate::subset::ast_pre(b0.ast) <= t < run_items(b0.ast).len() ==> crate::subset::ast_piece(b0.ast, run_items(b0.ast), t),
        crate::subset::ast_pre(b0.ast) == 1 ==> run_items(b0.ast)[0].spec_index() == 0,
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Enter { id, reset } && w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id),
    ensures
        build_at(w1, bb, b0, r.0, r.1),
{
    let a = b0.ast;
    let items = run_items(a);
    let m = items.len() as int;
    let p = crate::subset::ast_pre(a);
    let s = crate::subset::piece_start(items, t);
    let id = w0.stack@.last()->Enter_id;
    if t < m {
        lemma_run_rest(a, t);
        assert(w0.stack@.drop_last() == run_rest(a, t + 1));
        assert(id == items[t]);
        if t < p {
            assert(a.nodes@[0].kind is SetOptions);
            assert(entered_works(a, id) == seq![Work::Exit(id)]);
            assert(w1.stack@ =~= run_rest(a, 1).push(Work::Exit(items[0])));
            (0, 7)
        } else if items[t].spec_index() == s {
            assert(crate::subset::ast_sitem(&a.nodes@[items[t].spec_index() as int]));
            assert(entered_works(a, id) == seq![Work::Exit(id)]);
            assert(w1.stack@ =~= run_rest(a, t + 1).push(Work::Exit(items[t])));
            (t, 2)
        } else {
            assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int));
            assert(w1.stack@ =~= run_rest(a, t + 1).push(Work::Exit(items[t])).push(
                Work::Enter { id: rep_child(a, t), reset: false },
            ));
            (t, 3)
        }
    } else {
        assert(w0.stack@.last() == Work::Exit(a.root));
        (t, 1)
    }
}

/// Leaving a node in a sequence's walk lowers it ([`built_node`]); the
/// phase moves on: from an item to the next piece, or to its repeat, or
/// from a repeat to the next piece, or from the option setting to the
/// first piece, or from the root to the end.
proof fn lemma_build_exit<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    t: int,
    ph: int,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        crate::subset::pre_text(b0.ast, b0.pattern@),
        build_at(w0, bb, b0, t, ph),
        w1.ast == w0.ast,
        w0.stack@.len() > 0,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && id.spec_index()
            < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    if ph == 1 {
        lemma_exit_root(w0, w1, bb, b, b0, t)
    } else if ph == 2 || ph == 4 {
        lemma_exit_item(w0, w1, bb, b, b0, t, ph)
    } else if ph == 7 {
        lemma_exit_setting(w0, w1, bb, b, b0)
    } else {
        assert(ph == 5) by {
            if ph == 0 || ph == 3 {
                assert(w0.stack@.last() is Enter);
            }
        }
        lemma_exit_rep(w0, w1, bb, b, b0, t)
    }
}

/// [`lemma_build_exit`] at the option setting (phase 7): it lowers to
/// nothing, and the pieces come next, or for the option setting alone,
/// the end.
#[verifier::spinoff_prover]
proof fn lemma_exit_setting<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        crate::subset::pre_text(b0.ast, b0.pattern@),
        build_at(w0, bb, b0, 0, 7),
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && id.spec_index()
            < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    reveal(Builder::exited);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let rr = a.root.spec_index() as int;
    let items = run_items(a);
    let id = w0.stack@.last()->Exit_0;
    lemma_run_items(a);
    assert(id == items[0]);
    assert(id.spec_index() == 0);
    assert(bb.pattern == b0.pattern);
    assert(b == bb);
    if a.nodes@[rr].kind is Concat {
        assert(w1.stack@ == run_rest(a, 1));
        assert(arena_at(items, 1, 1) == 0);
        (1, 1)
    } else {
        assert(w1.stack@ =~= Seq::<Work>::empty());
        (0, 6)
    }
}

/// What [`lemma_build_exit`] knows of the builder after a node is pushed:
/// its fields but the arena, `ir_of` and the shapes are `b0`'s, and its
/// shapes are two-character classes'.
proof fn lemma_exit_frame<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>, b0: Builder<'a, 'p>)
    requires
        b0.same_but_shapes(&bb),
        bb.same_but_shapes(&b),
        crate::subset::pair_shapes(bb.class_shapes@),
        shapes_grow(bb.class_shapes@, b.class_shapes@),
    ensures
        b0.same_but_shapes(&b),
        crate::subset::pair_shapes(b.class_shapes@),
{
    reveal(Builder::same_but_shapes);
    lemma_shapes_grow(bb.class_shapes@, b.class_shapes@);
}

/// Leaving an item or an empty node of a sequence keeps its shapes as
/// [`crate::subset::shapes_ok`] says.
proof fn lemma_exit_shapes<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>, id: ast::NodeId, node: ast::Node)
    requires
        bb.node_error is None && bb.node_shape is None,
        bb.exited(&b, id, &node),
        crate::subset::shapes_ok(bb.nodes@, bb.class_shapes@),
        bb.nodes@.len() <= usize::MAX,
        node.kind is Empty || (crate::subset::ast_sitem(&node) && bb.lit_ready(&node) && bb.class_ready(id, &node)),
    ensures
        crate::subset::shapes_ok(b.nodes@, b.class_shapes@),
{
    reveal(Builder::exited);
    reveal(Builder::pushed);
    reveal(Builder::pushed_tok);
    if node.kind is Empty {
        assert(b.nodes@ =~= bb.nodes@.push(b.nodes@.last()));
        lemma_shapes_plain(bb.nodes@, bb.class_shapes@, b.nodes@.last());
    }
}

/// A repeat or a `Concat` pushed with no shape keeps a sequence's shapes
/// as [`crate::subset::shapes_ok`] says.
proof fn lemma_push_plain<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>)
    requires
        crate::subset::shapes_ok(bb.nodes@, bb.class_shapes@),
        b.nodes@.len() == bb.nodes@.len() + 1,
        b.nodes@.drop_last() == bb.nodes@,
        !(b.nodes@.last().kind is Class),
        b.class_shapes@ == bb.class_shapes@,
    ensures
        crate::subset::shapes_ok(b.nodes@, b.class_shapes@),
{
    assert(b.nodes@ =~= bb.nodes@.push(b.nodes@.last()));
    lemma_shapes_plain(bb.nodes@, bb.class_shapes@, b.nodes@.last());
}

/// [`lemma_build_exit`] at the root `Concat` (phase 1): a `Concat` of its
/// pieces' nodes, or, for an option setting and one piece, that piece's.
#[verifier::spinoff_prover]
proof fn lemma_exit_root<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    t: int,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        build_at(w0, bb, b0, t, 1),
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && id.spec_index()
            < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    reveal(Builder::exited);
    reveal(Builder::pushed_concat);
    reveal(Builder::same_but_shapes);
    reveal(Builder::same_rest);
    let a = b0.ast;
    let root = a.root;
    let rr = root.spec_index() as int;
    let items = run_items(a);
    let m = items.len() as int;
    let p = crate::subset::ast_pre(a);
    let j = bb.nodes@.len() as int;
    let id = w0.stack@.last()->Exit_0;
    lemma_run_items(a);
    assert(bb.node_error is None && bb.node_shape is None);
    if t < m {
        assert(w0.stack@.last() == rev_enters(items.subrange(t, m)).last());
    }
    assert(t == m);
    assert(id == root);
    assert(j == rr - p);
    let citems = a.nodes@[rr].kind->Concat_0;
    assert(citems@ == items);
    // Each piece is lowered, to node `e - p` for its AST node `e`.
    assert forall|k: int| p <= k < m implies bb.has_lowered(#[trigger] items[k]) && bb.ir_of@[items[k].spec_index() as int]
        == Some(NodeId::spec_new((items[k].spec_index() - p) as usize)) by {
        assert(items[k].spec_index() < rr);
        if k >= 1 {
            assert(crate::subset::piece_start(items, k) >= 1);
        }
        assert(p <= items[k].spec_index());
    }
    if p == 1 {
        assert(bb.is_setting(items[0]));
    }
    assert(bb.concat_ready(items));
    let li = bb.lowered_items(items);
    assert(li.len() == m - p);
    assert forall|k: int| 0 <= k < li.len() implies #[trigger] li[k] == items[k + p] by {}
    if li.len() >= 2 {
        NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
        assert(bb.pushed_concat(&b, id, &a.nodes@[rr], li));
        assert(b.nodes@[j] == b.nodes@.last());
        if let NodeKind::Concat(out) = b.nodes@.last().kind {
            assert forall|k: int| 0 <= k < out@.len() implies #[trigger] out@[k] == NodeId::spec_new(
                (items[k + p].spec_index() - p) as usize,
            ) by {
                assert(li[k] == items[k + p]);
            }
        }
        assert(built_node(b, j));
        lemma_built_push(bb, b, j);
        lemma_exit_frame(bb, b, b0);
        lemma_push_plain(bb, b);
        assert(w0.stack@.drop_last() =~= Seq::<Work>::empty());
        (t, 6)
    } else {
        // An option setting and one piece: the root is the piece's node.
        assert(p == 1 && m == 2);
        assert(li[0] == items[1]);
        assert(items[1].spec_index() + 1 == rr);
        assert(bb.set_only(&b, id, bb.ir_of@[li[0].spec_index() as int]->Some_0));
        assert(b.nodes@ == bb.nodes@);
        assert(built_upto(b, j)) by {
            assert forall|k: int| 0 <= k < j implies #[trigger] built_node(b, k) by {
                assert(built_node(bb, k));
            }
            assert forall|e: int| p <= e < j + p implies #[trigger] b.ir_of@[e] == Some(NodeId::spec_new((e - p) as usize)) by {
                assert(bb.ir_of@[e] == Some(NodeId::spec_new((e - p) as usize)));
            }
        }
        assert(b.ir_of@[0] == bb.ir_of@[0]);
        assert(w0.stack@.drop_last() =~= Seq::<Work>::empty());
        (t, 6)
    }
}

/// [`lemma_build_exit`] at an item, of its own piece (phase 2) or of a
/// repeat (phase 4).
#[verifier::spinoff_prover]
proof fn lemma_exit_item<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    t: int,
    ph: int,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        ph == 2 || ph == 4,
        build_at(w0, bb, b0, t, ph),
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && id.spec_index()
            < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    // Unfolded, `piece_start(items, t)` names `items[t - 1]`, which
    // triggers lemma_run_items's bound at `t - 1`, and so down the items.
    hide(crate::subset::piece_start);
    reveal(Builder::exited);
    reveal(Builder::pushed);
    reveal(Builder::pushed_tok);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let root = a.root;
    let rr = root.spec_index() as int;
    let items = run_items(a);
    let j = bb.nodes@.len() as int;
    let id = w0.stack@.last()->Exit_0;
    let node = a.nodes@[id.spec_index() as int];
    assert(t >= 0 ==> crate::subset::piece_start(items, t + 1) == items[t].spec_index() + 1) by {
        reveal(crate::subset::piece_start);
    }
    lemma_run_items(a);
    assert(bb.node_error is None && bb.node_shape is None);
    NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
    let p = crate::subset::ast_pre(a);
    let it = if ph == 2 { items[t] } else { rep_child(a, t) };
    assert(id == it);
    if !(a.nodes@[rr].kind is Empty) {
        assert(crate::subset::ast_piece(a, items, t));
    }
    if ph == 4 {
        assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int));
    }
    assert(id.spec_index() == j + p);
    NodeId::lemma_index(NodeId::spec_new(j as usize), j as usize);
    assert(bb.class_ready(id, &node));
    lemma_lit_ready(bb, b0, id.spec_index() as int);
    if node.kind is Empty {
        assert(bb.pushed(&b, id, &node, NodeKind::Empty));
        assert(b.class_shapes@ == bb.class_shapes@);
    } else {
        assert(crate::subset::ast_sitem(&node));
        assert(bb.pushed_tok(&b, id, &node));
    }
    assert(b.nodes@[j] == b.nodes@.last());
    assert(built_node(b, j));
    lemma_built_push(bb, b, j);
    lemma_exit_frame(bb, b, b0);
    ast::NodeId::lemma_index_max(id);
    lemma_exit_shapes(bb, b, id, node);
    if ph == 4 {
        assert(w1.stack@ =~= run_rest(a, t + 1).push(Work::Exit(items[t])));
        (t, 5)
    } else if a.nodes@[rr].kind is Concat {
        assert(w1.stack@ == run_rest(a, t + 1));
        (t + 1, 1)
    } else {
        assert(w1.stack@ =~= Seq::<Work>::empty());
        (t, 6)
    }
}

/// What [`Builder::exited`] says of a repeat of a lowered item.
proof fn lemma_exited_rep<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>, id: ast::NodeId, node: ast::Node)
    requires
        bb.exited(&b, id, &node),
        bb.node_error is None,
        bb.node_shape is None,
        node.kind is Repeat,
        bb.rep_ready(&node),
    ensures
        bb.pushed(&b, id, &node, bb.rep_kind(&node)),
{
    reveal(Builder::exited);
}

/// The repeat `node`, AST node `id` past the option setting's `j`, pushed
/// as a repeat of the node before it: the arena so far is built, one
/// longer, and the rest of the builder is as [`build_at`] keeps it.
#[verifier::spinoff_prover]
proof fn lemma_rep_pushed<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>, b0: Builder<'a, 'p>, j: int, id: ast::NodeId, node: ast::Node)
    requires
        bb.pushed(&b, id, &node, bb.rep_kind(&node)),
        bb.node_shape is None,
        bb.ast == b0.ast,
        node == b0.ast.nodes@[id.spec_index() as int],
        crate::subset::ast_rep_at(b0.ast, id.spec_index() as int),
        id.spec_index() == j + crate::subset::ast_pre(b0.ast),
        j >= 1,
        bb.ir_of@[j - 1 + crate::subset::ast_pre(b0.ast)] == Some(NodeId::spec_new((j - 1) as usize)),
        built_upto(bb, j),
        bb.nodes@.len() == j,
        bb.ir_of@.len() == b0.ast.nodes@.len(),
        b0.same_but_shapes(&bb),
        crate::subset::pair_shapes(bb.class_shapes@),
        crate::subset::shapes_ok(bb.nodes@, bb.class_shapes@),
    ensures
        built_upto(b, j + 1),
        b0.same_but_shapes(&b),
        crate::subset::pair_shapes(b.class_shapes@),
        crate::subset::shapes_ok(b.nodes@, b.class_shapes@),
        b.node_shape is None,
        b.nodes@.len() == j + 1,
        b.ir_of@.len() == bb.ir_of@.len(),
        b.ir_of@[id.spec_index() as int] == Some(NodeId::spec_new(j as usize)),
        crate::subset::ast_pre(b0.ast) == 1 && bb.ir_of@[0] is None ==> b.ir_of@[0] is None,
{
    reveal(Builder::pushed);
    reveal(Builder::same_but_shapes);
    assert(b.class_shapes@ == bb.class_shapes@);
    assert(b.nodes@[j] == b.nodes@.last());
    assert(built_node(b, j));
    lemma_built_push(bb, b, j);
    lemma_exit_frame(bb, b, b0);
    lemma_push_plain(bb, b);
}

/// [`lemma_build_exit`] at the repeat of a piece's item, just lowered
/// (phase 5).
#[verifier::spinoff_prover]
proof fn lemma_exit_rep<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    t: int,
) -> (r: (int, int))
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        build_at(w0, bb, b0, t, 5),
        w1.ast == w0.ast,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && id.spec_index()
            < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        build_at(w1, b, b0, r.0, r.1),
{
    let a = b0.ast;
    let root = a.root;
    let rr = root.spec_index() as int;
    let items = run_items(a);
    let j = bb.nodes@.len() as int;
    let id = w0.stack@.last()->Exit_0;
    let node = a.nodes@[id.spec_index() as int];
    lemma_run_piece(a, t);
    assert(bb.node_error is None && bb.node_shape is None) by {
        reveal(Builder::same_but_shapes);
    }
    assert(bb.ast == a) by {
        reveal(Builder::same_but_shapes);
    }
    let p = crate::subset::ast_pre(a);
    assert(id == items[t]);
    assert(crate::subset::ast_piece(a, items, t));
    assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int));
    let c = rep_child(a, t);
    assert(c.spec_index() == j - 1 + p);
    assert(bb.ir_of@[j - 1 + p] == Some(NodeId::spec_new((j - 1) as usize)));
    assert(bb.rep_ready(&node));
    lemma_exited_rep(bb, b, id, node);
    lemma_rep_pushed(bb, b, b0, j, id, node);
    if a.nodes@[rr].kind is Concat {
        assert(w1.stack@ == run_rest(a, t + 1));
        (t + 1, 1)
    } else {
        assert(w1.stack@ =~= Seq::<Work>::empty());
        (t, 6)
    }
}

/// Leaving a node in a sequence's walk meets no error but for want of memory
/// ([`Builder::exit`]'s premises): the node is an item, a repeat of a
/// lowered item, the option setting `(?i)`, or the root with every piece
/// lowered.
#[verifier::spinoff_prover]
proof fn lemma_build_exit_ok(w0: Walker, bb: Builder, b0: Builder, t: int, ph: int)
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        crate::subset::pre_text(b0.ast, b0.pattern@),
        build_at(w0, bb, b0, t, ph),
        w0.stack@.len() > 0,
        w0.stack@.last() is Exit,
    ensures
        ({
            let id = w0.stack@.last()->Exit_0;
            &&& id.spec_index() < bb.ir_of@.len()
            &&& bb.node_error is None && bb.node_shape is None
            &&& bb.run_node(id, &b0.ast.nodes@[id.spec_index() as int])
        }),
{
    // No step here reads a token.
    hide(crate::subset::item_tok);
    hide(crate::subset::ast_item_tok);
    reveal(Builder::same_rest);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let root = a.root;
    let rr = root.spec_index() as int;
    let items = run_items(a);
    let m = items.len() as int;
    let p = crate::subset::ast_pre(a);
    let j = bb.nodes@.len() as int;
    let id = w0.stack@.last()->Exit_0;
    lemma_run_items(a);
    if ph == 1 {
        if t < m {
            assert(w0.stack@.last() == rev_enters(items.subrange(t, m)).last());
        }
        assert(id == root);
        lemma_build_exit_ok_root(w0, bb, b0, t);
    } else if ph == 2 || ph == 4 {
        if !(a.nodes@[rr].kind is Empty) || a.nodes@[rr].kind is Concat {
            assert(crate::subset::ast_piece(a, items, t));
        }
        if ph == 4 {
            assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int));
        }
    } else if ph == 5 {
        assert(crate::subset::ast_piece(a, items, t));
        assert(crate::subset::ast_rep_at(a, items[t].spec_index() as int));
        assert(bb.ir_of@[j - 1 + p] == Some(NodeId::spec_new((j - 1) as usize)));
    } else if ph == 7 {
        assert(id == items[0]);
        assert(id.spec_index() == 0);
        assert(bb.pattern == b0.pattern);
    } else {
        assert(ph == 0 || ph == 3);
    }
    lemma_lit_ready(bb, b0, id.spec_index() as int);
}

/// [`lemma_build_exit_ok`] when the sequence's root is left: its pieces
/// are lowered. Its own lemma, so that its facts do not reach the other
/// cases' (#1168).
#[verifier::spinoff_prover]
proof fn lemma_build_exit_ok_root(w0: Walker, bb: Builder, b0: Builder, t: int)
    requires
        crate::subset::ast_is_rseq(b0.ast),
        b0.fresh(),
        build_at(w0, bb, b0, t, 1),
        w0.stack@.len() > 0,
        w0.stack@.last() is Exit,
    ensures
        b0.ast.nodes@[b0.ast.root.spec_index() as int].kind matches ast::NodeKind::Concat(citems) ==> bb.concat_ready(citems@),
{
    hide(crate::subset::item_tok);
    hide(crate::subset::ast_item_tok);
    reveal(Builder::same_rest);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let rr = a.root.spec_index() as int;
    let items = run_items(a);
    let m = items.len() as int;
    let p = crate::subset::ast_pre(a);
    lemma_run_items(a);
    if t < m {
        assert(w0.stack@.last() == rev_enters(items.subrange(t, m)).last());
    }
    if let ast::NodeKind::Concat(citems) = &a.nodes@[rr].kind {
        assert(citems@ == items);
        assert forall|k: int| 1 <= k < citems@.len() implies bb.has_lowered(#[trigger] citems@[k]) by {
            assert(items[k].spec_index() < rr);
            assert(crate::subset::piece_start(items, k) >= 1);
            assert(bb.ir_of@[items[k].spec_index() as int] == Some(NodeId::spec_new((items[k].spec_index() - p) as usize)));
        }
        if p == 0 {
            assert(items[0].spec_index() < rr);
            assert(bb.ir_of@[items[0].spec_index() as int] == Some(NodeId::spec_new(items[0].spec_index() as usize)));
        } else {
            assert(bb.is_setting(items[0]));
        }
    }
}

/// A literal of the AST lowers in a sequence's build with the default
/// tables if it is written caselessly ([`Builder::lit_ready`]).
proof fn lemma_lit_ready<'a, 'p>(bb: Builder<'a, 'p>, b0: Builder<'a, 'p>, k: int)
    requires
        bb.classes == b0.classes,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        0 <= k < b0.ast.nodes@.len(),
    ensures
        bb.lit_ready(&b0.ast.nodes@[k]),
{
}

/// What a sequence's IR node is to the AST node it is made from: the
/// same options, a repeat just where it is one, a class only where it is
/// one.
spec fn node_from(n: Node, an: ast::Node) -> bool {
    &&& n.options == an.options
    &&& (n.kind is Repeat) == (an.kind is Repeat)
    &&& (n.kind is Class ==> an.kind is Class)
}

/// Node `k` a sequence's walk built is AST node `k` past the option
/// setting: made from it, an item of the same token, or a repeat of the
/// node before it of the same token.
proof fn lemma_done_node(bl: Builder, ir: &Ir, k: int)
    requires
        built_upto(bl, bl.nodes@.len() as int),
        0 <= k < bl.nodes@.len(),
        ir.nodes@ == bl.nodes@,
    ensures
        node_from(ir.nodes@[k], bl.ast.nodes@[k + crate::subset::ast_pre(bl.ast)]),
        crate::subset::ast_sitem(&bl.ast.nodes@[k + crate::subset::ast_pre(bl.ast)]) ==> crate::subset::ir_sitem(&ir.nodes@[k])
            && crate::subset::node_tok(ir, k) == crate::subset::ast_node_tok(bl.ast, k + crate::subset::ast_pre(bl.ast)),
        crate::subset::ast_rep_at(bl.ast, k + crate::subset::ast_pre(bl.ast)) ==> crate::subset::ir_rep_at(ir, k),
        crate::subset::ast_rep_at(bl.ast, k + crate::subset::ast_pre(bl.ast)) ==> crate::subset::node_tok(ir, k)
            == crate::subset::ast_node_tok(bl.ast, k + crate::subset::ast_pre(bl.ast)),
{
    let a = bl.ast;
    let p = crate::subset::ast_pre(a);
    assert(ir.nodes@[k] == bl.nodes@[k]);
    assert(built_node(bl, k));
    if let NodeKind::Class(set) = ir.nodes@[k].kind {
        // A class's token is no `\d`'s.
        crate::subset::lemma_low_not_dig(&*set);
    }
    if crate::subset::ast_rep_at(a, k + p) {
        assert(k >= 1);
        assert(bl.nodes@.len() == bl.nodes.len());
        NodeId::lemma_index(NodeId::spec_new((k - 1) as usize), (k - 1) as usize);
        assert(ir.nodes@[k - 1] == bl.nodes@[k - 1]);
        assert(built_node(bl, k - 1));
        assert(crate::subset::ast_sitem(&a.nodes@[k - 1 + p]));
        assert(crate::subset::ir_sitem(&ir.nodes@[k - 1]));
    }
}

/// Item `jj` of the IR root `Concat` a sequence's walk built, `out`, is
/// the node of the AST root's piece `jj + p`, a piece of the IR of the
/// same token, after the one before it.
proof fn lemma_done_item(bl: Builder, ir: &Ir, items: Seq<ast::NodeId>, out: Seq<NodeId>, jj: int)
    requires
        crate::subset::ast_is_rseq(bl.ast),
        built_upto(bl, bl.nodes@.len() as int),
        ir.nodes@ == bl.nodes@,
        bl.ast.nodes@[bl.ast.root.spec_index() as int].kind matches ast::NodeKind::Concat(c) && c@ == items,
        bl.nodes@.len() - 1 + crate::subset::ast_pre(bl.ast) == bl.ast.root.spec_index(),
        out.len() + crate::subset::ast_pre(bl.ast) == items.len(),
        forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] == NodeId::spec_new(
            (items[i + crate::subset::ast_pre(bl.ast)].spec_index() - crate::subset::ast_pre(bl.ast)) as usize,
        ),
        0 <= jj < out.len(),
    ensures
        out[jj].spec_index() + crate::subset::ast_pre(bl.ast) == items[jj + crate::subset::ast_pre(bl.ast)].spec_index(),
        out[jj].spec_index() < bl.nodes@.len() - 1,
        crate::subset::ir_piece_at(ir, out[jj].spec_index() as int),
        jj > 0 ==> out[jj - 1].spec_index() < out[jj].spec_index(),
        jj > 0 && crate::subset::ir_rep_at(ir, out[jj].spec_index() as int) ==> out[jj - 1].spec_index() + 1 < out[jj].spec_index(),
        crate::subset::node_tok(ir, out[jj].spec_index() as int) == crate::subset::ast_node_tok(
            bl.ast,
            items[jj + crate::subset::ast_pre(bl.ast)].spec_index() as int,
        ),
{
    let a = bl.ast;
    let p = crate::subset::ast_pre(a);
    let r = a.root.spec_index() as int;
    lemma_run_items(a);
    assert(a.nodes@.len() == a.nodes.len());
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).spec_index() + p == items[i + p].spec_index() by {
        assert(items[i + p].spec_index() >= p) by {
            if i + p >= 1 {
                assert(items[i + p].spec_index() >= crate::subset::piece_start(items, i + p));
            }
        }
        assert(items[i + p].spec_index() < r);
        NodeId::lemma_index(NodeId::spec_new((items[i + p].spec_index() - p) as usize), (items[i + p].spec_index() - p) as usize);
    }
    assert(crate::subset::ast_piece(a, items, jj + p));
    let e = out[jj].spec_index() as int;
    assert(e + p < r);
    lemma_done_node(bl, ir, e);
    if jj > 0 {
        assert(out[jj - 1].spec_index() + p == items[jj - 1 + p].spec_index());
    }
    if !crate::subset::ast_rep_at(a, e + p) {
        assert(crate::subset::ast_sitem(&a.nodes@[e + p]));
    }
}

/// [`lemma_build_done`] for a root `Concat` of two or more pieces: the
/// IR's root is a `Concat` of their nodes.
#[verifier::spinoff_prover]
proof fn lemma_done_concat(bl: Builder, ir: &Ir, items: Seq<ast::NodeId>)
    requires
        crate::subset::ast_is_rseq(bl.ast),
        built_upto(bl, bl.nodes@.len() as int),
        ir.nodes@ == bl.nodes@,
        bl.nodes@.len() >= 1,
        bl.ast.nodes@[bl.ast.root.spec_index() as int].kind matches ast::NodeKind::Concat(c) && c@ == items,
        items.len() >= 2 + crate::subset::ast_pre(bl.ast),
        bl.nodes@.len() - 1 + crate::subset::ast_pre(bl.ast) == bl.ast.root.spec_index(),
        ir.root == NodeId::spec_new((bl.nodes@.len() - 1) as usize),
    ensures
        ir.nodes@[ir.root.spec_index() as int].kind matches NodeKind::Concat(out) && out@.len() >= 2 && crate::subset::ir_pieces(
            ir,
            out@,
            ir.root.spec_index() as int,
        ),
        crate::subset::ir_rseq_toks(ir) == crate::subset::ast_rseq_toks(bl.ast),
{
    let a = bl.ast;
    let p = crate::subset::ast_pre(a);
    let ri = bl.nodes@.len() - 1;
    assert(bl.nodes@.len() == bl.nodes.len());
    NodeId::lemma_index(NodeId::spec_new(ri as usize), ri as usize);
    assert(ir.nodes@[ri] == bl.nodes@[ri]);
    assert(built_node(bl, ri));
    let out = ir.nodes@[ri].kind->Concat_0@;
    assert forall|jj: int| 0 <= jj < out.len() implies {
        &&& (#[trigger] out[jj]).spec_index() < ri
        &&& crate::subset::ir_piece_at(ir, out[jj].spec_index() as int)
        &&& jj > 0 ==> out[jj - 1].spec_index() < out[jj].spec_index()
        &&& jj > 0 && crate::subset::ir_rep_at(ir, out[jj].spec_index() as int) ==> out[jj - 1].spec_index() + 1 < out[jj].spec_index()
    } by {
        lemma_done_item(bl, ir, items, out, jj);
    }
    assert(crate::subset::ir_rseq_toks(ir) =~= crate::subset::ast_rseq_toks(a)) by {
        assert forall|jj: int| 0 <= jj < out.len() implies crate::subset::node_tok(ir, (#[trigger] out[jj]).spec_index() as int)
            == crate::subset::ast_node_tok(a, items[jj + p].spec_index() as int) by {
            lemma_done_item(bl, ir, items, out, jj);
        }
    }
}

/// A sequence's walk that lowered everything builds the sequence's IR,
/// its nodes the AST's past the option setting, with their options, and a
/// repeat just where the AST has one; for the option setting alone, an
/// empty node of the root's.
proof fn lemma_build_done(w: Walker, bl: Builder, b0: Builder, t: int, ph: int, ir: &Ir)
    requires
        crate::subset::ast_is_rseq(b0.ast),
        build_at(w, bl, b0, t, ph),
        w.stack@.len() == 0,
        ph == 6,
        built_len(b0.ast) > 0 ==> ir.nodes@ == bl.nodes@ && ir.root == NodeId::spec_new((bl.nodes@.len() - 1) as usize),
        built_len(b0.ast) == 0 ==> ir.nodes@ == seq![Node {
            kind: NodeKind::Empty,
            span: b0.ast.nodes@[b0.ast.root.spec_index() as int].span,
            options: b0.ast.nodes@[b0.ast.root.spec_index() as int].options,
        }] && ir.root == NodeId::spec_new(0),
    ensures
        crate::subset::ir_is_rseq(ir),
        crate::subset::ir_rseq_toks(ir) == crate::subset::ast_rseq_toks(b0.ast),
        ir.nodes@.len() + crate::subset::ast_pre(b0.ast) <= b0.ast.nodes@.len() || ir.nodes@.len() == 1,
        forall|k: int| 0 <= k < ir.nodes@.len() ==> (#[trigger] ir.nodes@[k]).options == b0.ast.nodes@[crate::subset::ir_src(b0.ast, k)].options,
        forall|k: int| 0 <= k < ir.nodes@.len() ==> ((#[trigger] ir.nodes@[k]).kind is Repeat) == (b0.ast.nodes@[crate::subset::ir_src(b0.ast, k)].kind is Repeat),
        forall|k: int| 0 <= k < ir.nodes@.len() && (#[trigger] ir.nodes@[k]).kind is Class ==> b0.ast.nodes@[crate::subset::ir_src(b0.ast, k)].kind is Class,
{
    reveal(Builder::same_rest);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let r = a.root.spec_index() as int;
    let p = crate::subset::ast_pre(a);
    let j = bl.nodes@.len() as int;
    assert(a.nodes@.len() == a.nodes.len());
    lemma_run_items(a);
    lemma_built_len(a);
    assert(bl.ast == a);
    if j == 0 {
        // The option setting alone: an empty node.
        assert(crate::subset::ir_src(a, 0) == r);
        assert(crate::subset::ir_rseq_toks(ir) =~= crate::subset::ast_rseq_toks(a));
    } else {
        let ri = j - 1;
        NodeId::lemma_index(NodeId::spec_new(ri as usize), ri as usize);
        assert(j + p <= a.nodes@.len());
        assert forall|k: int| 0 <= k < ir.nodes@.len() implies node_from(#[trigger] ir.nodes@[k], a.nodes@[crate::subset::ir_src(a, k)]) by {
            assert(crate::subset::ir_src(a, k) == k + p);
            lemma_done_node(bl, ir, k);
        }
        assert forall|k: int| 0 <= k < ri implies crate::subset::ir_sitem(#[trigger] &ir.nodes@[k]) || crate::subset::ir_rep_at(ir, k) by {
            assert(k + p < r);
            assert(crate::subset::ast_sitem(&a.nodes@[k + p]) || crate::subset::ast_rep_at(a, k + p));
            lemma_done_node(bl, ir, k);
        }
        match &a.nodes@[r].kind {
            ast::NodeKind::Concat(citems) => {
                let items = citems@;
                if p == 1 && items.len() == 2 {
                    // An option setting and one piece: the root is the
                    // piece's node.
                    assert(ri + p == items[1].spec_index());
                    assert(crate::subset::ast_piece(a, items, 1));
                    lemma_done_node(bl, ir, ri);
                    if !crate::subset::ast_rep_at(a, ri + p) {
                        assert(crate::subset::ast_sitem(&a.nodes@[ri + p]));
                    }
                    assert(crate::subset::ir_piece_at(ir, ri));
                    assert(!(ir.nodes@[ri].kind is Empty) && !(ir.nodes@[ri].kind is Concat)) by {
                        assert(built_node(bl, ri));
                    }
                    assert(crate::subset::ir_rseq_toks(ir) =~= crate::subset::ast_rseq_toks(a));
                } else {
                    assert(ri + p == r);
                    lemma_done_concat(bl, ir, items);
                }
            },
            ast::NodeKind::Empty => {
                assert(ir.nodes@[ri] == bl.nodes@[ri]);
                assert(built_node(bl, ri));
                assert(crate::subset::ir_rseq_toks(ir) =~= crate::subset::ast_rseq_toks(a));
            },
            _ => {
                assert(ri == r);
                lemma_done_node(bl, ir, ri);
                if !crate::subset::ast_rep_at(a, r) {
                    assert(crate::subset::ast_sitem(&a.nodes@[r]));
                }
                assert(crate::subset::ir_rseq_toks(ir) =~= crate::subset::ast_rseq_toks(a));
            },
        }
    }
}

// ---- Pass 2 on a pattern of alternatives and groups ----

/// Where [`Builder::build`] is on a pattern of alternatives and groups
/// it started on as `b0`, its walk to leave node `c` next ([`wex`]): the
/// nodes below `c` are lowered, each to the arena's node of the same
/// index ([`crate::subset::glowered`]); the rest of the builder is `b0`'s
/// but for the shapes, kept as [`crate::subset::shapes_ok`] says, and for
/// the running offsets, one for each group the walk has yet to leave and
/// the root's.
#[verifier::opaque]
spec fn gbuild_at(w: Walker, b: Builder, b0: Builder, c: int) -> bool {
    let n = b0.ast.nodes@;
    &&& w.ast == b0.ast
    &&& wex(n, w.visited@, w.stack@, c)
    &&& w.visited@.len() == n.len()
    &&& b0.same_but_off(&b)
    &&& b.node_shape is None
    &&& crate::subset::gshapes(b.class_shapes@)
    &&& crate::subset::shapes_ok(b.nodes@, b.class_shapes@)
    &&& b.ir_of@.len() == n.len()
    &&& b.nodes@.len() == c
    &&& forall|k: int| 0 <= k < c ==> #[trigger] crate::subset::glowered(n, b.nodes@, k)
    &&& forall|e: int| 0 <= e < c ==> #[trigger] b.ir_of@[e] == Some(NodeId::spec_new(e as usize))
    &&& b.offsets@.len() == 1 + ngroups(n, w.stack@)
    &&& wbr(b0.ast, w)
    &&& forall|k: int| 0 <= k < c && crate::subset::acap(n[k]) ==> #[trigger] crate::subset::igroup(b.nodes@[k].kind) == b0.groups@[k]
}

/// A fresh build of a pattern of alternatives and groups is at node 0.
proof fn lemma_gbuild_start<'a, 'p>(w: Walker<'a>, b0: Builder<'a, 'p>)
    requires
        b0.grun_start(w),
    ensures
        gbuild_at(w, b0, b0, 0),
{
    reveal(gbuild_at);
    reveal(Builder::same_but_off);
    lemma_wex_fresh(w);
    assert(w.stack@.drop_last() =~= Seq::<Work>::empty());
    assert(w.stack@.last() is Enter);
    assert(ngroups(b0.ast.nodes@, w.stack@.drop_last()) == 0);
    assert(ngroups(b0.ast.nodes@, w.stack@) == 0);
    assert(b0.class_shapes@ =~= Seq::<(NodeId, ClassShape)>::empty());
    let cs = crate::subset::gcaps(b0.ast.nodes@, b0.ast.root.spec_index() as int, 2);
    lemma_wcaps_one(b0.ast.nodes@, Work::Enter { id: b0.ast.root, reset: false });
    assert(cs.subrange(0, cs.len() as int) =~= cs);
}

/// Leaving a node in the walk of a pattern of alternatives and groups
/// meets no error but for want of memory ([`Builder::exit`]'s premises):
/// its children are lowered, and a group's running offset is there.
#[verifier::spinoff_prover]
proof fn lemma_gbuild_exit_ok(w0: Walker, bb: Builder, b0: Builder, c: int)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        gbuild_at(w0, bb, b0, c),
        w0.stack@.len() > 0,
        w0.stack@.last() is Exit,
    ensures
        ({
            let id = w0.stack@.last()->Exit_0;
            &&& id.spec_index() < bb.ir_of@.len()
            &&& bb.node_error is None && bb.node_shape is None
            &&& bb.run_node(id, &b0.ast.nodes@[id.spec_index() as int])
        }),
{
    reveal(gbuild_at);
    reveal(Builder::same_but_off);
    let a = b0.ast;
    let n = a.nodes@;
    let id = w0.stack@.last()->Exit_0;
    assert(id.spec_index() == c);
    crate::subset::lemma_gseq_nodes(a);
    assert(crate::subset::gnode(n, c));
    let node = n[c];
    lemma_lit_ready(bb, b0, c);
    match node.kind {
        ast::NodeKind::Concat(items) => {
            assert forall|k: int| 1 <= k < items@.len() implies bb.has_lowered(#[trigger] items@[k]) by {
                assert(bb.ir_of@[items@[k].spec_index() as int] == Some(NodeId::spec_new(items@[k].spec_index() as usize)));
            }
            assert(bb.ir_of@[items@[0].spec_index() as int] == Some(NodeId::spec_new(items@[0].spec_index() as usize)));
        },
        ast::NodeKind::Alternation(items) => {
            assert forall|k: int| 0 <= k < items@.len() implies bb.has_lowered(#[trigger] items@[k]) by {
                assert(bb.ir_of@[items@[k].spec_index() as int] == Some(NodeId::spec_new(items@[k].spec_index() as usize)));
            }
        },
        ast::NodeKind::Group(g) => {
            assert(bb.ir_of@[c - 1] == Some(NodeId::spec_new((c - 1) as usize)));
        },
        ast::NodeKind::Repeat(r) => {
            assert(bb.ir_of@[c - 1] == Some(NodeId::spec_new((c - 1) as usize)));
        },
        ast::NodeKind::Class(_) => {
            crate::subset::lemma_ast_not(&node);
        },
        ast::NodeKind::CharType(_) => {
            // `\d`, with the default tables.
            assert(crate::subset::ast_dig(&node));
            assert(b0.classes.tables.block() is None) by {
                if b0.classes.tables.block() is Some {
                    assert(!(n[c].kind is CharType));
                }
            }
        },
        _ => {},
    }
}

/// The next step of the build of a pattern of alternatives and groups
/// meets no error but for want of memory: the walk can take it
/// ([`Walker::next_ok`]), a node it enters is no group but a
/// non-capturing one, and one it leaves is ready to lower
/// ([`lemma_gbuild_exit_ok`]).
proof fn lemma_gbuild_next_ok(w0: Walker, bb: Builder, b0: Builder, c: int)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        crate::subset::gcaps_ok(b0.ast, MAX_GROUP_NUMBER as int),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        gbuild_at(w0, bb, b0, c),
        w0.stack@.len() > 0,
    ensures
        w0.next_ok(),
        w0.stack@.last() matches Work::Exit(id) ==> id.spec_index() < bb.ir_of@.len() && bb.node_error is None
            && bb.node_shape is None && bb.run_node(id, &b0.ast.nodes@[id.spec_index() as int]),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (w0.ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(
            g,
        ) ==> g.kind is NonCapture || g.kind is Capture),
{
    reveal(gbuild_at);
    if let Work::Enter { id, .. } = w0.stack@.last() {
        crate::subset::lemma_gw_class(w0.ast.nodes@, id.spec_index() as int, c, 2);
        if crate::subset::acap(w0.ast.nodes@[id.spec_index() as int]) {
            lemma_wbr_top(w0.ast, w0, c);
        }
    }
    lemma_wex_next_ok(w0, c);
    if w0.stack@.last() is Exit {
        lemma_gbuild_exit_ok(w0, bb, b0, c);
    }
}

/// Leaving node `c` in the walk of a pattern of alternatives and groups
/// lowers it ([`Builder::exited`]) to the arena's node `c`, as
/// [`crate::subset::glowered`] says, keeping the rest of the builder as
/// [`gbuild_at`] has it; a group's running offset is dropped.
#[verifier::spinoff_prover]
proof fn lemma_gexit_node<'a, 'p>(bb: Builder<'a, 'p>, b: Builder<'a, 'p>, b0: Builder<'a, 'p>, c: int, id: ast::NodeId)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        crate::subset::gcaps_ok(b0.ast, MAX_GROUP_NUMBER as int),
        gnumbered(b0.ast, b0.groups@, b0.captures),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        b0.same_but_off(&bb),
        bb.node_error is None,
        bb.node_shape is None,
        crate::subset::gshapes(bb.class_shapes@),
        crate::subset::shapes_ok(bb.nodes@, bb.class_shapes@),
        bb.ir_of@.len() == b0.ast.nodes@.len(),
        0 <= c < b0.ast.nodes@.len(),
        bb.nodes@.len() == c,
        forall|e: int| 0 <= e < c ==> #[trigger] bb.ir_of@[e] == Some(NodeId::spec_new(e as usize)),
        id.spec_index() == c,
        bb.exited(&b, id, &b0.ast.nodes@[c]),
    ensures
        b0.same_but_off(&b),
        b.node_shape is None,
        crate::subset::gshapes(b.class_shapes@),
        crate::subset::shapes_ok(b.nodes@, b.class_shapes@),
        b.nodes@.len() == c + 1,
        b.nodes@.drop_last() == bb.nodes@,
        crate::subset::glowered(b0.ast.nodes@, b.nodes@, c),
        b.ir_of@ == bb.ir_of@.update(c, Some(NodeId::spec_new(c as usize))),
        b.offsets@ == if b0.ast.nodes@[c].kind is Group { bb.offsets@.drop_last() } else { bb.offsets@ },
        crate::subset::acap(b0.ast.nodes@[c]) ==> crate::subset::igroup(b.nodes@[c].kind) == b0.groups@[c],
{
    reveal(Builder::same_but_off);
    reveal(Builder::exited);
    reveal(Builder::pushed);
    reveal(Builder::pushed_tok);
    reveal(Builder::pushed_concat);
    reveal(Builder::pushed_alt);
    reveal(Builder::same_but_shapes);
    let a = b0.ast;
    let n = a.nodes@;
    let node = n[c];
    crate::subset::lemma_gseq_nodes(a);
    assert(crate::subset::gnode(n, c));
    lemma_lit_ready(bb, b0, c);
    NodeId::lemma_index(NodeId::spec_new(c as usize), c as usize);
    ast::NodeId::lemma_index_max(id);
    assert(bb.class_ready(id, &node));
    match node.kind {
        ast::NodeKind::Concat(items) => {
            assert forall|k: int| 0 <= k < items@.len() implies bb.has_lowered(#[trigger] items@[k]) by {
                assert(bb.ir_of@[items@[k].spec_index() as int] == Some(NodeId::spec_new(items@[k].spec_index() as usize)));
            }
            assert(bb.lowered_items(items@) == items@);
            let out = b.nodes@.last().kind->Concat_0;
            assert forall|j: int| 0 <= j < out@.len() implies (#[trigger] out@[j]).spec_index() == items@[j].spec_index() by {
                assert(bb.ir_of@[items@[j].spec_index() as int] == Some(NodeId::spec_new(items@[j].spec_index() as usize)));
                NodeId::lemma_index(out@[j], items@[j].spec_index() as usize);
            }
            lemma_push_plain(bb, b);
        },
        ast::NodeKind::Alternation(items) => {
            assert forall|k: int| 0 <= k < items@.len() implies bb.has_lowered(#[trigger] items@[k]) by {
                assert(bb.ir_of@[items@[k].spec_index() as int] == Some(NodeId::spec_new(items@[k].spec_index() as usize)));
            }
            let out = b.nodes@.last().kind->Alternation_0;
            assert forall|j: int| 0 <= j < out@.len() implies (#[trigger] out@[j]).spec_index() == items@[j].spec_index() by {
                assert(bb.ir_of@[items@[j].spec_index() as int] == Some(NodeId::spec_new(items@[j].spec_index() as usize)));
                NodeId::lemma_index(out@[j], items@[j].spec_index() as usize);
            }
            lemma_push_plain(bb, b);
        },
        ast::NodeKind::Group(g) => {
            assert(bb.ir_of@[c - 1] == Some(NodeId::spec_new((c - 1) as usize)));
            NodeId::lemma_index(NodeId::spec_new((c - 1) as usize), (c - 1) as usize);
            let bm = Builder { offsets: b.offsets, ..bb };
            if crate::subset::acap(node) {
                let cs = crate::subset::gcaps(n, a.root.spec_index() as int, 2);
                crate::subset::lemma_gcaps_all(n, a.root.spec_index() as int, 0, 2);
                assert(cs.contains(c));
                let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c;
                assert(b0.groups@[cs[i]] == (i + 1) as u32);
                assert(bb.groups@[c] > 0) by {
                    reveal(Builder::same_but_off);
                }
            }
            assert(bm.pushed(&b, id, &node, bb.grp_kind(id, g.kind is Capture, g.child)));
            lemma_push_plain(bm, b);
        },
        ast::NodeKind::Repeat(r) => {
            assert(bb.ir_of@[c - 1] == Some(NodeId::spec_new((c - 1) as usize)));
            assert(bb.rep_ready(&node));
            lemma_push_plain(bb, b);
        },
        ast::NodeKind::CharType(_) => {
            reveal(Builder::pushed_dig);
            assert(crate::subset::ast_dig(&node));
            assert(b0.classes.tables.block() is None) by {
                if b0.classes.tables.block() is Some {
                    assert(!(n[c].kind is CharType));
                }
            }
            assert(bb.dig_ready(&node));
            assert(bb.pushed_dig(&b, id, &node));
            assert(b.nodes@ =~= bb.nodes@.push(b.nodes@.last()));
            lemma_shapes_dig(bb.nodes@, bb.class_shapes@, b.nodes@.last());
        },
        ast::NodeKind::Assertion(_) => {
            assert(crate::subset::ast_anc(&node));
            assert(bb.pushed(&b, id, &node, NodeKind::Assertion(crate::subset::ast_anc_of(node))));
            assert(b.nodes@[c] == b.nodes@.last());
            lemma_push_plain(bb, b);
        },
        ast::NodeKind::Class(cl) => {
            crate::subset::lemma_ast_not(&node);
            if crate::subset::ast_not(&node) {
                reveal(Builder::pushed_not);
                assert(bb.pushed_not(&b, id, &node));
                assert(b.nodes@ =~= bb.nodes@.push(b.nodes@.last()));
                lemma_shapes_not(bb.nodes@, bb.class_shapes@, b.nodes@.last());
                assert(b.nodes@[c] == b.nodes@.last());
            } else {
                assert(crate::subset::ast_sitem(&node));
                assert(bb.pushed_tok(&b, id, &node));
                lemma_shapes_grow(bb.class_shapes@, b.class_shapes@);
                let last = b.nodes@.last();
                assert(b.nodes@[c] == last);
                if let NodeKind::Class(set) = last.kind {
                    assert(crate::subset::cls_good(cl.items@, cl.negated));
                    crate::subset::lemma_good_no_not(cl.items@, cl.negated, &last);
                } else {
                    crate::subset::lemma_ir_not(&last);
                }
            }
        },
        _ => {
            assert(crate::subset::ast_sitem(&node));
            assert(bb.pushed_tok(&b, id, &node));
            lemma_shapes_grow(bb.class_shapes@, b.class_shapes@);
        },
    }
}

/// [`lemma_gexit_node`] in [`gbuild_at`]'s terms: leaving node `c`
/// moves the build on to node `c + 1`.
#[verifier::spinoff_prover]
proof fn lemma_gbuild_exit<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    c: int,
)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        crate::subset::gcaps_ok(b0.ast, MAX_GROUP_NUMBER as int),
        gnumbered(b0.ast, b0.groups@, b0.captures),
        b0.fresh(),
        b0.classes.width == Width::W8,
        crate::subset::case_tables(b0.ast, b0.classes.tables.block()),
        gbuild_at(w0, bb, b0, c),
        w1.ast == w0.ast,
        w0.stack@.len() > 0,
        w0.stack@.last() matches Work::Exit(id) && w1.stack@ == w0.stack@.drop_last() && w1.visited@ == w0.visited@
            && w1.bracount == w0.bracount
            && id.spec_index() < w0.ast.nodes@.len() && bb.exited(&b, id, &w0.ast.nodes@[id.spec_index() as int]),
    ensures
        gbuild_at(w1, b, b0, c + 1),
{
    reveal(gbuild_at);
    let n = b0.ast.nodes@;
    let id = w0.stack@.last()->Exit_0;
    assert(id.spec_index() == c);
    assert(bb.node_error is None) by {
        reveal(Builder::same_but_off);
    }
    lemma_gexit_node(bb, b, b0, c, id);
    assert forall|k: int| 0 <= k < c + 1 implies #[trigger] crate::subset::glowered(n, b.nodes@, k) by {
        if k < c {
            assert(b.nodes@[k] == bb.nodes@[k]);
            assert(crate::subset::glowered(n, bb.nodes@, k));
        }
    }
    assert forall|e: int| 0 <= e < c + 1 implies #[trigger] b.ir_of@[e] == Some(NodeId::spec_new(e as usize)) by {
        if e < c {
            assert(bb.ir_of@[e] == Some(NodeId::spec_new(e as usize)));
        }
    }
    assert forall|k: int| 0 <= k < c + 1 && crate::subset::acap(n[k]) implies #[trigger] crate::subset::igroup(b.nodes@[k].kind) == b0.groups@[k] by {
        if k < c {
            assert(b.nodes@[k] == bb.nodes@[k]);
            assert(crate::subset::igroup(bb.nodes@[k].kind) == b0.groups@[k]);
        }
    }
    lemma_wbr_step(b0.ast, w0, w1, c);
}

/// Entering a node, or starting a branch, in the walk of a pattern of
/// alternatives and groups keeps the arena; a group adds its running
/// offset.
#[verifier::spinoff_prover]
proof fn lemma_gbuild_enter<'a, 'p>(
    w0: Walker<'a>,
    w1: Walker<'a>,
    bb: Builder<'a, 'p>,
    b: Builder<'a, 'p>,
    b0: Builder<'a, 'p>,
    c: int,
)
    requires
        crate::subset::gcaps_ok(b0.ast, MAX_GROUP_NUMBER as int),
        gbuild_at(w0, bb, b0, c),
        w1.ast == w0.ast,
        w0.stack@.len() > 0,
        !(w0.stack@.last() is Exit),
        w0.stack@.last() is Branch ==> w1.stack@ == w0.stack@.drop_last() && w1.visited@ == w0.visited@ && w1.bracount == w0.bracount
            && b == (Builder { offsets: b.offsets, ..bb }) && b.offsets@.len() == bb.offsets@.len(),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && gkind(&w0.ast.nodes@[id.spec_index() as int].kind)
            ==> w1.bracount == w0.bracount),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && id.spec_index() < w0.ast.nodes@.len()
            && crate::subset::acap(w0.ast.nodes@[id.spec_index() as int]) ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id)
            && w1.visited@ == w0.visited@.update(id.spec_index() as int, true) && w1.bracount == w0.bracount + 1),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (!reset && gkind(&w0.ast.nodes@[id.spec_index() as int].kind)
            ==> w1.stack@ == w0.stack@.drop_last() + entered_works(w0.ast, id) && w1.visited@ == w0.visited@.update(
            id.spec_index() as int,
            true,
        )),
        w0.stack@.last() matches Work::Enter { id, reset } ==> (id.spec_index() < w0.ast.nodes@.len() && (!(w0.ast.nodes@[id.spec_index() as int].kind is Group) ==> b == bb) && (w0.ast.nodes@[id.spec_index() as int].kind is Group ==> b == (Builder { offsets: b.offsets, ..bb }) && b.offsets@ == bb.offsets@.push(0))),
    ensures
        gbuild_at(w1, b, b0, c),
{
    reveal(gbuild_at);
    reveal(Builder::same_but_off);
    let n = b0.ast.nodes@;
    if let Work::Enter { id, .. } = w0.stack@.last() {
        crate::subset::lemma_gw_class(n, id.spec_index() as int, c, 2);
        crate::subset::lemma_gw_nodes(n, id.spec_index() as int, c, 2);
        if crate::subset::acap(n[id.spec_index() as int]) {
            lemma_wbr_top(w0.ast, w0, c);
        }
    }
    lemma_wex_next_ok(w0, c);
    let c1 = lemma_wex_step(w0, w1, c);
    if w0.stack@.last() is Enter {
        lemma_ngroups_enter(w0.ast, w0.stack@);
        lemma_wbr_step(w0.ast, w0, w1, c);
    } else {
        assert(w0.stack@.last() is Branch);
        lemma_wbr_step(w0.ast, w0, w1, c);
    }
}

/// The walk of a pattern of alternatives and groups ends only once every
/// node is lowered; the root, the last, is then the arena's last node.
proof fn lemma_gbuild_end<'a, 'p>(w0: Walker<'a>, w1: Walker<'a>, b: Builder<'a, 'p>, b0: Builder<'a, 'p>, c: int)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        gbuild_at(w0, b, b0, c),
        w1.ast == w0.ast,
        w1.visited@ == w0.visited@,
        w1.bracount == w0.bracount,
        w1.stack@.len() == 0,
        w0.stack@.len() > 0 ==> !(w0.stack@.last() is Exit) && !(w0.stack@.last() is Enter) && !(w0.stack@.last() is Branch),
    ensures
        gbuild_at(w1, b, b0, c),
        c == b0.ast.nodes@.len(),
        b.nodes@.len() == c,
        b.ir_of@[b0.ast.root.spec_index() as int] == Some(NodeId::spec_new((c - 1) as usize)),
        b.ast == b0.ast,
        b.ir_of@.len() == b0.ast.nodes@.len(),
{
    reveal(gbuild_at);
    reveal(Builder::same_but_off);
    assert(w1.stack@ =~= w0.stack@);
    let r = b0.ast.root.spec_index() as int;
    assert(b.ir_of@[r] == Some(NodeId::spec_new(r as usize)));
}

/// The IR of a finished build of a pattern of alternatives and groups is
/// such a pattern of the AST's elements, node for node.
#[verifier::spinoff_prover]
proof fn lemma_gbuild_ir<'a, 'p>(w: Walker<'a>, b: Builder<'a, 'p>, b0: Builder<'a, 'p>, c: int, ir: &Ir)
    requires
        crate::subset::ast_is_gseq(b0.ast),
        gnumbered(b0.ast, b0.groups@, b0.captures),
        ir.captures == b.captures,
        gbuild_at(w, b, b0, c),
        c == b0.ast.nodes@.len(),
        ir.nodes@ == b.nodes@,
        ir.root == NodeId::spec_new((c - 1) as usize),
    ensures
        crate::subset::ir_is_cgseq(ir),
        crate::subset::ir_cgtoks(ir) == crate::subset::ast_gtoks(b0.ast),
        crate::subset::ir_numbered(ir),
        ir.nodes@.len() == b0.ast.nodes@.len(),
        forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] crate::subset::glowered(b0.ast.nodes@, ir.nodes@, k),
        crate::subset::gshapes(b.class_shapes@),
        crate::subset::shapes_ok(b.nodes@, b.class_shapes@),
        b0.same_but_off(&b),
{
    reveal(gbuild_at);
    let a = b0.ast;
    let r = a.root.spec_index() as int;
    NodeId::lemma_index(ir.root, (c - 1) as usize);
    assert(b.captures == b0.captures) by {
        reveal(Builder::same_but_off);
    }
    assert(a.nodes@.len() == a.nodes.len());
    crate::subset::lemma_glowered(a.nodes@, ir.nodes@, r, 0, 2);
    let cs = crate::subset::gcaps(a.nodes@, r, 2);
    crate::subset::lemma_gcaps_in(a.nodes@, r, 0, 2);
    let g = crate::subset::gnum(ir.nodes@, cs);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] g[i] == (i + 1) as u32 by {
        assert(crate::subset::acap(a.nodes@[cs[i]]));
        assert(crate::subset::igroup(b.nodes@[cs[i]].kind) == b0.groups@[cs[i]]);
        assert(b0.groups@[cs[i]] == (i + 1) as u32);
    }
    assert(g =~= Seq::new(ir.captures as nat, |i: int| (i + 1) as u32));
}

impl<'a, 'p> Builder<'a, 'p> {
    /// A fresh builder about to walk a sequence of pieces with a fresh
    /// walker, in the 8-bit library.
    spec fn run_start(&self, w: Walker) -> bool {
        &&& crate::subset::ast_is_rseq(self.ast)
        &&& self.fresh()
        &&& self.classes.width == Width::W8
        &&& crate::subset::case_tables(self.ast, self.classes.tables.block())
        &&& crate::subset::pre_text(self.ast, self.pattern@)
        &&& w.ast == self.ast
        &&& w.stack@ == seq![Work::Enter { id: self.ast.root, reset: false }]
    }

    /// A fresh builder about to walk a pattern of alternatives and groups
    /// with a fresh walker, in the 8-bit library, with the root's running
    /// offset alone.
    spec fn grun_start(&self, w: Walker) -> bool {
        &&& crate::subset::ast_is_gseq(self.ast)
        &&& self.fresh()
        &&& self.classes.width == Width::W8
        &&& crate::subset::case_tables(self.ast, self.classes.tables.block())
        &&& self.offsets@.len() == 1
        &&& w.ast == self.ast
        &&& gfresh(w)
        &&& w.bracount == 0
        &&& crate::subset::gcaps_ok(self.ast, MAX_GROUP_NUMBER as int)
        &&& gnumbered(self.ast, self.groups@, self.captures)
        &&& self.names.spec_entries().len() == 0
    }

    /// Every field of `b` but the arena, `ir_of`, the class shapes and
    /// the running offsets is `self`'s.
    #[verifier::opaque]
    spec fn same_but_off(&self, b: &Self) -> bool {
        *b == Builder {
            nodes: b.nodes,
            ir_of: b.ir_of,
            node_shape: b.node_shape,
            class_shapes: b.class_shapes,
            offsets: b.offsets,
            ..*self
        }
    }

    /// A builder that has built nothing yet.
    spec fn fresh(&self) -> bool {
        &&& self.nodes@.len() == 0
        &&& self.ir_of@.len() == self.ast.nodes@.len()
        &&& forall|a: int| 0 <= a < self.ir_of@.len() ==> #[trigger] self.ir_of@[a] is None
        &&& self.compile_error is None
        &&& self.branch_error is None
        &&& self.node_error is None
        &&& self.node_shape is None
        &&& self.class_shapes@.len() == 0
        &&& !self.facts.has_lookbehind
        &&& !self.facts.has_cr_or_lf && self.facts.max_backref == 0 && !self.facts.has_code_unit
        &&& !self.facts.has_recursion && !self.facts.not_empty && !self.facts.not_empty_at_start && !self.facts.has_then
        &&& !self.facts.no_jit
    }

    /// Every field of `b` but the arena and `ir_of` is `self`'s.
    #[verifier::opaque]
    spec fn same_rest(&self, b: &Self) -> bool {
        *b == Builder { nodes: b.nodes, ir_of: b.ir_of, ..*self }
    }

    /// Every field of `b` but the arena, `ir_of` and the class shapes is
    /// `self`'s.
    #[verifier::opaque]
    spec fn same_but_shapes(&self, b: &Self) -> bool {
        *b == Builder { nodes: b.nodes, ir_of: b.ir_of, node_shape: b.node_shape, class_shapes: b.class_shapes, ..*self }
    }

    /// The class shapes once the node being built, the arena's next, is
    /// added: its shape, if it has one, recorded.
    spec fn shapes_after(&self) -> Seq<(NodeId, ClassShape)> {
        match self.node_shape {
            Some(s) => self.class_shapes@.push((NodeId::spec_new(self.nodes@.len() as usize), s)),
            None => self.class_shapes@,
        }
    }

    /// `b` is `self` with one node of kind `kind` added for AST node `id`
    /// (`node`), with its span and options, and its shape recorded.
    #[verifier::opaque]
    spec fn pushed(&self, b: &Self, id: ast::NodeId, node: &ast::Node, kind: NodeKind) -> bool {
        &&& self.same_but_shapes(b)
        &&& b.node_shape is None
        &&& b.class_shapes@ == self.shapes_after()
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& b.nodes@.last().kind == kind
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
    }

    /// `b` is `self` with one item node of `node`'s token added for AST
    /// node `id`, with its span and options, a class as a sequence's class
    /// set, and a two-character class's shape recorded, keeping the
    /// shapes as [`crate::subset::shapes_ok`] says.
    #[verifier::opaque]
    spec fn pushed_tok(&self, b: &Self, id: ast::NodeId, node: &ast::Node) -> bool {
        &&& self.same_but_shapes(b)
        &&& b.node_shape is None
        &&& shapes_grow(self.class_shapes@, b.class_shapes@)
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& crate::subset::ir_item(&b.nodes@.last().kind)
        &&& crate::subset::item_tok(b.nodes@.last()) == crate::subset::ast_item_tok(node)
        &&& (b.nodes@.last().kind matches NodeKind::Class(s) ==> crate::subset::ascii_set(&*s))
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
        &&& crate::subset::shapes_ok(self.nodes@, self.class_shapes@) && self.nodes@.len() <= usize::MAX ==> crate::subset::shapes_ok(
            b.nodes@,
            b.class_shapes@,
        )
    }

    /// `b` is `self` with `[^c]`'s class added for AST node `id` (`node`),
    /// with its span and options, and `[^c]`'s shape recorded.
    #[verifier::opaque]
    spec fn pushed_not(&self, b: &Self, id: ast::NodeId, node: &ast::Node) -> bool {
        &&& self.same_but_shapes(b)
        &&& b.node_shape is None
        &&& b.class_shapes@ == self.class_shapes@.push(
            (
                NodeId::spec_new(self.nodes@.len() as usize),
                ClassShape::Literals { first: crate::subset::not_char(&b.nodes@.last()), second: None },
            ),
        )
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& crate::subset::ir_not(&b.nodes@.last())
        &&& node.kind matches ast::NodeKind::Class(c) && crate::subset::not_char(&b.nodes@.last()) == crate::subset::item_char(c.items@[0])
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
    }

    /// The literal `node` lowers here with the default tables if it is
    /// written caselessly.
    spec fn lit_ready(&self, node: &ast::Node) -> bool {
        node.options.compile & opt::CASELESS != 0 ==> self.classes.tables.block() is None
    }

    /// AST node `id` is lowered.
    spec fn has_lowered(&self, id: ast::NodeId) -> bool {
        id.spec_index() < self.ir_of@.len() && self.ir_of@[id.spec_index() as int] is Some
    }

    /// AST node `id` is an option setting, which lowers to no node.
    spec fn is_setting(&self, id: ast::NodeId) -> bool {
        &&& !self.has_lowered(id)
        &&& id.spec_index() < self.ast.nodes@.len()
        &&& self.ast.nodes@[id.spec_index() as int].kind is SetOptions
    }

    /// The items of a `Concat` of a sequence are ready to lower: two or
    /// more, each lowered, but the first may be an option setting.
    spec fn concat_ready(&self, items: Seq<ast::NodeId>) -> bool {
        &&& items.len() >= 2
        &&& forall|k: int| 1 <= k < items.len() ==> self.has_lowered(#[trigger] items[k])
        &&& self.has_lowered(items[0]) || self.is_setting(items[0])
    }

    /// The items of a `Concat` ([`concat_ready`](Self::concat_ready)) that
    /// lower to a node: all but a first that is an option setting.
    spec fn lowered_items(&self, items: Seq<ast::NodeId>) -> Seq<ast::NodeId> {
        if self.has_lowered(items[0]) {
            items
        } else {
            items.drop_first()
        }
    }

    /// The class item `node`, AST node `id`, lowers here as a class of its
    /// characters: in the 8-bit library, from the AST's own node.
    spec fn class_ready(&self, id: ast::NodeId, node: &ast::Node) -> bool {
        &&& self.classes.width == Width::W8
        &&& id.spec_index() < self.ast.nodes@.len()
        &&& self.ast.nodes@[id.spec_index() as int] == *node
    }

    /// The repeat `node` lowers here as a repeat of its child's IR node:
    /// the child, an item or a group, is lowered.
    spec fn rep_ready(&self, node: &ast::Node) -> bool {
        node.kind matches ast::NodeKind::Repeat(r) && r.child.spec_index() < self.ast.nodes@.len() && self.has_lowered(r.child)
            && (crate::subset::ast_item(&self.ast.nodes@[r.child.spec_index() as int]) || crate::subset::ast_dig(
            &self.ast.nodes@[r.child.spec_index() as int],
        ) || crate::subset::ast_not(&self.ast.nodes@[r.child.spec_index() as int]) || self.ast.nodes@[
            r.child.spec_index() as int].kind is Group)
    }

    /// The `\d` `node` lowers here to `\d`'s class
    /// ([`crate::subset::ir_dig`]): with the default tables, in the 8-bit
    /// library, no class being built.
    spec fn dig_ready(&self, node: &ast::Node) -> bool {
        &&& crate::subset::ast_dig(node)
        &&& self.classes.width == Width::W8
        &&& self.classes.tables.block() is None
        &&& self.node_shape is None
    }

    /// `b` is `self` with `\d`'s class added for AST node `id` (`node`),
    /// with its span and options, and `\d`'s shape recorded.
    #[verifier::opaque]
    spec fn pushed_dig(&self, b: &Self, id: ast::NodeId, node: &ast::Node) -> bool {
        &&& *b == Builder { nodes: b.nodes, ir_of: b.ir_of, class_shapes: b.class_shapes, ..*self }
        &&& b.class_shapes@ == self.class_shapes@.push(
            (NodeId::spec_new(self.nodes@.len() as usize), ClassShape::Type(CharType::Digit)),
        )
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& crate::subset::ir_dig(&b.nodes@.last())
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
    }

    /// The IR node kind a repeat `node` ([`rep_ready`](Self::rep_ready))
    /// lowers to: a repeat of its child's IR node, with its counts and its
    /// greed, `UNGREEDY` applied.
    spec fn rep_kind(&self, node: &ast::Node) -> NodeKind {
        match node.kind {
            ast::NodeKind::Repeat(r) => NodeKind::Repeat(Repeat {
                child: self.ir_of@[r.child.spec_index() as int]->Some_0,
                min: r.min,
                max: r.max,
                greed: crate::subset::rep_greed(r.greed, node.options.compile),
            }),
            _ => NodeKind::Empty,
        }
    }

    /// `b` is `self` with a `Concat` of the IR nodes of `items` added for
    /// AST node `id` (`node`), with its span and options.
    #[verifier::opaque]
    spec fn pushed_concat(&self, b: &Self, id: ast::NodeId, node: &ast::Node, items: Seq<ast::NodeId>) -> bool {
        &&& self.same_but_shapes(b)
        &&& b.node_shape is None
        &&& b.class_shapes@ == self.class_shapes@
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& b.nodes@.last().kind matches NodeKind::Concat(out) && out@.len() == items.len() && forall|k: int|
            0 <= k < items.len() ==> #[trigger] out@[k] == self.ir_of@[items[k].spec_index() as int]->Some_0
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
    }

    /// What [`exit_kind`](Self::exit_kind) gives for node `node` (AST node
    /// `id`) of a sequence of pieces or of a pattern of alternatives and
    /// groups, leaving `self` as `b`; silent about other nodes.
    #[verifier::opaque]
    spec fn lowered_kind(&self, b: &Self, id: ast::NodeId, node: &ast::Node, k: Option<NodeKind>) -> bool {
        match &node.kind {
            ast::NodeKind::Literal(c) => crate::subset::ast_item(node) && self.lit_ready(node) ==> (k matches Some(kk)
                && crate::subset::lit_lowered(kk, *c, node.options.compile)) && *b == *self,
            ast::NodeKind::Dot => k == Some(crate::subset::dot_kind(node.options.compile)) && *b == *self,
            ast::NodeKind::Class(c) => {
                &&& crate::subset::ast_item(node) && self.class_ready(id, node) && self.node_shape is None ==> {
                    &&& k matches Some(kk) && crate::subset::ir_item(&kk) && crate::subset::tok_of(kk) == crate::subset::ast_item_tok(node)
                        && (kk matches NodeKind::Class(s) ==> crate::subset::ascii_set(&*s))
                    &&& self.shaped(b)
                    &&& b.node_shape == class::lit_shape(self.ast, id)
                }
                &&& crate::subset::ast_not(node) && self.class_ready(id, node) && self.node_shape is None ==> {
                    &&& k matches Some(NodeKind::Class(s)) && crate::subset::not_ranges(&*s) && s.ranges@[0].0
                        == crate::subset::item_char(c.items@[0])
                    &&& self.shaped(b)
                    &&& b.node_shape == class::lit_shape(self.ast, id)
                }
            },
            ast::NodeKind::Empty => k == Some(NodeKind::Empty) && *b == *self,
            ast::NodeKind::Concat(items) => self.concat_ready(items@) ==> {
                let li = self.lowered_items(items@);
                &&& li.len() >= 2 ==> *b == *self && (k matches Some(NodeKind::Concat(out)) && out@.len() == li.len() && forall|j: int|
                    0 <= j < li.len() ==> #[trigger] out@[j] == self.ir_of@[li[j].spec_index() as int]->Some_0)
                &&& li.len() < 2 ==> k is None && self.set_only(b, id, self.ir_of@[li[0].spec_index() as int]->Some_0)
            },
            ast::NodeKind::Repeat(_) => self.rep_ready(node) ==> k == Some(self.rep_kind(node)) && *b == *self,
            ast::NodeKind::SetOptions(_) => k is None && *b == *self,
            ast::NodeKind::Alternation(items) => self.alt_ready(items@) ==> *b == *self && (k matches Some(
                NodeKind::Alternation(out),
            ) && out@.len() == items@.len() && forall|j: int|
                0 <= j < items@.len() ==> #[trigger] out@[j] == self.ir_of@[items@[j].spec_index() as int]->Some_0),
            ast::NodeKind::Group(g) => (g.kind is NonCapture || g.kind is Capture) && self.has_lowered(g.child) ==> *b == *self && k == Some(
                self.grp_kind(id, g.kind is Capture, g.child),
            ),
            ast::NodeKind::CharType(_) => self.dig_ready(node) ==> {
                &&& k matches Some(NodeKind::Class(set)) && crate::subset::dig_ranges(&*set)
                &&& *b == Builder { node_shape: Some(ClassShape::Type(CharType::Digit)), ..*self }
            },
            ast::NodeKind::Assertion(_) => crate::subset::ast_anc(node) ==> k == Some(NodeKind::Assertion(crate::subset::ast_anc_of(*node)))
                && *b == *self,
            _ => true,
        }
    }

    /// The branches `items` of an `Alternation` are all lowered.
    spec fn alt_ready(&self, items: Seq<ast::NodeId>) -> bool {
        forall|k: int| 0 <= k < items.len() ==> self.has_lowered(#[trigger] items[k])
    }

    /// `b` is `self` with an `Alternation` of the IR nodes of `items` added
    /// for AST node `id` (`node`), with its span and options.
    #[verifier::opaque]
    spec fn pushed_alt(&self, b: &Self, id: ast::NodeId, node: &ast::Node, items: Seq<ast::NodeId>) -> bool {
        &&& self.same_but_shapes(b)
        &&& b.node_shape is None
        &&& b.class_shapes@ == self.class_shapes@
        &&& b.nodes@.len() == self.nodes@.len() + 1
        &&& b.nodes@.drop_last() == self.nodes@
        &&& b.nodes@.last().kind matches NodeKind::Alternation(out) && out@.len() == items.len() && forall|k: int|
            0 <= k < items.len() ==> #[trigger] out@[k] == self.ir_of@[items[k].spec_index() as int]->Some_0
        &&& b.nodes@.last().span == node.span && b.nodes@.last().options == node.options
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(self.nodes@.len() as usize)))
    }

    /// `b` is `self` with AST node `id` recorded as lowered to the existing
    /// node `i`, and nothing else changed.
    spec fn set_only(&self, b: &Self, id: ast::NodeId, i: NodeId) -> bool {
        &&& b.ir_of@ == self.ir_of@.update(id.spec_index() as int, Some(i))
        &&& b.nodes@ == self.nodes@
        &&& self.same_rest(b)
    }

    /// `b` is `self` but for the shape of the class being built, which is
    /// none, a two-character class's ([`crate::subset::pair_shape`]) or
    /// `[^c]`'s ([`crate::subset::not_shape`]).
    #[verifier::opaque]
    spec fn shaped(&self, b: &Self) -> bool {
        &&& *b == Builder { node_shape: b.node_shape, ..*self }
        &&& b.node_shape matches Some(s) ==> crate::subset::pair_shape(s) || crate::subset::not_shape(s)
    }

    /// What [`exit`](Self::exit) did for node `id` (`node`) of a sequence of
    /// pieces or of a pattern of alternatives and groups, from `self` to
    /// `b`; silent about other nodes.
    #[verifier::opaque]
    spec fn exited(&self, b: &Self, id: ast::NodeId, node: &ast::Node) -> bool {
        self.node_error is None && self.node_shape is None ==> match &node.kind {
            ast::NodeKind::Literal(_) => crate::subset::ast_item(node) && self.lit_ready(node) ==> self.pushed_tok(b, id, node),
            ast::NodeKind::Dot => self.pushed_tok(b, id, node),
            ast::NodeKind::Class(_) => {
                &&& crate::subset::ast_sitem(node) && self.class_ready(id, node) ==> self.pushed_tok(b, id, node)
                &&& crate::subset::ast_not(node) && self.class_ready(id, node) ==> self.pushed_not(b, id, node)
            },
            ast::NodeKind::Empty => self.pushed(b, id, node, NodeKind::Empty),
            ast::NodeKind::Concat(items) => self.concat_ready(items@) ==> {
                let li = self.lowered_items(items@);
                &&& li.len() >= 2 ==> self.pushed_concat(b, id, node, li)
                &&& li.len() < 2 ==> self.set_only(b, id, self.ir_of@[li[0].spec_index() as int]->Some_0)
            },
            ast::NodeKind::Repeat(_) => self.rep_ready(node) ==> self.pushed(b, id, node, self.rep_kind(node)),
            ast::NodeKind::SetOptions(_) => crate::subset::i_setting(self.pattern@, node.span.start as int) ==> *b == *self,
            ast::NodeKind::Alternation(items) => self.alt_ready(items@) ==> self.pushed_alt(b, id, node, items@),
            ast::NodeKind::Group(g) => (g.kind is NonCapture || g.kind is Capture) && self.has_lowered(g.child) ==> {
                &&& b.offsets@ == self.offsets@.drop_last()
                &&& (Builder { offsets: b.offsets, ..*self }).pushed(
                    b,
                    id,
                    node,
                    self.grp_kind(id, g.kind is Capture, g.child),
                )
            },
            ast::NodeKind::CharType(_) => self.dig_ready(node) ==> self.pushed_dig(b, id, node),
            ast::NodeKind::Assertion(_) => crate::subset::ast_anc(node) ==> self.pushed(
                b,
                id,
                node,
                NodeKind::Assertion(crate::subset::ast_anc_of(*node)),
            ),
            _ => true,
        }
    }

    /// Node `node` (AST node `id`) is one of a sequence's, or of a pattern
    /// of alternatives and groups, that [`exit`](Self::exit) can lower now:
    /// an item, an anchor, an empty node, a repeat of a lowered item, a
    /// `Concat` of two or more pieces or an `Alternation` of branches, all
    /// lowered, or a non-capturing group of a lowered body, its branch's
    /// running offset kept.
    spec fn run_node(&self, id: ast::NodeId, node: &ast::Node) -> bool {
        match &node.kind {
            ast::NodeKind::Group(g) => self.kind_ready(id, node) && self.offsets@.len() > 0,
            _ => self.kind_ready(id, node),
        }
    }

    /// What [`group`](Self::group) makes of a group of AST node `id`,
    /// capturing (`cap`) or not, its body `ch` lowered: a capturing group
    /// the numbering numbered, its `Capture`; any other a `Group`.
    spec fn grp_kind(&self, id: ast::NodeId, cap: bool, ch: ast::NodeId) -> NodeKind {
        let child = self.ir_of@[ch.spec_index() as int]->Some_0;
        if cap && id.spec_index() < self.groups@.len() && self.groups@[id.spec_index() as int] > 0 {
            NodeKind::Capture { group: self.groups@[id.spec_index() as int], child }
        } else {
            NodeKind::Group(child)
        }
    }

    /// Node `node` (AST node `id`) is one [`exit_kind`](Self::exit_kind)
    /// can lower now, as [`run_node`](Self::run_node) says but for a
    /// group's running offset.
    spec fn kind_ready(&self, id: ast::NodeId, node: &ast::Node) -> bool {
        match &node.kind {
            ast::NodeKind::Literal(_) => crate::subset::ast_item(node) && self.lit_ready(node),
            ast::NodeKind::Dot => crate::subset::ast_item(node),
            ast::NodeKind::Class(_) => (crate::subset::ast_item(node) || crate::subset::ast_not(node)) && self.class_ready(id, node)
                && self.node_shape is None,
            ast::NodeKind::Empty => true,
            ast::NodeKind::Concat(items) => self.concat_ready(items@),
            ast::NodeKind::Repeat(_) => self.rep_ready(node),
            ast::NodeKind::SetOptions(_) => crate::subset::i_setting(self.pattern@, node.span.start as int),
            ast::NodeKind::Alternation(items) => self.alt_ready(items@),
            ast::NodeKind::Group(g) => (g.kind is NonCapture || g.kind is Capture) && self.has_lowered(g.child),
            ast::NodeKind::CharType(_) => self.dig_ready(node),
            ast::NodeKind::Assertion(_) => crate::subset::ast_anc(node),
            _ => false,
        }
    }

    /// `b` has the AST, the pattern and the name table that PW6's work
    /// bound for `self` is stated in ([`bnode`]).
    spec fn keeps(&self, b: &Self) -> bool {
        &&& b.ast == self.ast
        &&& b.pattern == self.pattern
        &&& b.names == self.names
    }

    /// `m` states the work bound in this builder's pattern and name
    /// table.
    spec fn metered(&self, m: Meter) -> bool {
        &&& m.p == self.pattern@.len()
        &&& m.e == self.names.spec_entries().len()
    }

    /// The arena so far is well formed: every node's children come
    /// before it, every class set is normalized (`sets_wf`, #2335), and
    /// every AST node's IR node exists; and the class cache is.
    spec fn ok(&self) -> bool {
        &&& self.classes.wf()
        &&& forall|k: int|
            #![trigger self.nodes@[k]]
            0 <= k < self.nodes@.len() ==> super::children_below(&self.nodes@[k].kind, k)
        &&& super::sets_wf(self.nodes@)
        &&& forall|a: int|
            #![trigger self.ir_of@[a]]
            0 <= a < self.ir_of@.len() ==> (self.ir_of@[a] matches Some(i) ==> i.spec_index() < self.nodes@.len())
        &&& forall|j: int|
            #![trigger self.pending@[j]]
            0 <= j < self.pending@.len() ==> !(self.pending@[j] matches Pending::Cond(PendingCond::Ready(Condition::Assertion { .. })))
    }

    fn new(
        ast: &'a Ast,
        opts: &LowerOptions<'p>,
        numbering: Numbering,
        tables: Tables<'p>,
    ) -> (r: Result<Builder<'a, 'p>, ParseError>)
        ensures
            r matches Ok(b) ==> b.ok(),
            r matches Ok(b) ==> b.fresh() && b.ast == ast && b.opts == *opts && b.pattern == opts.pattern && b.classes.width == opts.width && b.classes.tables == tables && b.captures == numbering.captures
                && b.names == numbering.names && b.offsets@.len() == 1 && b.groups@ == numbering.groups@,
            crate::subset::heap_only(r),
    {
        let mut offsets = Vec::new();
        try_push(&mut offsets, 0, 0)?;
        // Each AST node becomes at most one IR node, plus the root's empty
        // node; `[[:<:]]` and `[[:>:]]` add a few more.
        let mut nodes = Vec::new();
        if nodes.try_reserve(ast.nodes.len().saturating_add(1)).is_err() {
            return Err(heap_failed());
        }
        Ok(Builder {
            ast,
            pattern: opts.pattern,
            opts: *opts,
            groups: numbering.groups,
            names: numbering.names,
            captures: numbering.captures,
            nodes,
            ir_of: try_filled(ast.nodes.len(), None)?,
            pending: Vec::new(),
            facts: Facts {
                dupnames: numbering.dupnames,
                ..Facts::none()
            },
            classes: class::Cache::new(tables, opts.width),
            offsets,
            small_refs: [None; 10],
            compile_error: None,
            branch_error: None,
            bad_refs: Vec::new(),
            empty_classes: Vec::new(),
            assert_depth: 0,
            node_error: None,
            node_shape: None,
            class_shapes: Vec::new(),
        })
    }

    // In a z3 instance of its own: PW6's potential beside the walk's
    // proofs.
    #[verifier::spinoff_prover]
    fn build(self, walker: &mut Walker<'a>, Tracked(m): Tracked<&mut Meter>) -> (r: Result<Built, ParseError>)
        requires
            self.ok(),
            self.ast == old(walker).ast,
            self.metered(*old(m)),
        ensures
            final(m).p == old(m).p && final(m).e == old(m).e,
            // PW6: the walk's potential, its last round, and the start
            // items.
            final(m).n <= old(m).n + wpot(*old(walker), old(m).p, old(m).e) + 1 + self.ast.start_items@.len(),
            r matches Ok(b) ==> b.ir.wf() && super::sets_wf(b.ir.nodes@),
            // The forest shape, from a fresh walk and builder.
            wfresh(*old(walker)) && self.fresh() && self.ast == old(walker).ast ==> (r matches Ok(bt) ==> super::tree(bt.ir.nodes@)),
            final(walker).ast == old(walker).ast,
            r matches Ok(bt) ==> (self.run_start(*old(walker)) ==> {
                &&& crate::subset::ir_is_rseq(&bt.ir)
                &&& crate::subset::ir_rseq_toks(&bt.ir) == crate::subset::ast_rseq_toks(self.ast)
                &&& bt.ir.nodes@.len() + crate::subset::ast_pre(self.ast) <= self.ast.nodes@.len() || bt.ir.nodes@.len() == 1
                &&& forall|k: int| 0 <= k < bt.ir.nodes@.len() ==> (#[trigger] bt.ir.nodes@[k]).options == self.ast.nodes@[crate::subset::ir_src(self.ast, k)].options
                &&& forall|k: int| 0 <= k < bt.ir.nodes@.len() ==> ((#[trigger] bt.ir.nodes@[k]).kind is Repeat) == (self.ast.nodes@[crate::subset::ir_src(self.ast, k)].kind is Repeat)
                &&& forall|k: int| 0 <= k < bt.ir.nodes@.len() && (#[trigger] bt.ir.nodes@[k]).kind is Class ==> self.ast.nodes@[crate::subset::ir_src(self.ast, k)].kind is Class
                &&& bt.ir.captures == self.captures
                &&& bt.ir.names == self.names
                &&& bt.ir.options == self.ast.options
                &&& bt.ir.newline == self.opts.newline
                &&& bt.ir.bsr == self.opts.bsr
                &&& bt.ir.facts == self.facts
                &&& crate::subset::pair_shapes(bt.ir.class_shapes@)
                &&& crate::subset::shapes_ok(bt.ir.nodes@, bt.ir.class_shapes@)
                &&& bt.ir.limits.heap is None && bt.ir.limits.match_limit is None && bt.ir.limits.depth is None
                &&& bt.compile_error is None
                &&& bt.branch_error is None
            }),
            r matches Ok(bt) ==> (self.grun_start(*old(walker)) ==> {
                &&& crate::subset::ir_is_cgseq(&bt.ir)
                &&& crate::subset::ir_cgtoks(&bt.ir) == crate::subset::ast_gtoks(self.ast)
                &&& crate::subset::ir_numbered(&bt.ir)
                &&& bt.ir.nodes@.len() == self.ast.nodes@.len()
                &&& forall|k: int| 0 <= k < bt.ir.nodes@.len() ==> #[trigger] crate::subset::glowered(self.ast.nodes@, bt.ir.nodes@, k)
                &&& bt.ir.captures == self.captures
                &&& bt.ir.names == self.names
                &&& bt.ir.options == self.ast.options
                &&& bt.ir.newline == self.opts.newline
                &&& bt.ir.bsr == self.opts.bsr
                &&& bt.ir.facts == self.facts
                &&& crate::subset::gshapes(bt.ir.class_shapes@)
                &&& crate::subset::shapes_ok(bt.ir.nodes@, bt.ir.class_shapes@)
                &&& bt.ir.limits.heap is None && bt.ir.limits.match_limit is None && bt.ir.limits.depth is None
                &&& bt.compile_error is None
                &&& bt.branch_error is None
            }),
            final(walker).visited@.len() == old(walker).visited@.len(),
            self.run_start(*old(walker)) && run_walk(*old(walker)) ==> crate::subset::heap_only(r),
            self.grun_start(*old(walker)) ==> crate::subset::heap_only(r),
    {
        let ghost b0 = self;
        let ghost running = self.run_start(*walker);
        let ghost safe = running && run_walk(*walker);
        let ghost grunning = self.grun_start(*walker);
        proof {
            reveal(Builder::same_rest);
            reveal(Builder::same_but_shapes);
            if running {
                lemma_run_items(b0.ast);
            }
            if grunning {
                lemma_gbuild_start(*walker, b0);
            }
        }
        let mut b = self;
        let ghost mut t: int = 0;
        let ghost mut ph: int = 0;
        let ghost mut c: int = 0;
        // The forest shape: the walk's history (`tinv`).
        let ghost tr = wfresh(*walker) && b0.fresh() && b0.ast == walker.ast;
        let ghost mut ent: Map<int, (int, int)> = Map::empty();
        let ghost mut ex: Set<int> = Set::empty();
        proof {
            if tr {
                lemma_tinv_init(*walker, b0);
            }
        }
        // PW6: every round and every event's work is paid from the walk's
        // potential (`wpot`).
        let ghost p = m.p;
        let ghost e = m.e;
        let ghost base = m.n + wpot(*walker, p, e);
        loop
            invariant_except_break
                m.n + wpot(*walker, p, e) <= base,
                tr ==> tinv(*walker, b, ent, ex),
            invariant
                tr == (wfresh(*old(walker)) && b0.fresh() && b0.ast == old(walker).ast),
                tr ==> super::tree(b.nodes@),
                b.ok(),
                walker.ast == old(walker).ast,
                walker.visited@.len() == old(walker).visited@.len(),
                running == b0.run_start(*old(walker)),
                running ==> build_at(*walker, b, b0, t, ph),
                running ==> no_groups(b0.ast),
                safe == (running && run_walk(*old(walker))),
                safe == (self.run_start(*old(walker)) && run_walk(*old(walker))),
                safe ==> run_walk(*walker),
                grunning == b0.grun_start(*old(walker)),
                grunning == self.grun_start(*old(walker)),
                grunning ==> gbuild_at(*walker, b, b0, c),
                b0 == self,
                b0.keeps(&b),
                m.p == p && m.e == e && p == old(m).p && e == old(m).e,
                b0.ast == old(walker).ast && b0.metered(*old(m)),
                base == old(m).n + wpot(*old(walker), p, e),
            ensures
                tr ==> super::tree(b.nodes@),
                b.ok(),
                walker.ast == old(walker).ast,
                walker.visited@.len() == old(walker).visited@.len(),
                running ==> build_at(*walker, b, b0, t, ph) && walker.stack@.len() == 0 && ph == 6,
                grunning ==> gbuild_at(*walker, b, b0, c) && c == b0.ast.nodes@.len() && b.nodes@.len() == c
                    && b.ir_of@[b0.ast.root.spec_index() as int] == Some(NodeId::spec_new((c - 1) as usize))
                    && b.ast == b0.ast && b.ir_of@.len() == b0.ast.nodes@.len(),
                b0.keeps(&b),
                m.p == p && m.e == e,
                m.n <= base + 1,
            decreases unvisited(walker.visited@), walker.stack@.len(),
        {
            let ghost w0 = *walker;
            let ghost bb = b;
            proof {
                if tr {
                    lemma_tinv_facts(w0, b, ent, ex);
                    lemma_skip_resets(w0.stack@);
                }
                if safe && w0.stack@.len() > 0 {
                    lemma_run_next_ok(w0);
                    if w0.stack@.last() is Exit {
                        lemma_build_exit_ok(w0, b, b0, t, ph);
                    }
                }
                if grunning && w0.stack@.len() > 0 {
                    lemma_gbuild_next_ok(w0, b, b0, c);
                }
            }
            let ghost n_top = m.n;
            proof {
                // This round, charged before the call that may fail.
                m.n = m.n + 1;
            }
            let ev = match walker.next(Tracked(m)) {
                Ok(ev) => ev,
                Err(err) => {
                    proof {
                        // The failed round is counted, within the walk's
                        // last slot.
                        assert(m.n >= n_top + 1 && m.n <= base + 1);
                    }
                    return Err(err);
                },
            };
            let ghost w1 = *walker;
            proof {
                if safe && w0.stack@.len() > 0 {
                    lemma_run_walk_step(w0, w1);
                }
            }
            let Some(event) = ev else {
                proof {
                    if running {
                        assert(w0.stack@.len() > 0 ==> !(w0.stack@.last() is Exit) && !(w0.stack@.last() is Enter));
                        lemma_build_none(w0, b, b0, t, ph);
                        assert(w1.stack@ =~= w0.stack@);
                    }
                    if grunning {
                        lemma_gbuild_end(w0, w1, b, b0, c);
                    }
                }
                break;
            };
            match event {
                Event::Enter(_, node) => b.enter(node, walker.bracount, Tracked(m))?,
                Event::Exit(id, node) => {
                    proof {
                        if tr {
                            lemma_tinv_avail(w0, b, ent, ex, id);
                        }
                    }
                    b.exit(id, node, walker.bracount, Tracked(m))?
                },
                Event::Branch => b.set_offset(0),
            }
            proof {
                if tr {
                    let l = skip_resets(w0.stack@);
                    match w0.stack@[l - 1] {
                        Work::Exit(id) => {
                            lemma_tinv_exit(w0, w1, bb, b, ent, ex, id);
                            ex = ex.insert(id.spec_index() as int);
                        },
                        Work::Enter { id, .. } => {
                            ent = lemma_tinv_enter(w0, w1, bb, b, ent, ex, id);
                        },
                        _ => {
                            lemma_tinv_pop(w0, w1, bb, b, ent, ex);
                        },
                    }
                    lemma_tinv_facts(*walker, b, ent, ex);
                }
            }
            proof {
                if running {
                    if w0.stack@.last() is Exit {
                        let nt = lemma_build_exit(w0, w1, bb, b, b0, t, ph);
                        t = nt.0;
                        ph = nt.1;
                    } else {
                        let nt = lemma_build_enter(w0, w1, bb, b, b0, t, ph);
                        t = nt.0;
                        ph = nt.1;
                    }
                }
                if grunning {
                    if w0.stack@.last() is Exit {
                        lemma_gbuild_exit(w0, w1, bb, b, b0, c);
                        c = c + 1;
                    } else {
                        lemma_gbuild_enter(w0, w1, bb, b, b0, c);
                    }
                }
            }
        }
        let ghost bl = b;
        proof {
            if grunning {
                NodeId::lemma_index(NodeId::spec_new((c - 1) as usize), (c - 1) as usize);
            }
            if running {
                let r = b0.ast.root.spec_index() as int;
                let j = b.nodes@.len() as int;
                lemma_built_len(b0.ast);
                if j > 0 {
                    assert(b.ir_of@[r] == Some(NodeId::spec_new((j - 1) as usize)));
                    NodeId::lemma_index(NodeId::spec_new((j - 1) as usize), (j - 1) as usize);
                } else {
                    assert(b.ir_of@[r] is None);
                }
            }
        }
        let root_node = b.ast.get(b.ast.root).ok_or_else(internal)?;
        let root = match b.ir_of.get(b.ast.root.index()) {
            Some(Some(id)) => *id,
            _ => b.add(NodeKind::Empty, root_node)?,
        };
        proof {
            // `start_items`'s loop, a round per start item.
            m.n = m.n + b.ast.start_items@.len();
        }
        let (newline, bsr, limits) = b.start_items();
        proof {
            if tr && b.nodes@.len() > bl.nodes@.len() {
                super::lemma_grow_push(bl.nodes@, b.nodes@.last());
                assert(b.nodes@ =~= bl.nodes@.push(b.nodes@.last()));
                super::lemma_grow(bl.nodes@, b.nodes@);
            }
        }
        // The root is lowered last: its exit is the walk's last event.
        if root.index().checked_add(1) != Some(b.nodes.len()) {
            return Err(internal());
        }
        let ir = Ir {
            nodes: b.nodes,
            root,
            options: b.ast.options,
            captures: b.captures,
            names: b.names,
            newline,
            bsr,
            limits,
            facts: b.facts,
            class_shapes: b.class_shapes,
        };
        proof {
            reveal(Builder::same_rest);
            reveal(Builder::same_but_shapes);
            if running {
                if bl.nodes@.len() == 0 {
                    assert(ir.nodes@ =~= bl.nodes@.push(ir.nodes@.last()));
                    lemma_shapes_plain(bl.nodes@, bl.class_shapes@, ir.nodes@.last());
                    let rn = b0.ast.nodes@[b0.ast.root.spec_index() as int];
                    assert(ir.nodes@ =~= seq![Node { kind: NodeKind::Empty, span: rn.span, options: rn.options }]);
                }
                lemma_build_done(*walker, bl, b0, t, ph, &ir);
            }
            if grunning {
                reveal(Builder::same_but_off);
                lemma_gbuild_ir(*walker, bl, b0, c, &ir);
            }
        }
        Ok(Built {
            ir,
            compile_error: b.compile_error,
            branch_error: b.branch_error,
            bad_refs: b.bad_refs,
            empty_classes: b.empty_classes,
        })
    }

    /// The pattern-level facts from the start-of-pattern items: the last
    /// item of each kind wins, as upstream.
    fn start_items(&mut self) -> (r: (u32, u32, Limits))
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            final(self).nodes@ == old(self).nodes@,
            old(self).keeps(&*final(self)),
            old(self).ast.start_items@.len() == 0 ==> r.0 == old(self).opts.newline && r.1 == old(self).opts.bsr
                && r.2.heap is None && r.2.match_limit is None && r.2.depth is None
                && *final(self) == *old(self),
    {
        let mut newline = self.opts.newline;
        let mut bsr = self.opts.bsr;
        let mut limits = Limits::none();
        if self.ast.start_items.is_empty() {
            return (newline, bsr, limits);
        }
        for item in &self.ast.start_items
            invariant
                self.nodes@ == old(self).nodes@,
                self.ok(),
                self.nodes@.len() >= old(self).nodes@.len(),
                old(self).keeps(&*self),
        {
            match item.kind {
                StartItemKind::Newline(v) => {
                    newline = v;
                    self.facts.newline_set = true;
                }
                StartItemKind::Bsr(v) => {
                    bsr = v;
                    self.facts.bsr_set = true;
                }
                StartItemKind::LimitHeap(v) => limits.heap = Some(v),
                StartItemKind::LimitMatch(v) => limits.match_limit = Some(v),
                StartItemKind::LimitDepth(v) => limits.depth = Some(v),
                StartItemKind::NotEmpty => self.facts.not_empty = true,
                StartItemKind::NotEmptyAtStart => self.facts.not_empty_at_start = true,
                StartItemKind::NoJit => self.facts.no_jit = true,
                // The parser puts these in the pattern options.
                StartItemKind::Utf
                | StartItemKind::Ucp
                | StartItemKind::NoAutoPossess
                | StartItemKind::NoDotstarAnchor
                | StartItemKind::NoStartOpt
                | StartItemKind::CaselessRestrict
                | StartItemKind::TurkishCasing => {}
            }
        }
        (newline, bsr, limits)
    }

    // ---- Helpers ----

    fn error(&self, code: i32, offset: usize) -> ParseError {
        ParseError {
            code,
            offset: offset.min(self.pattern.len()),
        }
    }

    /// `[n]` for a back reference, or, when the allocation fails, an
    /// empty list with `ERROR_HEAP_FAILED` deferred ([`Self::defer`]).
    fn group_copy(&mut self, n: u32) -> (r: Box<[u32]>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            r@.len() <= 1,
    {
        match one_group(n) {
            Some(g) => g,
            None => {
                self.defer(codes::ERROR_HEAP_FAILED, 0);
                // An empty vector has no buffer, so boxing it allocates
                // nothing.
                crate::parse::into_boxed(Vec::new())
            },
        }
    }

    /// A copy of a verb's name ([`Self::group_copy`]'s rule: `None` with
    /// the error deferred).
    fn verb_name_copy(&mut self, name: &Option<Box<[u32]>>) -> (r: Option<Box<[u32]>>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        match verb_name_copy(name) {
            Some(n) => n,
            None => {
                self.defer(codes::ERROR_HEAP_FAILED, 0);
                None
            },
        }
    }

    /// A copy of a callout's argument ([`Self::group_copy`]'s rule: an
    /// automatic callout's with the error deferred).
    fn callout_kind_copy(&mut self, k: &ast::CalloutKind) -> (r: ast::CalloutKind)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        match callout_kind_copy(k) {
            Some(k) => k,
            None => {
                self.defer(codes::ERROR_HEAP_FAILED, 0);
                ast::CalloutKind::Auto
            },
        }
    }

    /// Records a compile-phase error (module documentation) and returns
    /// it.
    fn defer(&mut self, code: i32, offset: usize) -> ParseError
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        let e = self.error(code, offset);
        if code == codes::ERROR_HEAP_FAILED {
            // A failed allocation ends upstream's compile at once, so it
            // wins over any error deferred before it.
            self.compile_error = Some(e);
        } else {
            self.compile_error.get_or_insert(e);
        }
        e
    }

    /// Records an error of upstream's real compile pass.
    fn defer_branch_error(&mut self, code: i32, offset: usize)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        let e = self.error(code, offset);
        self.branch_error.get_or_insert(e);
    }

    /// Sets the running offset of the branch being built.
    fn set_offset(&mut self, offset: usize)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            *final(self) == (Builder { offsets: final(self).offsets, ..*old(self) }),
            final(self).offsets@.len() == old(self).offsets@.len(),
    {
        if let Some(top) = self.offsets.last_mut() {
            *top = offset;
        }
    }

    /// Adds a node with `from`'s span and options.
    fn add(&mut self, kind: NodeKind, from: &ast::Node) -> (r: Result<NodeId, ParseError>)
        requires
            old(self).ok(),
            super::children_below(&kind, old(self).nodes@.len() as int),
            super::kind_sets_wf(&kind),
        ensures
            r matches Ok(i) ==> i == NodeId::spec_new(old(self).nodes@.len() as usize)
                && final(self).nodes@ == old(self).nodes@.push(Node { kind, span: from.span, options: from.options })
                && old(self).same_rest(&*final(self)),
            r matches Ok(id) ==> id.spec_index() == old(self).nodes@.len() && final(self).nodes@.len() == old(self).nodes@.len() + 1,
            r is Err ==> final(self).nodes@ == old(self).nodes@,
            final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            crate::subset::heap_only(r),
    {
        proof {
            reveal(Builder::same_rest);
        }
        self.add_span(kind, from.span, from.options)
    }

    fn add_span(
        &mut self,
        kind: NodeKind,
        span: Span,
        options: OptionBits,
    ) -> (r: Result<NodeId, ParseError>)
        requires
            old(self).ok(),
            super::children_below(&kind, old(self).nodes@.len() as int),
            super::kind_sets_wf(&kind),
        ensures
            r matches Ok(i) ==> i == NodeId::spec_new(old(self).nodes@.len() as usize)
                && final(self).nodes@ == old(self).nodes@.push(Node { kind, span, options })
                && old(self).same_rest(&*final(self)),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            r matches Ok(id) ==> id.spec_index() == old(self).nodes@.len() && final(self).nodes@.len() == old(self).nodes@.len() + 1,
            r is Err ==> final(self).nodes@ == old(self).nodes@,
            final(self).ir_of@ == old(self).ir_of@,
            crate::subset::heap_only(r),
    {
        proof {
            reveal(Builder::same_rest);
        }
        let id = NodeId::new(self.nodes.len());
        try_push(
            &mut self.nodes,
            Node {
                kind,
                span,
                options,
            },
            span.start,
        )?;
        Ok(id)
    }

    /// The IR node built for AST node `id`, or `None` for an option
    /// setting.
    fn lowered(&self, id: ast::NodeId) -> (r: Result<Option<NodeId>, ParseError>)
        requires
            self.ok(),
        ensures
            self.has_lowered(id) ==> r == Ok::<Option<NodeId>, ParseError>(Some(self.ir_of@[id.spec_index() as int]->Some_0)),
            self.is_setting(id) ==> r == Ok::<Option<NodeId>, ParseError>(None),
            r matches Ok(Some(i)) ==> i.spec_index() < self.nodes@.len(),
            r matches Ok(Some(i)) ==> hl(self.ir_of@, id) && i.spec_index() == irx(self.ir_of@, id),
    {
        if let Some(ir) = self.ir_of.get(id.index()).copied().flatten() {
            return Ok(Some(ir));
        }
        match self.ast.get(id) {
            Some(n) => match n.kind {
                ast::NodeKind::SetOptions(_) => Ok(None),
                _ => Err(internal()),
            },
            None => Err(internal()),
        }
    }

    /// The IR node for child `id`; an option setting becomes an empty node.
    fn child(&mut self, id: ast::NodeId) -> (r: Result<NodeId, ParseError>)
        requires
            old(self).ok(),
        ensures
            r matches Ok(i) ==> i.spec_index() < final(self).nodes@.len(),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            old(self).has_lowered(id) ==> r == Ok::<NodeId, ParseError>(old(self).ir_of@[id.spec_index() as int]->Some_0)
                && *final(self) == *old(self),
            // The forest shape: `id`'s node, or an empty node added.
            r matches Ok(i) ==> final(self).ir_of@ == old(self).ir_of@ && child_got(old(self).ir_of@, old(self).nodes@, final(self).nodes@, id, i),
    {
        let ghost n0 = self.nodes@;
        match self.lowered(id)? {
            Some(ir) => {
                proof {
                    super::lemma_grow_refl(n0);
                    reveal(child_got);
                    assert(child_got(self.ir_of@, n0, self.nodes@, id, ir));
                }
                Ok(ir)
            },
            None => {
                let node = self.ast.get(id).ok_or_else(internal)?;
                let r = self.add(NodeKind::Empty, node);
                proof {
                    super::lemma_grow_push(n0, Node { kind: NodeKind::Empty, span: node.span, options: node.options });
                    reveal(child_got);
                    if let Ok(i) = r {
                        assert(child_got(self.ir_of@, n0, self.nodes@, id, i));
                    }
                }
                r
            }
        }
    }

    fn note_backrefs(&mut self, groups: &[u32], Tracked(m): Tracked<&mut Meter>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + groups@.len(),
    {
        // The largest (`max`).
        if !groups.is_empty() {
            let mut max: u32 = 0;
            let mut k: usize = 0;
            while k < groups.len()
                invariant
                    k <= groups@.len(),
                    m.p == old(m).p && m.e == old(m).e,
                    m.n == old(m).n + k,
                decreases groups@.len() - k,
            {
                if groups[k] > max {
                    max = groups[k];
                }
                k += 1;
                proof {
                    m.n = m.n + 1;
                }
            }
            self.facts.max_backref = self.facts.max_backref.max(max);
        }
    }

    /// The offset after the (optionally signed) number at `i`.
    fn digits_end(&self, i: usize, Tracked(m): Tracked<&mut Meter>) -> usize
        ensures
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + self.pattern@.len(),
    {
        crate::units::units_len(self.pattern);
        let mut i = i;
        if matches!(self.pattern.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        let ghost i0 = i;
        while self.pattern.get(i).is_some_and(u8::is_ascii_digit)
            invariant
                self.pattern@.len() <= isize::MAX,
                i0 <= i,
                i == i0 || i <= self.pattern@.len(),
                m.p == old(m).p && m.e == old(m).e,
                m.n == old(m).n + (i - i0),
            decreases self.pattern@.len() - i,
        {
            i += 1;
            proof {
                m.n = m.n + 1;
            }
        }
        i
    }

    /// Resolves a relative reference made where `bracount` groups had
    /// opened: `-1` is the most recent group, `+1` the next.
    fn relative(&self, r: i32, bracount: u32, offset: usize) -> Result<u32, ParseError> {
        let n = r.unsigned_abs();
        if n == 0 {
            return Err(self.error(codes::ERROR_ZERO_RELATIVE_REFERENCE, offset));
        }
        if r < 0 {
            if n > bracount {
                return Err(self.error(codes::ERROR_BAD_SUBPATTERN_REFERENCE, offset));
            }
            return Ok(bracount - n + 1);
        }
        match bracount.checked_add(n) {
            Some(g) if g <= MAX_GROUP_NUMBER => Ok(g),
            _ => Err(self.error(codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG, offset)),
        }
    }

    /// The group number of a numbered or relative reference. Only a
    /// relative reference can fail here (upstream's parse phase), at
    /// `offset`.
    fn number(&self, r: &Reference, bracount: u32, offset: usize) -> Result<u32, ParseError> {
        match r {
            Reference::Number(n) => Ok(*n),
            Reference::Relative(r) => self.relative(*r, bracount, offset),
            Reference::Name(_) => Err(internal()),
        }
    }

    /// Checks that group `n` exists (0 only if `allow_zero`). If not,
    /// records `ERROR_BAD_SUBPATTERN_REFERENCE` at `offset` and returns
    /// it.
    fn exists(&mut self, n: u32, allow_zero: bool, offset: usize) -> Option<ParseError>
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        if n > self.captures || (n == 0 && !allow_zero) {
            return Some(self.defer(codes::ERROR_BAD_SUBPATTERN_REFERENCE, offset));
        }
        None
    }

    /// A numbered or relative reference: the group number and, if that
    /// group does not exist, the error recorded for it (both at
    /// `offset`).
    fn group_number(
        &mut self,
        r: &Reference,
        bracount: u32,
        allow_zero: bool,
        offset: usize,
    ) -> Result<(u32, Option<ParseError>), ParseError>
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        let n = self.number(r, bracount, offset)?;
        Ok((n, self.exists(n, allow_zero, offset)))
    }

    /// The groups named `name`, in table order, and if there are none, the
    /// error recorded for that.
    fn named(&mut self, name: &ast::Name, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(Box<[u32]>, Option<ParseError>), ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            crate::subset::heap_only(r),
            r matches Ok(p) ==> p.0@.len() <= old(self).names.spec_entries().len(),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + 3 * old(self).names.spec_entries().len() + 1,
    {
        // The call into names.rs, a step, and its rounds: at most three
        // per entry of the table.
        let tracked mut s = crate::sort::Steps { n: 0 };
        let looked = self.names.group_numbers(&name.text, name.offset, Tracked(&mut s));
        proof {
            m.n = m.n + 1 + s.n;
        }
        let groups: Box<[u32]> = looked?;
        let error = if groups.is_empty() {
            Some(self.defer(codes::ERROR_BAD_SUBPATTERN_REFERENCE, name.offset))
        } else {
            None
        };
        Ok((groups, error))
    }

    /// The offset upstream reports a backreference to group `n` at, the
    /// reference ending at `end`: the end of the first backreference to
    /// `n` for a group below 10.
    fn backref_offset(&mut self, n: u32, end: usize) -> usize
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        let slot = match usize::try_from(n) {
            Ok(i) => self.small_refs.get_mut(i),
            Err(_) => None,
        };
        match slot {
            Some(slot) => *slot.get_or_insert(end),
            None => end,
        }
    }

    /// The offset of item 0 of a group list `(a,b,...)` in `pattern`, the
    /// first `(` at or after `from` (upstream records where each item
    /// starts), and, ghost, the code units the scan stepped over.
    fn list_start(pattern: &[u8], from: usize) -> (r: (usize, Ghost<nat>))
        ensures
            r.0 == sat_end(from + r.1@ + 1),
            r.1@ == 0 || r.1@ + from <= pattern@.len(),
    {
        crate::units::units_len(pattern);
        let mut i = from;
        let ghost mut steps: nat = 0;
        while pattern.get(i).is_some_and(|&b| b != b'(')
            invariant
                pattern@.len() <= isize::MAX,
                steps + from == i,
                steps == 0 || i <= pattern@.len(),
            decreases pattern@.len() - i,
        {
            i += 1;
            proof {
                steps = steps + 1;
            }
        }
        // Saturating: past the end it no longer matters (and an offset
        // never comes near `usize::MAX`).
        (i.saturating_add(1), Ghost(steps))
    }

    /// The offset of the item of a group list in `pattern` after the item
    /// at `i`, and, ghost, the code units the scan stepped over.
    fn list_next(pattern: &[u8], i: usize) -> (r: (usize, Ghost<nat>))
        ensures
            r.0 == sat_end(i + r.1@ + 1),
            r.1@ == 0 || r.1@ + i <= pattern@.len(),
    {
        crate::units::units_len(pattern);
        let ghost start = i;
        let mut i = i;
        let ghost mut steps: nat = 0;
        while pattern.get(i).is_some_and(|&b| b != b',' && b != b')')
            invariant
                pattern@.len() <= isize::MAX,
                steps + start == i,
                steps == 0 || i <= pattern@.len(),
            decreases pattern@.len() - i,
        {
            i += 1;
            proof {
                steps = steps + 1;
            }
        }
        (i.saturating_add(1), Ghost(steps))
    }

    /// A scan-substring (`scan`) or recursion return list whose `(` is the
    /// first one at or after `from`: the groups in list order, each name
    /// expanded in table order.
    fn group_list(
        &mut self,
        list: &[Reference],
        bracount: u32,
        from: usize,
        scan: bool,
        Tracked(m): Tracked<&mut Meter>,
    ) -> Result<Box<[u32]>, ParseError>
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            // PW6: a round per item, a name's groups four times each, and
            // the list's text once (#1397).
            final(m).n <= old(m).n + times(list@.len(), 7 * old(self).names.spec_entries().len() + 4) + old(self).pattern@.len(),
    {
        let ghost ne = self.names.spec_entries().len();
        let ghost per: nat = 7 * ne + 3;
        let mut out = Vec::new();
        // The groups the list has named so far, one bit each
        // (compile_parse_scan_substr_args()'s `captures`).
        let mut seen: Vec<u64> = Vec::new();
        // A cursor over the list's text, found on the first numbered item
        // and moved forward to each later one, so the text is read once
        // (#1397): `pos` is the offset of item `at`. Ghost: `scanned`
        // counts the code units its scans stepped over, `calls` the scans.
        let pattern = self.pattern;
        crate::units::units_len(pattern);
        let mut started = false;
        let mut pos: usize = 0;
        let mut at: usize = 0;
        let ghost mut scanned: nat = 0;
        let ghost mut calls: nat = 0;
        // Ghost: the budget of the items not read yet, `per` each, and
        // the bound.
        let ghost total: nat = list@.len() * per;
        let ghost mut rest: nat = total;
        let ghost cap: int = (m.n + times(list@.len(), 7 * ne + 4) + pattern@.len()) as int;
        proof {
            reveal(times);
            assert(total + list@.len() == list@.len() * (7 * ne + 4)) by (nonlinear_arith)
                requires
                    per == 7 * ne + 3,
                    total == list@.len() * per,
            ;
            assert(total + list@.len() == times(list@.len(), 7 * ne + 4));
        }
        let mut k: usize = 0;
        while k < list.len()
            invariant
                self.nodes@ == old(self).nodes@ && self.ir_of@ == old(self).ir_of@,
                self.ok(),
                self.nodes@.len() >= old(self).nodes@.len(),
                old(self).keeps(&*self),
                k <= list@.len(),
                !started ==> scanned == 0 && calls == 0 && at == 0,
                started ==> pos == sat_end(from + scanned + calls) && at < k && calls == at + 1,
                scanned == 0 || scanned + from <= pattern@.len(),
                pattern@.len() <= isize::MAX,
                pattern == old(self).pattern,
                ne == old(self).names.spec_entries().len(),
                per == 7 * ne + 3,
                calls <= k,
                total == list@.len() * per,
                rest == (list@.len() - k) * per,
                total + list@.len() == times(list@.len(), 7 * ne + 4),
                cap == old(m).n + times(list@.len(), 7 * ne + 4) + pattern@.len(),
                m.p == old(m).p && m.e == old(m).e,
                m.n + rest <= old(m).n + total + scanned + calls,
            decreases list@.len() - k,
        {
            let r = &list[k];
            // Where this item's budget starts.
            let ghost at_k: int = old(m).n + total - rest;
            proof {
                assert(rest >= per && rest - per == (list@.len() - k - 1) * per) by (nonlinear_arith)
                    requires
                        rest == (list@.len() - k) * per,
                        k < list@.len(),
                ;
                rest = (rest - per) as nat;
                // This item's round.
                m.n = m.n + 1;
            }
            k += 1;
            let k = k - 1;
            match r {
                Reference::Name(name) => {
                    let groups = self.named(name, Tracked(m))?.0;
                    // In a scan-substring list, a duplicated name with a
                    // group the list has not named yet stays a name
                    // (OP_DNCREF), and compile_find_dupname_details()
                    // counts its highest group toward BACKREFMAX and puts
                    // all its groups in backref_map. A unique name, or any
                    // name in a recursion return list, counts nothing.
                    if scan && groups.len() > 1 && any_unseen(&seen, &groups, Tracked(m)) {
                        self.note_backrefs(&groups, Tracked(m));
                        let mut j: usize = 0;
                        while j < groups.len()
                            invariant
                                self.classes.wf(),
                                j <= groups@.len(),
                                m.p == old(m).p && m.e == old(m).e,
                                m.n <= at_k + scanned + calls + 3 * ne + 2 + 2 * groups@.len() + j,
                                at_k + 3 * ne + 4 * groups@.len() + 3 + scanned + calls <= cap,
                            decreases groups@.len() - j,
                        {
                            let g = groups[j];
                            self.facts.scan_name_map |= if g < 32 { 1 << g } else { 1 };
                            j += 1;
                            proof {
                                m.n = m.n + 1;
                            }
                        }
                    }
                    let mut j: usize = 0;
                    while j < groups.len()
                        invariant
                            self.nodes@ == old(self).nodes@ && self.ir_of@ == old(self).ir_of@,
                            self.ok(),
                            self.nodes@.len() >= old(self).nodes@.len(),
                            old(self).keeps(&*self),
                            j <= groups@.len(),
                            m.p == old(m).p && m.e == old(m).e,
                            m.n <= at_k + scanned + calls + 3 * ne + 2 + 3 * groups@.len() + j,
                            at_k + 3 * ne + 4 * groups@.len() + 3 + scanned + calls <= cap,
                            cap == old(m).n + times(list@.len(), 7 * old(self).names.spec_entries().len() + 4) + old(self).pattern@.len(),
                        decreases groups@.len() - j,
                    {
                        let g = groups[j];
                        proof {
                            m.n = m.n + 1;
                        }
                        try_push(&mut out, g, name.offset)?;
                        if scan {
                            add_group(&mut seen, g, name.offset)?;
                        }
                        j += 1;
                    }
                }
                _ => {
                    if !started {
                        let (p, Ghost(s)) = Self::list_start(pattern, from);
                        pos = p;
                        started = true;
                        proof {
                            scanned = s;
                            calls = 1;
                            m.n = m.n + s + 1;
                        }
                    }
                    while at < k
                        invariant
                            started,
                            at <= k,
                            pos == sat_end(from + scanned + calls),
                            calls == at + 1,
                            scanned == 0 || scanned + from <= pattern@.len(),
                            pattern@.len() <= isize::MAX,
                            m.p == old(m).p && m.e == old(m).e,
                            m.n <= at_k + scanned + calls + 1,
                        decreases k - at,
                    {
                        let (p, Ghost(s)) = Self::list_next(pattern, pos);
                        proof {
                            scanned = scanned + s;
                            calls = calls + 1;
                            m.n = m.n + s + 1;
                        }
                        pos = p;
                        at += 1;
                    }
                    let offset = pos;
                    let (g, _) = self.group_number(r, bracount, false, offset)?;
                    try_push(&mut out, g, offset)?;
                    if scan {
                        add_group(&mut seen, g, offset)?;
                    }
                    // compile_process_capture_list(): a numbered item
                    // counts toward BACKREFMAX.
                    self.note_backrefs(&[g], Tracked(m));
                }
            }
        }
        // #1397: the list's text is read once, in at most one scan per
        // item.
        assert(scanned <= pattern@.len() && calls <= list@.len());
        assert(rest == 0) by (nonlinear_arith)
            requires
                rest == (list@.len() - k) * per,
                k == list@.len(),
        ;
        match crate::room::try_boxed(out) {
            Some(b) => Ok(b),
            None => Err(heap_failed()),
        }
    }

    // ---- Enter ----

    fn enter(&mut self, node: &ast::Node, bracount: u32, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            !(node.kind is Group) ==> r is Ok && *final(self) == *old(self),
            node.kind matches ast::NodeKind::Group(g) && (g.kind is NonCapture || g.kind is Capture) ==> crate::subset::heap_only(r) && (r is Ok ==> {
                &&& *final(self) == (Builder { offsets: final(self).offsets, ..*old(self) })
                &&& final(self).offsets@ == old(self).offsets@.push(0)
            }),
            final(m).p == old(m).p && final(m).e == old(m).e,
            old(self).metered(*old(m)) ==> final(m).n <= old(m).n + bnode(old(self).ast.nodes@, *node, old(m).p, old(m).e),
    {
        proof {
            lemma_bnode(self.ast.nodes@, *node, m.p, m.e);
        }
        let ast::NodeKind::Group(g) = &node.kind else {
            return Ok(());
        };
        let pending = match &g.kind {
            GroupKind::Conditional(cond) => {
                Some(Pending::Cond(self.condition(node, cond, bracount, Tracked(m))?))
            }
            GroupKind::ScanSubstring { groups } => Some(Pending::Scan(self.group_list(
                groups,
                bracount,
                node.span.start.saturating_add(1),
                true,
                Tracked(m),
            )?)),
            _ => None,
        };
        if let Some(pending) = pending {
            try_push(&mut self.pending, pending, node.span.start)?;
        }
        if is_assertion(&g.kind) {
            self.assert_depth = self.assert_depth.saturating_add(1);
        }
        // The group's branches have their own running offset.
        try_push(&mut self.offsets, 0, node.span.start)
    }

    /// Resolves a condition, and sets the running offset for the ones that
    /// carry an offset in upstream's compile phase.
    fn condition(
        &mut self,
        node: &ast::Node,
        cond: &ast::Condition,
        bracount: u32,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<PendingCond, ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            !(r matches Ok(PendingCond::Ready(Condition::Assertion { .. }))),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + 4 * old(self).pattern@.len() + 4 * old(self).names.spec_entries().len() + 33,
    {
        // (?( is three code units; a name or number follows.
        let after_paren = node.span.start.saturating_add(3);
        Ok(match cond {
            ast::Condition::Group(Reference::Name(name)) => {
                let (groups, _) = self.named(name, Tracked(m))?;
                self.note_backrefs(&groups, Tracked(m));
                PendingCond::Ready(Condition::Group(groups))
            }
            ast::Condition::Group(r) => {
                // Upstream records the offset two before the end of the
                // number, and moves back two more, to the `(`, for too
                // many branches.
                let end = self.digits_end(after_paren, Tracked(m));
                let (g, _) = self.group_number(r, bracount, false, end.saturating_sub(2))?;
                self.note_backrefs(&[g], Tracked(m));
                self.set_offset(end.saturating_sub(4));
                let Some(groups) = one_group(g) else {
                    return Err(heap_failed());
                };
                PendingCond::Ready(Condition::Group(groups))
            }
            ast::Condition::Recursion(Some(Reference::Name(name))) => {
                let (groups, _) = self.named(name, Tracked(m))?;
                self.note_backrefs(&groups, Tracked(m));
                PendingCond::Ready(Condition::Recursion(groups))
            }
            ast::Condition::Recursion(r) => {
                PendingCond::Ready(self.recursion_condition(r.as_ref(), bracount, after_paren, Tracked(m))?)
            }
            ast::Condition::Define => {
                self.set_offset(after_paren);
                PendingCond::Ready(Condition::Define)
            }
            ast::Condition::Version {
                at_least,
                major,
                minor,
            } => {
                let holds = if *at_least {
                    VERSION_MAJOR > *major || (VERSION_MAJOR == *major && VERSION_MINOR >= *minor)
                } else {
                    VERSION_MAJOR == *major && VERSION_MINOR == *minor
                };
                PendingCond::Ready(Condition::Version(holds))
            }
            ast::Condition::Assertion { .. } => PendingCond::Assertion,
        })
    }

    /// `(?(R)` (`r` is `None`) or `(?(Rn)`, whose `R` is at `name_offset`.
    /// As upstream, a group named `R` or `Rn` makes it a test of that
    /// group; otherwise it tests recursion into group `n` (any recursion
    /// for `R` and `R0`).
    fn recursion_condition(
        &mut self,
        r: Option<&Reference>,
        bracount: u32,
        name_offset: usize,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (res: Result<Condition, ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            !(res matches Ok(Condition::Assertion { .. })),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + 4 * old(self).pattern@.len() + 4 * old(self).names.spec_entries().len() + 33,
    {
        let ghost lim: int = (m.n + 4 * self.pattern@.len() + 4 * self.names.spec_entries().len() + 33) as int;
        // The name as written: R and its digits.
        let mut name: Vec<u8> = Vec::new();
        let written_end = self.digits_end(name_offset.saturating_add(1), Tracked(m));
        // (`filter`)
        let mut written = None;
        if let Some(w) = self.pattern.get(name_offset..written_end) {
            if is_r_digits(w, Tracked(m)) {
                written = Some(w);
            }
        }
        proof {
            // The name's scans so far: the digits and the "R" check.
            assert(m.n <= old(m).n + 2 * self.pattern@.len());
        }
        match (written, r) {
            (Some(w), _) => {
                if crate::room::try_reserve_exact(&mut name, w.len()).is_err() {
                    return Err(heap_failed());
                }
                crate::room::extend_within(&mut name, w);
                proof {
                    assert(name@ =~= w@);
                    assert(forall|j: int| 1 <= j < w@.len() ==> crate::parse::byte_is_digit(#[trigger] w@[j]));
                }
            }
            (None, None) => try_push(&mut name, b'R', name_offset)?,
            (None, Some(r)) => {
                try_push(&mut name, b'R', name_offset)?;
                let n = match r {
                    Reference::Number(n) => *n,
                    Reference::Relative(rel) => self.relative(*rel, bracount, name_offset)?,
                    Reference::Name(_) => return Err(internal()),
                };
                push_decimal(&mut name, n, Tracked(m))?;
            }
        }
        assert(forall|j: int| 1 <= j < name@.len() ==> crate::parse::byte_is_digit(#[trigger] name@[j]));
        proof {
            // The name: the pattern's text, or an "R" and at most ten
            // digits.
            assert(name@.len() <= self.pattern@.len() + 11);
            assert(m.n + 2 * name@.len() + 4 * self.names.spec_entries().len() + 1 <= lim);
        }
        // Names are widened code units (design 4.9).
        let mut wide: Vec<u32> = Vec::new();
        if crate::room::try_reserve_exact(&mut wide, name.len()).is_err() {
            return Err(heap_failed());
        }
        let ghost mw: int = m.n as int;
        let mut j: usize = 0;
        while j < name.len()
            invariant
                j <= name@.len(),
                wide@.len() == j,
                crate::room::spec_capacity(&wide) >= name@.len(),
                m.p == old(m).p && m.e == old(m).e,
                m.n == mw + j,
            decreases name@.len() - j,
        {
            crate::room::push_within(&mut wide, u32::from(name[j]));
            j += 1;
            proof {
                m.n = m.n + 1;
            }
        }
        // The call into names.rs, a step, and its rounds: at most three
        // per entry of the table.
        let tracked mut s = crate::sort::Steps { n: 0 };
        let looked = self.names.group_numbers(&wide, name_offset, Tracked(&mut s));
        proof {
            m.n = m.n + 1 + s.n;
        }
        let groups: Box<[u32]> = looked?;
        if !groups.is_empty() {
            self.note_backrefs(&groups, Tracked(m));
            return Ok(Condition::Group(groups));
        }
        let ghost mf: int = m.n as int;
        let mut n: u32 = 0;
        let mut i: usize = 1;
        while i < name.len()
            invariant
                self.nodes@ == old(self).nodes@ && self.ir_of@ == old(self).ir_of@,
                1 <= i,
                n <= MAX_GROUP_NUMBER,
                self.ok(),
                self.nodes@.len() >= old(self).nodes@.len(),
                old(self).keeps(&*self),
                forall|j: int| 1 <= j < name@.len() ==> crate::parse::byte_is_digit(#[trigger] name@[j]),
                m.p == old(m).p && m.e == old(m).e,
                m.n + 1 == mf + i,
                i == 1 || i <= name@.len(),
                mf + name@.len() <= lim,
                lim == old(m).n + 4 * old(self).pattern@.len() + 4 * old(self).names.spec_entries().len() + 33,
            decreases name@.len() - i,
        {
            proof {
                m.n = m.n + 1;
            }
            let b = name[i];
            i += 1;
            let i = i - 1;
            n = n * 10 + u32::from(b - b'0');
            if n > MAX_GROUP_NUMBER {
                self.defer(
                    codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG,
                    name_offset.saturating_add(i),
                );
                return Ok(Condition::RecursionAny);
            }
        }
        if self.exists(n, true, name_offset).is_some() {
            return Ok(Condition::RecursionAny);
        }
        if n == 0 {
            return Ok(Condition::RecursionAny);
        }
        let Some(groups) = one_group(n) else {
            return Err(heap_failed());
        };
        Ok(Condition::Recursion(groups))
    }

    // ---- Exit ----

    /// What [`exit`](Self::exit) does before it lowers a group or an option
    /// setting: back in the branch the group is in, and `(?J)` noted.
    #[verifier::spinoff_prover]
    fn exit_setting(&mut self, node: &ast::Node, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + old(self).pattern@.len(),
            !(node.kind is Group) ==> r is Ok,
            node.kind is SetOptions && crate::subset::i_setting(old(self).pattern@, node.span.start as int) ==> *final(self) == *old(self),
            node.kind matches ast::NodeKind::Group(g) && (g.kind is NonCapture || g.kind is Capture) ==> (old(self).offsets@.len() > 0 ==> r is Ok) && (r is Ok ==> {
                &&& *final(self) == (Builder { offsets: final(self).offsets, ..*old(self) })
                &&& final(self).offsets@ == old(self).offsets@.drop_last()
            }),
    {
        let ghost b_s = *self;
        let start = node.span.start;
        if let ast::NodeKind::Group(g) = &node.kind {
            // Back in the branch the group is in.
            let popped = self.offsets.pop();
            proof {
                lemma_ok_frame(b_s, *self);
            }
            if popped.is_none() {
                return Err(internal());
            }
            if is_assertion(&g.kind) {
                self.assert_depth = self.assert_depth.checked_sub(1).ok_or_else(internal)?;
            }
        }
        let setting = match &node.kind {
            ast::NodeKind::SetOptions(_) => true,
            ast::NodeKind::Group(g) => matches!(g.kind, GroupKind::ScopedOptions(_)),
            _ => false,
        };
        if setting && !self.facts.jchanged && setting_has_j(self.pattern, start, Tracked(m)) {
            self.facts.jchanged = true;
        }
        proof {
            lemma_ok_frame(b_s, *self);
        }
        Ok(())
    }

    // In a z3 instance of its own: in the module's shared one, what the
    // functions verified before it leave behind makes it take minutes (and
    // over a hundred times the resource count) rather than seconds.
    #[verifier::spinoff_prover]
    fn exit(&mut self, id: ast::NodeId, node: &ast::Node, bracount: u32, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
        ensures
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            r is Ok ==> old(self).exited(&*final(self), id, node),
            old(self).run_node(id, node) && old(self).node_error is None && old(self).node_shape is None
                && id.spec_index() < old(self).ir_of@.len() ==> crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            old(self).metered(*old(m)) ==> final(m).n <= old(m).n + bnode(old(self).ast.nodes@, *node, old(m).p, old(m).e),
            // The forest shape: only `id`'s children's nodes linked.
            r is Ok && avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> linked(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
            ),
    {
        proof {
            reveal(Builder::shaped);
            lemma_bnode(self.ast.nodes@, *node, m.p, m.e);
        }
        let ghost b_s = *self;
        let start = node.span.start;
        // Only a group or an option setting has anything to do before it is
        // lowered.
        if matches!(node.kind, ast::NodeKind::Group(_) | ast::NodeKind::SetOptions(_)) {
            self.exit_setting(node, Tracked(m))?;
        }
        let ghost b_m = *self;
        proof {
            if b_s.run_node(id, node) {
                assert(b_m.kind_ready(id, node));
                assert(b_m.node_error == b_s.node_error && b_m.node_shape == b_s.node_shape && b_m.ir_of == b_s.ir_of);
            }
        }
        // A leaf lowering's scans of the character tables (#1168), counted
        // on a `Steps` of their own and added to the meter, `?` or not.
        let tracked mut s = crate::sort::Steps { n: 0 };
        let k = self.exit_kind(id, node, bracount, Tracked(m), Tracked(&mut s));
        proof {
            m.n = m.n + s.n;
        }
        let k = k?;
        let ghost b_k = *self;
        let ghost kg = k;
        let Some(kind) = k else {
            proof {
                lemma_exited(b_s, b_m, b_k, *self, id, *node, kg);
                if avail(b_s.ast, b_s.nodes@, b_s.ir_of@, id) {
                    lemma_linked(b_s.ast, b_s.nodes@, b_s.ir_of@, b_k.nodes@, b_k.ir_of@, id, kg, self.nodes@, self.ir_of@);
                }
            }
            return Ok(());
        };
        let r = self.add_lowered(id, node, kind, start);
        proof {
            if r is Ok {
                lemma_exited(b_s, b_m, b_k, *self, id, *node, kg);
                if avail(b_s.ast, b_s.nodes@, b_s.ir_of@, id) {
                    lemma_linked(b_s.ast, b_s.nodes@, b_s.ir_of@, b_k.nodes@, b_k.ir_of@, id, kg, self.nodes@, self.ir_of@);
                }
            }
        }
        r
    }

    /// [`exit_kind`](Self::exit_kind) of a literal, a class or a repeat,
    /// the leaf lowerings that scan the character tables (#1168), counted
    /// on `st`. Its own function, out of `exit_kind`, to keep that one
    /// within Verus's resource limit.
    fn leaf_kind(&mut self, id: ast::NodeId, node: &ast::Node, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Result<
        Option<NodeKind>,
        ParseError,
    >)
        requires
            old(self).ok(),
            node.kind is Literal || node.kind is Class || node.kind is Repeat || node.kind is ClassSetOp,
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
        ensures
            r matches Ok(Some(k)) ==> super::children_below(&k, final(self).nodes@.len() as int),
            r matches Ok(Some(k)) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> old(self).lowered_kind(&*final(self), id, node, k),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(st).n <= old(st).n + leaf() + class::class_cost(old(self).ast.nodes@, *node),
            old(self).kind_ready(id, node) && id.spec_index() < old(self).ir_of@.len() ==> crate::subset::heap_only(r),
            old(self).kind_ready(id, node) && old(self).node_shape is None && (r matches Ok(Some(_))) ==> old(self).shaped(
                &*final(self),
            ),
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                k,
            ),
    {
        let ghost b0 = *self;
        let options = node.options;
        let start = node.span.start;
        let kind = match &node.kind {
            ast::NodeKind::Literal(c) => self.literal_of(node, *c, Tracked(st))?,
            ast::NodeKind::Class(c) => self.class_or_literal(id, c, options, start, Tracked(st))?,
            ast::NodeKind::Repeat(r) => self.repeat(Ghost(id), r, options, node, Tracked(st))?,
            ast::NodeKind::ClassSetOp(_) => self.class(id, Tracked(st))?,
            _ => return Err(internal()),
        };
        proof {
            lemma_lowered_kind(b0, *self, id, *node, Some(kind));
            if avail(b0.ast, b0.nodes@, b0.ir_of@, id) && !(node.kind is Repeat) {
                lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(kind));
            }
        }
        Ok(Some(kind))
    }

    /// [`exit_kind`](Self::exit_kind) of a back reference, a verb or a
    /// callout, whose copies can fail: its own function, to keep
    /// `exit_kind` within Verus's resource limit.
    #[verifier::spinoff_prover]
    #[allow(unused_variables)] // `id` is only the contract's and the proof's.
    fn ref_kind(
        &mut self,
        id: ast::NodeId,
        node: &ast::Node,
        bracount: u32,
        Tracked(m): Tracked<&mut Meter>,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<Option<NodeKind>, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
            node.kind is Backref || node.kind is Verb || node.kind is Callout,
        ensures
            r matches Ok(Some(k)) ==> super::children_below(&k, final(self).nodes@.len() as int),
            r matches Ok(Some(k)) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> old(self).lowered_kind(&*final(self), id, node, k),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + nitems(*node) + citems(old(self).ast.nodes@, *node)
                + times(lists(*node), 7 * old(self).names.spec_entries().len() + 4) + 2 * old(self).pattern@.len()
                + 4 * old(self).names.spec_entries().len() + 2,
            final(st).n <= old(st).n + leaf() + ctype() + 18 * pname(*node) + class::class_cost(old(self).ast.nodes@, *node),
            old(self).kind_ready(id, node) && id.spec_index() < old(self).ir_of@.len() ==> crate::subset::heap_only(r),
            old(self).kind_ready(id, node) && old(self).node_shape is None && (r matches Ok(Some(_))) && !(node.kind is CharType)
                ==> old(self).shaped(&*final(self)),
            old(self).kind_ready(id, node) && node.kind is CharType && r is Ok ==> final(self).node_error == old(self).node_error
                && final(self).ir_of == old(self).ir_of,
            // The forest shape: only `id`'s children's nodes taken.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                k,
            ),
    {
        let ghost b0 = *self;
        let ghost av = avail(b0.ast, b0.nodes@, b0.ir_of@, id);
        let kind = match &node.kind {
            ast::NodeKind::Backref(r) => {
                let (groups, offset) = match r {
                    Reference::Name(name) => {
                        let (groups, error) = self.named(name, Tracked(m))?;
                        self.node_error = error;
                        (groups, name.offset)
                    }
                    _ => {
                        // Upstream records the offset after the reference.
                        let n = self.number(r, bracount, node.span.end)?;
                        // A failed allocation is the compile's error,
                        // raised at the end (as `defer`'s are).
                        let groups = self.group_copy(n);
                        let offset = self.backref_offset(n, node.span.end);
                        self.node_error = self.exists(n, false, offset);
                        (groups, offset)
                    }
                };
                self.set_offset(offset);
                self.note_backrefs(&groups, Tracked(m));
                let k = NodeKind::Backref(groups);
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            }
            ast::NodeKind::Verb(v) => {
                let name = self.verb_name_copy(&v.name);
                match v.kind {
                    VerbKind::Accept => self.facts.has_accept = true,
                    VerbKind::Then => self.facts.has_then = true,
                    _ => {}
                }
                let k = NodeKind::Verb(Verb { kind: v.kind, name });
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            }
            ast::NodeKind::Callout(c) => {
                let kind = self.callout_kind_copy(&c.kind);
                if let ast::CalloutKind::String { offset, .. } = c.kind {
                    self.set_offset(offset);
                }
                let k = NodeKind::Callout(Box::new(super::Callout {
                    kind,
                    pattern_position: c.pattern_position,
                    next_item_length: c.next_item_length,
                }));
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            }
            _ => {
                proof {
                    assert(false);
                }
                return Err(heap_failed());
            },
        };
        proof {
            lemma_lowered_kind(b0, *self, id, *node, Some(kind));
        }
        Ok(Some(kind))
    }

    /// The node kind `exit` lowers `node` to, or `None` when it adds no
    /// node (an option setting, or a sequence of one item, which is that
    /// item). Its own function, out of `exit`, to keep that one within
    /// Verus's resource limit.
    #[verifier::spinoff_prover]
    fn exit_kind(
        &mut self,
        id: ast::NodeId,
        node: &ast::Node,
        bracount: u32,
        Tracked(m): Tracked<&mut Meter>,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<Option<NodeKind>, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
        ensures
            r matches Ok(Some(k)) ==> super::children_below(&k, final(self).nodes@.len() as int),
            r matches Ok(Some(k)) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> old(self).lowered_kind(&*final(self), id, node, k),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + nitems(*node) + citems(old(self).ast.nodes@, *node)
                + times(lists(*node), 7 * old(self).names.spec_entries().len() + 4) + 2 * old(self).pattern@.len()
                + 4 * old(self).names.spec_entries().len() + 2,
            final(st).n <= old(st).n + leaf() + ctype() + 18 * pname(*node) + class::class_cost(old(self).ast.nodes@, *node),
            old(self).kind_ready(id, node) && id.spec_index() < old(self).ir_of@.len() ==> crate::subset::heap_only(r),
            old(self).kind_ready(id, node) && old(self).node_shape is None && (r matches Ok(Some(_))) && !(node.kind is CharType)
                ==> old(self).shaped(&*final(self)),
            old(self).kind_ready(id, node) && node.kind is CharType && r is Ok ==> final(self).node_error == old(self).node_error
                && final(self).ir_of == old(self).ir_of,
            // The forest shape: only `id`'s children's nodes taken.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                k,
            ),
    {
        let ghost b0 = *self;
        let options = node.options;
        let start = node.span.start;
        let ghost av = avail(b0.ast, b0.nodes@, b0.ir_of@, id);
        let kind = match &node.kind {
            ast::NodeKind::Empty => {
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(NodeKind::Empty));
                    }
                }
                NodeKind::Empty
            },
            ast::NodeKind::Literal(_) | ast::NodeKind::Class(_) | ast::NodeKind::Repeat(_) | ast::NodeKind::ClassSetOp(_) => {
                return self.leaf_kind(id, node, Tracked(st));
            },
            ast::NodeKind::Dot => {
                let k = if options.compile & opt::DOTALL != 0 {
                    NodeKind::AnyChar
                } else {
                    NodeKind::AnyNotNewline
                };
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            }
            ast::NodeKind::CharType(t) => {
                proof {
                    crate::subset::lemma_ast_dig(node);
                }
                let k = self.char_type(*t, options, start, Tracked(st))?;
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            },
            ast::NodeKind::Property(p) => {
                self.facts.has_property_or_grapheme = true;
                // The name's lookup (#1168): `18 len + 73` steps.
                let item = class::property(p, options, node.span.end, Tracked(st));
                let k = NodeKind::Property(item?);
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            }
            ast::NodeKind::Assertion(a) => {
                let k = self.assertion(*a, node, Tracked(st))?;
                proof {
                    if crate::subset::ast_anc(node) {
                        assert(*self == b0);
                        assert(k == NodeKind::Assertion(crate::subset::ast_anc_of(*node)));
                    }
                    if avail(b0.ast, b0.nodes@, b0.ir_of@, id) {
                        lemma_avail(b0.ast, b0.nodes@, b0.ir_of@, id, 0);
                        lemma_kind_fresh(b0.ast, b0.nodes@, b0.ir_of@, self.nodes@, self.ir_of@, id, k);
                    }
                }
                k
            },
            ast::NodeKind::ResetMatchStart => {
                self.facts.has_reset_match_start = true;
                // Upstream's compile phase refuses \K in an assertion where
                // it meets it, at the end of the pattern. Every item is
                // compiled there, one repeated {0} too.
                if self.assert_depth > 0 && options.extra & xopt::ALLOW_LOOKAROUND_BSK == 0 {
                    self.defer(codes::ERROR_BACKSLASH_K_IN_LOOKAROUND, self.pattern.len());
                }
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(NodeKind::ResetMatchStart));
                    }
                }
                NodeKind::ResetMatchStart
            }
            ast::NodeKind::Concat(items) => {
                let r = self.concat_kind(id, node, items, Tracked(m));
                proof {
                    reveal(Builder::shaped);
                    if r matches Ok(Some(_)) {
                        assert(*self == Builder { node_shape: self.node_shape, ..b0 });
                    }
                }
                return r;
            }
            ast::NodeKind::Alternation(items) => self.alt_kind(Ghost(id), node, items, Tracked(m))?,
            ast::NodeKind::Group(g) => self.group(id, g, Tracked(m))?,
            ast::NodeKind::Backref(_) | ast::NodeKind::Verb(_) | ast::NodeKind::Callout(_) => {
                return self.ref_kind(id, node, bracount, Tracked(m), Tracked(st));
            },
            ast::NodeKind::Recurse(r) => {
                let k = self.recurse(node, r, bracount, Tracked(m))?;
                proof {
                    if av {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(k));
                    }
                }
                k
            },
            // Option settings are already in every node's options.
            ast::NodeKind::SetOptions(_) => {
                proof {
                    lemma_lowered_kind(b0, *self, id, *node, None);
                    if avail(b0.ast, b0.nodes@, b0.ir_of@, id) {
                        lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, None);
                    }
                }
                return Ok(None);
            }
        };
        proof {
            lemma_lowered_kind(b0, *self, id, *node, Some(kind));
        }
        Ok(Some(kind))
    }

    /// [`exit_kind`](Self::exit_kind) of a `Concat` of `items` (`node`, AST
    /// node `id`): a `Concat` of the items' nodes, none for an option
    /// setting; nothing for no item; or, for one, that item's node, which
    /// stands for it. Its own function, out of `exit_kind`, to keep that
    /// one within Verus's resource limit.
    fn concat_kind(
        &mut self,
        id: ast::NodeId,
        node: &ast::Node,
        items: &[ast::NodeId],
        Tracked(m): Tracked<&mut Meter>,
    ) -> (r: Result<Option<NodeKind>, ParseError>)
        requires
            old(self).ok(),
            node.kind matches ast::NodeKind::Concat(v) && v@ == items@,
            id.spec_index() < old(self).ast.nodes@.len(),
            *node == old(self).ast.nodes@[id.spec_index() as int],
        ensures
            r matches Ok(Some(k)) ==> super::kind_sets_wf(&k),
            // The forest shape: the items' nodes, one per slot, or the one
            // item's.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                k,
            ),
            r matches Ok(Some(k)) ==> super::children_below(&k, final(self).nodes@.len() as int) && *final(self) == *old(self),
            r matches Ok(k) ==> old(self).lowered_kind(&*final(self), id, node, k),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            old(self).concat_ready(items@) && id.spec_index() < old(self).ir_of@.len() ==> crate::subset::heap_only(r),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + items@.len(),
    {
        let ghost b0 = *self;
        let start = node.span.start;
        let ghost ready = self.concat_ready(items@);
        let ghost li = self.lowered_items(items@);
        // The items before the `k`th that lower to a node: all but a first
        // that is an option setting (`d`).
        let ghost d: int = if ready && !self.has_lowered(items@[0]) { 1 } else { 0 };
        let ghost av = avail(self.ast, self.nodes@, self.ir_of@, id);
        let ghost mut sl: Seq<int> = Seq::empty();
        proof {
            lemma_akids_list(self.ast, id, items@);
            lemma_picks_empty(self.ast, self.ir_of@, self.nodes@.len() as int, id, self.nodes@.len() as int);
        }
        let mut out: Vec<NodeId> = try_with_capacity(items.len(), start)?;
        proof {
            assert(out@ =~= Seq::<NodeId>::empty());
        }
        let mut k: usize = 0;
        while k < items.len()
            invariant
                forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j]).spec_index() < self.nodes@.len(),
                av == avail(b0.ast, b0.nodes@, b0.ir_of@, id),
                akids(b0.ast, id) == items@,
                forall|j: int| 0 <= j < sl.len() ==> #[trigger] sl[j] < k,
                av ==> picks(b0.ast, b0.ir_of@, b0.nodes@.len() as int, id, out@, sl, b0.nodes@.len() as int),
                self.ok(),
                *self == b0,
                k <= items@.len(),
                ready == self.concat_ready(items@),
                li == self.lowered_items(items@),
                d == (if ready && !self.has_lowered(items@[0]) { 1int } else { 0int }),
                ready ==> out@.len() == (if k == 0 { 0 } else { k - d }) && forall|j: int|
                    0 <= j < out@.len() ==> #[trigger] out@[j] == self.ir_of@[items@[j + d].spec_index() as int]->Some_0,
                m.p == old(m).p && m.e == old(m).e,
                m.n == old(m).n + k,
            decreases items@.len() - k,
        {
            proof {
                m.n = m.n + 1;
            }
            let item = items[k];
            let lo = self.lowered(item)?;
            proof {
                if ready {
                    if k == 0 && d == 1 {
                        assert(self.is_setting(items@[0]));
                    } else if k >= 1 {
                        assert(self.has_lowered(items@[k as int]));
                    }
                }
            }
            if let Some(ir) = lo {
                proof {
                    if av {
                        assert(b0.ir_of@[items@[k as int].spec_index() as int] is Some);
                        lemma_picks_push(b0.ast, b0.nodes@, b0.ir_of@, id, out@, sl, b0.nodes@.len() as int, ir, k as int, b0.nodes@.len() as int);
                    }
                }
                try_push(&mut out, ir, start)?;
                proof {
                    sl = sl.push(k as int);
                }
            }
            k += 1;
        }
        proof {
            if ready {
                assert(li.len() == items@.len() - d);
                assert forall|j: int| 0 <= j < li.len() implies #[trigger] li[j] == items@[j + d] by {}
            }
        }
        if out.is_empty() {
            proof {
                lemma_lowered_kind(b0, *self, id, *node, Some(NodeKind::Empty));
                if av {
                    lemma_kind_none(b0.ast, b0.nodes@, b0.ir_of@, id, Some(NodeKind::Empty));
                }
            }
            Ok(Some(NodeKind::Empty))
        } else if out.len() == 1 {
            // A sequence of one item is that item.
            let only = out[0];
            self.set_lowered(id, only)?;
            proof {
                reveal(Builder::same_rest);
                lemma_lowered_kind(b0, *self, id, *node, None);
                if av {
                    lemma_picks_at(b0.ast, b0.ir_of@, b0.nodes@.len() as int, id, out@, sl, b0.nodes@.len() as int, 0);
                    lemma_kind_alias(b0.ast, b0.nodes@, b0.ir_of@, self.ir_of@, id, only, sl[0]);
                }
            }
            Ok(None)
        } else {
            let kind = NodeKind::Concat(out);
            proof {
                lemma_lowered_kind(b0, *self, id, *node, Some(kind));
                if av {
                    super::lemma_grow_refl(b0.nodes@);
                    lemma_kind_picks(b0.ast, b0.nodes@, b0.ir_of@, b0.nodes@, id, kind, sl);
                }
            }
            Ok(Some(kind))
        }
    }

    /// [`exit_kind`](Self::exit_kind) of an `Alternation` of `items`
    /// (`node`): an `Alternation` of the branches' nodes, an option
    /// setting's an empty node. Its own function, out of `exit_kind`, to
    /// keep that one within Verus's resource limit.
    fn alt_kind(&mut self, Ghost(id): Ghost<ast::NodeId>, node: &ast::Node, items: &[ast::NodeId], Tracked(m): Tracked<&mut Meter>) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Alternation(v) && v@ == items@,
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            // The forest shape: the branches' nodes, one per slot.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                Some(k),
            ),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + items@.len(),
            old(self).alt_ready(items@) ==> crate::subset::heap_only(r) && (r matches Ok(k) ==> {
                &&& *final(self) == *old(self)
                &&& k matches NodeKind::Alternation(out) && out@.len() == items@.len() && forall|j: int|
                    0 <= j < items@.len() ==> #[trigger] out@[j] == old(self).ir_of@[items@[j].spec_index() as int]->Some_0
            }),
    {
        let ghost b0 = *self;
        let ghost ready = self.alt_ready(items@);
        let ghost av = avail(self.ast, self.nodes@, self.ir_of@, id);
        let ghost mut sl: Seq<int> = Seq::empty();
        proof {
            lemma_akids_list(self.ast, id, items@);
            super::lemma_grow_refl(self.nodes@);
            lemma_picks_empty(self.ast, self.ir_of@, self.nodes@.len() as int, id, self.nodes@.len() as int);
        }
        let start = node.span.start;
        let mut out: Vec<NodeId> = try_with_capacity(items.len(), start)?;
        proof {
            assert(out@ =~= Seq::<NodeId>::empty());
        }
        let mut k: usize = 0;
        while k < items.len()
            invariant
                forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j]).spec_index() < self.nodes@.len(),
                super::grow(b0.nodes@, self.nodes@),
                self.ir_of@ == b0.ir_of@,
                av == avail(b0.ast, b0.nodes@, b0.ir_of@, id),
                akids(b0.ast, id) == items@,
                out@.len() == k && sl.len() == k,
                forall|j: int| 0 <= j < k ==> #[trigger] sl[j] == j,
                av ==> picks(b0.ast, b0.ir_of@, b0.nodes@.len() as int, id, out@, sl, self.nodes@.len() as int),
                self.ok(),
                self.nodes@.len() >= old(self).nodes@.len(),
                old(self).keeps(&*self),
                k <= items@.len(),
                b0 == *old(self),
                ready == b0.alt_ready(items@),
                ready ==> *self == b0 && out@.len() == k && forall|j: int|
                    0 <= j < k ==> #[trigger] out@[j] == b0.ir_of@[items@[j].spec_index() as int]->Some_0,
                m.p == old(m).p && m.e == old(m).e,
                m.n == old(m).n + k,
            decreases items@.len() - k,
        {
            proof {
                m.n = m.n + 1;
                if ready {
                    assert(self.has_lowered(items@[k as int]));
                }
            }
            let ghost bc = *self;
            let ir = self.child(items[k])?;
            proof {
                if av {
                    lemma_picks_child(b0.ast, b0.nodes@, b0.ir_of@, id, out@, sl, bc.nodes@, self.nodes@, ir, k as int);
                }
                lemma_child_grow(b0.ir_of@, bc.nodes@, self.nodes@, items@[k as int], ir);
                super::lemma_grow_trans(b0.nodes@, bc.nodes@, self.nodes@);
            }
            try_push(&mut out, ir, start)?;
            proof {
                sl = sl.push(k as int);
            }
            k += 1;
        }
        proof {
            if av {
                lemma_kind_picks(b0.ast, b0.nodes@, b0.ir_of@, self.nodes@, id, NodeKind::Alternation(out), sl);
            }
        }
        Ok(NodeKind::Alternation(out))
    }

    /// Adds the node `exit` lowered and records it: a deferred reference
    /// error, an empty class, a class shape, and the AST node's IR node.
    /// Its own function, out of `exit`, to keep that one within Verus's
    /// resource limit.
    fn add_lowered(
        &mut self,
        id: ast::NodeId,
        node: &ast::Node,
        kind: NodeKind,
        start: usize,
    ) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
            super::children_below(&kind, old(self).nodes@.len() as int),
            super::kind_sets_wf(&kind),
        ensures
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            r is Ok && old(self).node_error is None && !empty_class(node) ==> old(self).pushed(&*final(self), id, node, kind),
            r is Ok ==> old(self).nodes@.len() <= usize::MAX,
            r is Ok ==> final(self).nodes@.len() == old(self).nodes@.len() + 1 && final(self).nodes@.drop_last() == old(self).nodes@
                && final(self).nodes@.last().kind == kind && id.spec_index() < old(self).ir_of@.len() && final(self).ir_of@
                == old(self).ir_of@.update(id.spec_index() as int, Some(NodeId::spec_new(old(self).nodes@.len() as usize))),
            old(self).node_error is None && !empty_class(node) && id.spec_index() < old(self).ir_of@.len()
                ==> crate::subset::heap_only(r),
    {
        proof {
            reveal(Builder::same_rest);
            reveal(Builder::same_but_shapes);
            reveal(Builder::pushed);
        }
        let ghost b0 = *self;
        let ghost simple = self.node_error is None && !empty_class(node);
        let ir = self.add(kind, node)?;
        proof {
            NodeId::lemma_index_max(ir);
        }
        let ghost b1 = *self;
        if let Some(e) = self.node_error.take() {
            try_push(&mut self.bad_refs, (ir, e), start)?;
        }
        if let ast::NodeKind::Class(c) = &node.kind {
            if c.items.is_empty() && !c.negated {
                try_push(&mut self.empty_classes, ir, start)?;
            }
            if c.items.is_empty() && self.node_shape.is_none() {
                self.node_shape = Some(ClassShape::Empty);
            }
        }
        if let Some(shape) = self.node_shape.take() {
            try_push(&mut self.class_shapes, (ir, shape), start)?;
        }
        let ghost b2 = *self;
        proof {
            if simple {
                assert(*self == Builder { node_shape: None, class_shapes: self.class_shapes, ..b1 });
                assert(self.class_shapes@ =~= b0.shapes_after());
            }
        }
        let r = self.set_lowered(id, ir);
        proof {
            if simple && r is Ok {
                assert(self.nodes@ =~= b1.nodes@);
                assert(b1.nodes@.drop_last() =~= b0.nodes@);
                assert(self.class_shapes == b2.class_shapes);
                assert(*self == Builder {
                    nodes: self.nodes,
                    ir_of: self.ir_of,
                    node_shape: self.node_shape,
                    class_shapes: self.class_shapes,
                    ..b0
                });
            }
        }
        r
    }

    fn set_lowered(&mut self, id: ast::NodeId, ir: NodeId) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
            ir.spec_index() < old(self).nodes@.len(),
        ensures
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            r is Ok ==> final(self).ir_of@ == old(self).ir_of@.update(id.spec_index() as int, Some(ir))
                && final(self).nodes@ == old(self).nodes@ && old(self).same_rest(&*final(self)),
            id.spec_index() < old(self).ir_of@.len() ==> r is Ok,
            r is Ok ==> id.spec_index() < old(self).ir_of@.len(),
    {
        proof {
            reveal(Builder::same_rest);
        }
        let slot = self.ir_of.get_mut(id.index()).ok_or_else(internal)?;
        *slot = Some(ir);
        Ok(())
    }

    /// [`literal`](Self::literal) of the literal node `node`, as
    /// [`lowered_kind`](Self::lowered_kind) reads it for an item of a
    /// sequence. Its own function, out of `exit_kind`, to keep that one
    /// within Verus's resource limit.
    fn literal_of(&mut self, node: &ast::Node, c: u32, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Result<
        NodeKind,
        ParseError,
    >)
        requires
            old(self).ok(),
            node.kind == ast::NodeKind::Literal(c),
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            r matches Ok(k) ==> super::kids(&k).len() == 0,
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            crate::subset::ast_item(node) && old(self).lit_ready(node) ==> {
                &&& crate::subset::heap_only(r)
                &&& r matches Ok(k) ==> crate::subset::lit_lowered(k, c, node.options.compile)
                &&& *final(self) == *old(self)
            },
            final(st).n <= old(st).n + 257,
    {
        self.literal(c, node.options, node.span.start, Tracked(st))
    }

    /// A literal. PW6 (#1168): a caseless [`case::locale_char`]'s call
    /// into [`case::lcc_others`], a step, and its rounds (the `lcc`
    /// table's 256 entries), or else the call into [`case::other_cases`],
    /// a step, and its rounds (at most 43), are counted on `st`.
    // `len() != 0`, not `is_empty()`, which has no specification.
    #[allow(clippy::len_zero)]
    fn literal(
        &mut self,
        c: u32,
        options: OptionBits,
        offset: usize,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            r matches Ok(k) ==> super::kids(&k).len() == 0,
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            final(st).n <= old(st).n + 257,
            0x20 <= c < 0x80 && options.compile & opt::CASELESS == 0 ==> r == Ok::<NodeKind, ParseError>(NodeKind::Literal(c))
                && *final(self) == *old(self),
            0x20 <= c < 0x80 && (options.compile & opt::CASELESS != 0 ==> options.compile & opt::UTF == 0 && options.compile
                & opt::UCP == 0 && old(self).classes.tables.block() is None) ==> {
                &&& crate::subset::heap_only(r)
                &&& r matches Ok(k) ==> crate::subset::lit_lowered(k, c, options.compile)
                &&& *final(self) == *old(self)
            },
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
    {
        if c == 0x0a || c == 0x0d {
            self.facts.has_cr_or_lf = true;
        }
        if options.compile & opt::CASELESS != 0 {
            proof {
                let o = options.compile;
                assert(o & 0x0008_0000u32 == 0 && o & 0x0002_0000u32 == 0 ==> o & (0x0008_0000u32 | 0x0002_0000u32) == 0)
                    by (bit_vector);
            }
            let others = if case::locale_char(c, options, self.classes.tables) {
                proof {
                    st.n = st.n + 1;
                }
                case::lcc_others(c, self.classes.tables, offset, Tracked(st))?
            } else {
                proof {
                    st.n = st.n + 1;
                }
                case::other_cases(c, options, self.classes.tables, self.classes.width, offset, Tracked(st))?
            };
            if others.len() != 0 {
                let Some(others) = crate::room::try_boxed(others) else {
                    return Err(heap_failed());
                };
                return Ok(NodeKind::CaselessLiteral(CaselessChar { c, others }));
            }
        }
        Ok(NodeKind::Literal(c))
    }

    /// A class: as upstream, a positive class of one character is that
    /// character, unless it is from `META_END` (32-bit only), which
    /// upstream's optimization skips. Its own function, out of `exit`, to
    /// keep that one within Verus's resource limit.
    fn class_or_literal(
        &mut self,
        id: ast::NodeId,
        c: &ast::Class,
        options: OptionBits,
        start: usize,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind == ast::NodeKind::Class(*c),
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            r matches Ok(k) ==> super::kids(&k).len() == 0,
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(st).n <= old(st).n + leaf() + class::class_cost(
                old(self).ast.nodes@,
                old(self).ast.nodes@[id.spec_index() as int],
            ),
            ({
                let node = old(self).ast.nodes@[id.spec_index() as int];
                old(self).class_ready(id, &node) && node.kind == ast::NodeKind::Class(*c) && crate::subset::ast_item(&node)
                    && old(self).node_shape is None ==> {
                    &&& crate::subset::heap_only(r)
                    &&& r matches Ok(k) ==> crate::subset::ir_item(&k) && crate::subset::tok_of(k) == crate::subset::ast_item_tok(&node)
                    &&& r matches Ok(k) ==> (k matches NodeKind::Class(s) ==> crate::subset::ascii_set(&*s))
                    &&& r is Ok ==> old(self).shaped(&*final(self))
                    &&& r is Ok ==> final(self).node_shape == class::lit_shape(old(self).ast, id)
                }
            }),
            ({
                let node = old(self).ast.nodes@[id.spec_index() as int];
                old(self).class_ready(id, &node) && node.kind == ast::NodeKind::Class(*c) && crate::subset::ast_not(&node)
                    && old(self).node_shape is None ==> {
                    &&& crate::subset::heap_only(r)
                    &&& r matches Ok(k) ==> (k matches NodeKind::Class(s) && crate::subset::not_ranges(&*s) && s.ranges@[0].0
                        == crate::subset::item_char(c.items@[0]))
                    &&& r is Ok ==> old(self).shaped(&*final(self))
                    &&& r is Ok ==> final(self).node_shape == class::lit_shape(old(self).ast, id)
                }
            }),
    {
        proof {
            reveal(Builder::shaped);
            let node = self.ast.nodes@[id.spec_index() as int];
            if self.class_ready(id, &node) && node.kind == ast::NodeKind::Class(*c) && crate::subset::ast_item(&node) {
                class::lemma_item_lit_class(self.ast, id, self.classes.width);
                if !c.negated && c.items@.len() == 2 && c.items@[0] is Literal && c.items@[1] is Literal {
                    assert(crate::subset::good_item(c.items@[0]));
                    assert(crate::subset::good_item(c.items@[1]));
                    assert(crate::subset::pair_shape(class::lit_shape(self.ast, id)->Some_0));
                }
                assert(!crate::subset::not_class(*c));
            }
            if self.class_ready(id, &node) && node.kind == ast::NodeKind::Class(*c) && crate::subset::ast_not(&node) {
                crate::subset::lemma_ast_not(&node);
                class::lemma_not_lit_class(self.ast, id, self.classes.width);
                assert(crate::subset::not_shape(class::lit_shape(self.ast, id)->Some_0));
            }
        }
        let single = if c.items.len() == 1 && !c.negated {
            match c.items.first() {
                Some(ClassItem::Literal(ch)) => {
                    if *ch < class::META_END {
                        Some(*ch)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(ch) = single {
            return self.literal(ch, options, start, Tracked(st));
        }
        let pair = self.locale_pair(c, options, start, Tracked(st));
        proof {
            // A character from 128 is no item of the verified subset.
            if !(pair == Ok::<Option<u32>, ParseError>(None)) {
                assert(!crate::subset::good_item(c.items@[0]));
            }
        }
        if let Some(ch) = pair? {
            let caseless = OptionBits {
                compile: options.compile | opt::CASELESS,
                extra: options.extra,
            };
            return self.literal(ch, caseless, start, Tracked(st));
        }
        let ghost b0 = *self;
        let r = self.class(id, Tracked(st));
        proof {
            let node = b0.ast.nodes@[id.spec_index() as int];
            if b0.class_ready(id, &node) && node.kind == ast::NodeKind::Class(*c) && crate::subset::ast_not(&node) && b0.node_shape is None {
                if let Ok(NodeKind::Class(set)) = &r {
                    let ch = crate::subset::item_char(c.items@[0]);
                    assert(c.items@ == seq![ClassItem::Literal(ch)]);
                    assert forall|x: u32| #[trigger] crate::subset::set_chars(&**set).contains(x) == (x != ch) by {
                        assert(class::lit_class_members(b0.ast, id).contains(x) == crate::subset::class_view_of(c.items@, true).contains(x));
                        if crate::subset::class_has(c.items@, 1, x as int) {
                            let j = choose|j: int| 0 <= j < 1 && #[trigger] crate::subset::item_has(c.items@[j], x as int);
                            assert(j == 0);
                        }
                        if x == ch {
                            assert(crate::subset::item_has(c.items@[0], x as int));
                        }
                    }
                    assert(set.negated) by {
                        assert(crate::subset::set_chars(&**set).contains(256u32));
                        if super::covers(set.ranges@, 256) {
                            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] super::in_range(set.ranges@[k], 256);
                        }
                    }
                    crate::subset::lemma_not_ranges(&**set, ch);
                }
            }
        }
        r
    }

    /// The first character of `c` if it is a positive class of two that
    /// lowers to that character matched caselessly ([`case::locale_pair`]).
    /// PW6 (#1168): the call into [`case::locale_pair`], a step, and its
    /// rounds, counted on `st`.
    fn locale_pair(&self, c: &ast::Class, options: OptionBits, start: usize, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r:
        Result<Option<u32>, ParseError>)
        ensures
            final(st).n <= old(st).n + 258,
            r matches Ok(Some(x)) ==> c.items@[0] == ClassItem::Literal(x),
            // Anything but no pair only for a class whose first character
            // is from 128, which is no item of the verified subset.
            !(r == Ok::<Option<u32>, ParseError>(None)) ==> c.items@.len() == 2
                && (c.items@[0] matches ClassItem::Literal(x) && 0x80 <= x < 0x100),
    {
        if c.negated || c.items.len() != 2 {
            return Ok(None);
        }
        let (first, second) = match (&c.items[0], &c.items[1]) {
            (ClassItem::Literal(a), ClassItem::Literal(b)) => (*a, *b),
            _ => return Ok(None),
        };
        proof {
            st.n = st.n + 1;
        }
        if case::locale_pair(first, second, options, self.classes.tables, start, Tracked(st))? {
            Ok(Some(first))
        } else {
            Ok(None)
        }
    }

    // In a z3 instance of its own: in the module's shared one, the
    // builder's equality takes it past its resource limit.
    #[verifier::spinoff_prover]
    fn class(&mut self, id: ast::NodeId, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind is Class || old(self).ast.nodes@[id.spec_index()
                as int].kind is ClassSetOp,
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            r matches Ok(k) ==> super::kids(&k).len() == 0,
            final(st).n <= old(st).n + class::class_cost(old(self).ast.nodes@, old(self).ast.nodes@[id.spec_index() as int]),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            class::lit_class(old(self).ast, id, old(self).classes.width) && old(self).node_shape is None ==> {
                &&& crate::subset::heap_only(r)
                &&& r matches Ok(k) ==> crate::subset::ir_class(&k) && (k matches NodeKind::Class(set)
                    && crate::subset::set_chars(&*set) == class::lit_class_members(old(self).ast, id)
                    && crate::subset::ascii_set(&*set))
                &&& r is Ok ==> *final(self) == (Builder { node_shape: class::lit_shape(old(self).ast, id), ..*old(self) })
            },
    {
        let ghost lit = class::lit_class(self.ast, id, self.classes.width) && self.node_shape is None;
        let ghost b0 = *self;
        proof {
            // The call.
            st.n = st.n + 1;
        }
        let lowered = class::class(self.ast, id, &mut self.classes, Tracked(st))?;
        if lowered.has_property {
            self.facts.has_property_or_grapheme = true;
        }
        // A negated one-character class is upstream's OP_NOT, which does
        // not set PCRE2_HASCRORLF.
        let not_char = matches!(
            lowered.shape,
            Some(ClassShape::Literals { second: None, .. })
        );
        if lowered.has_cr_or_lf && !not_char {
            self.facts.has_cr_or_lf = true;
        }
        self.node_shape = lowered.shape;
        proof {
            if lit {
                assert(self.classes == b0.classes);
                assert(*self == Builder { node_shape: class::lit_shape(b0.ast, id), ..b0 });
                class::lemma_lit_class_chars(&lowered.set, b0.ast, id);
                class::lemma_lit_ascii(&lowered.set, b0.ast, id, b0.classes.width);
            }
        }
        Ok(NodeKind::Class(Box::new(lowered.set)))
    }

    fn char_type(
        &mut self,
        t: CharType,
        options: OptionBits,
        offset: usize,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            r matches Ok(k) ==> super::kids(&k).len() == 0,
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            final(st).n <= old(st).n + ctype(),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            t == CharType::Digit && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0
                && old(self).classes.tables.block() is None && old(self).classes.width == Width::W8 ==> {
                &&& crate::subset::heap_only(r)
                &&& r matches Ok(k) ==> k matches NodeKind::Class(set) && crate::subset::dig_ranges(&*set)
                &&& r is Ok ==> *final(self) == Builder { node_shape: Some(ClassShape::Type(CharType::Digit)), ..*old(self) }
            },
    {
        Ok(match t {
            CharType::Newline => NodeKind::AnyNewline,
            CharType::NotNewline => NodeKind::AnyNotNewline,
            CharType::ExtendedGrapheme => {
                self.facts.has_property_or_grapheme = true;
                NodeKind::ExtendedGrapheme
            }
            CharType::CodeUnit => {
                self.facts.has_code_unit = true;
                NodeKind::AnyCodeUnit
            }
            _ => {
                // The call's step and its work (#1168).
                proof {
                    st.n = st.n + 1;
                }
                match class::char_type(t, options, &mut self.classes, offset, Tracked(st))? {
                    Some(set) => {
                        self.node_shape = Some(ClassShape::Type(t));
                        NodeKind::Class(Box::new(set))
                    }
                    None => return Err(internal()),
                }
            },
        })
    }

    fn assertion(&mut self, a: Assertion, node: &ast::Node, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Result<
        NodeKind,
        ParseError,
    >)
        requires
            old(self).ok(),
        ensures
            final(st).n <= old(st).n + ctype(),
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            node.kind == ast::NodeKind::Assertion(a) && crate::subset::ast_anc(node) ==> r == Ok::<NodeKind, ParseError>(
                NodeKind::Assertion(crate::subset::ast_anc_of(*node)),
            ) && *final(self) == *old(self),
            r matches Ok(k) ==> super::tree(old(self).nodes@) ==> kind_fresh(old(self).nodes@, old(self).ir_of@, final(self).nodes@, final(self).ir_of@, k),
    {
        let options = node.options.compile;
        proof {
            if super::tree(self.nodes@) {
                assert forall|an: Anchor| #[trigger] kind_fresh(self.nodes@, self.ir_of@, self.nodes@, self.ir_of@, NodeKind::Assertion(an)) by {
                    lemma_kind_fresh_none(self.nodes@, self.ir_of@, NodeKind::Assertion(an));
                }
            }
        }
        Ok(NodeKind::Assertion(match a {
            Assertion::StartLine if options & opt::MULTILINE != 0 => Anchor::CircMultiline {
                alt_circumflex: options & opt::ALT_CIRCUMFLEX != 0,
            },
            Assertion::StartLine => Anchor::Circ,
            Assertion::EndLine if options & opt::MULTILINE != 0 => Anchor::DollarMultiline,
            Assertion::EndLine => Anchor::Dollar {
                endonly: options & opt::DOLLAR_ENDONLY != 0,
            },
            Assertion::StartSubject => Anchor::SubjectStart,
            Assertion::EndSubjectOrNewline => Anchor::SubjectEndOrNewline,
            Assertion::EndSubject => Anchor::SubjectEnd,
            Assertion::WordBoundary => Anchor::WordBoundary { negated: false },
            Assertion::NotWordBoundary => Anchor::WordBoundary { negated: true },
            Assertion::StartMatch => Anchor::MatchStart,
            // As upstream: [[:<:]] is \b(?=\w) and [[:>:]] is \b(?<=\w),
            // the lookaround's \w Unicode under UCP (#1743).
            Assertion::PosixWordStart => return self.posix_word(node, LookDirection::Ahead, Tracked(st)),
            Assertion::PosixWordEnd => return self.posix_word(node, LookDirection::Behind, Tracked(st)),
        }))
    }

    fn posix_word(
        &mut self,
        node: &ast::Node,
        direction: LookDirection,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(st).n <= old(st).n + ctype(),
            r matches Ok(k) ==> super::tree(old(self).nodes@) ==> kind_fresh(old(self).nodes@, old(self).ir_of@, final(self).nodes@, final(self).ir_of@, k),
    {
        let ghost n0 = self.nodes@;
        let boundary = self.add(
            NodeKind::Assertion(Anchor::WordBoundary { negated: false }),
            node,
        )?;
        // The call's step and its work (#1168).
        proof {
            st.n = st.n + 1;
        }
        // Under UCP upstream's lookaround tests the Unicode word property
        // whatever PCRE2_EXTRA_ASCII_BSW says (#1743); only the `\b`
        // follows it. Without UCP the word test is ASCII either way.
        let word_options = if node.options.compile & opt::UCP != 0 {
            OptionBits { compile: node.options.compile, extra: node.options.extra & !xopt::ASCII_BSW }
        } else {
            node.options
        };
        let word = class::char_type(
            CharType::Word,
            word_options,
            &mut self.classes,
            node.span.start,
            Tracked(st),
        )?
        .ok_or_else(internal)?;
        let ghost n1 = self.nodes@;
        let word = self.add(NodeKind::Class(Box::new(word)), node)?;
        let ghost n2 = self.nodes@;
        proof {
            assert(super::below_all(n2));
        }
        try_push(
            &mut self.class_shapes,
            (word, ClassShape::Type(CharType::Word)),
            node.span.start,
        )?;
        if direction == LookDirection::Behind {
            self.facts.has_lookbehind = true;
        }
        let look = self.add(
            NodeKind::Lookaround(Box::new(Lookaround {
                direction,
                negated: false,
                atomic: true,
                child: word,
                length: None,
                branches: Box::default(),
                empty_body: false,
            })),
            node,
        )?;
        let out = try_two(boundary, look, node.span.start)?;
        proof {
            if super::tree(n0) {
                assert(super::below_all(n0));
                assert(n1.drop_last() =~= n0);
                assert(n2.drop_last() =~= n1);
                assert(self.nodes@.drop_last() =~= n2);
                assert(super::kids(&n1.last().kind).len() == 0);
                assert(super::kids(&n2.last().kind).len() == 0);
                lemma_posix_fresh(n0, n1, n2, self.nodes@, self.ir_of@, boundary, word, look, NodeKind::Concat(out));
            }
        }
        Ok(NodeKind::Concat(out))
    }

    /// A quantifier: `PCRE2_UNGREEDY` swaps greedy and lazy, a
    /// quantified `(*ACCEPT)` is wrapped in a group, and a quantified
    /// `[[:<:]]` or `[[:>:]]` repeats its lookaround only. Its
    /// own function, out of `exit`, to keep that one within Verus's
    /// resource limit; in a z3 instance of its own for the forest shape's
    /// ghost tracking.
    #[verifier::spinoff_prover]
    fn repeat(
        &mut self,
        Ghost(id): Ghost<ast::NodeId>,
        r: &ast::Repeat,
        options: OptionBits,
        node: &ast::Node,
        Tracked(st): Tracked<&mut crate::sort::Steps>,
    ) -> (res: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind == ast::NodeKind::Repeat(*r),
        ensures
            res matches Ok(k) ==> super::kind_sets_wf(&k),
            // The forest shape: the item's node, or nodes added for it.
            res matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                Some(k),
            ),
            res matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(st).n <= old(st).n + leaf(),
            old(self).has_lowered(r.child) && r.child.spec_index() < old(self).ast.nodes@.len()
                && (crate::subset::ast_item(&old(self).ast.nodes@[r.child.spec_index() as int]) || crate::subset::ast_dig(
                &old(self).ast.nodes@[r.child.spec_index() as int],
            ) || crate::subset::ast_not(&old(self).ast.nodes@[r.child.spec_index() as int])
                || old(self).ast.nodes@[r.child.spec_index() as int].kind is Group) ==> {
                &&& res == Ok::<NodeKind, ParseError>(NodeKind::Repeat(Repeat {
                    child: old(self).ir_of@[r.child.spec_index() as int]->Some_0,
                    min: r.min,
                    max: r.max,
                    greed: crate::subset::rep_greed(r.greed, options.compile),
                }))
                &&& *final(self) == *old(self)
            },
    {
        let mut greed = r.greed;
        if options.compile & opt::UNGREEDY != 0 {
            greed = match greed {
                Greed::Greedy => Greed::Lazy,
                Greed::Lazy => Greed::Greedy,
                Greed::Possessive => Greed::Possessive,
            };
        }
        let ghost b0 = *self;
        let ghost av = avail(self.ast, self.nodes@, self.ir_of@, id);
        let ghost n0 = self.nodes@;
        let ghost ir0 = self.ir_of@;
        proof {
            lemma_akids_one(b0.ast, id);
        }
        let mut child = self.child(r.child)?;
        proof {
            if av {
                lemma_cand_child(b0.ast, n0, ir0, id, self.nodes@, child);
            }
        }
        // Upstream wraps a quantified (*ACCEPT) (with the (*MARK)
        // of its name) in a non-capturing group before it compiles
        // anything, so every later pass sees `(?:(*ACCEPT))?`.
        if let Some(
            verb @ ast::Node {
                kind:
                    ast::NodeKind::Verb(ast::Verb {
                        kind: VerbKind::Accept,
                        ..
                    }),
                ..
            },
        ) = self.ast.get(r.child)
        {
            let ghost c1 = self.nodes@;
            let ghost x1 = child;
            child = self.add(NodeKind::Group(child), verb)?;
            proof {
                if av {
                    lemma_rframe_link(b0.ast, n0, ir0, id, c1, Node { kind: NodeKind::Group(x1), span: verb.span, options: verb.options }, x1);
                }
            }
        }
        // Upstream matches a repeated caseless character through `fcc`,
        // but keeps the first of `{1,n}` as the unrepeated character
        // (`OP_CHARI`, then `OP_UPTOI`); see `case::locale_char`.
        if !(r.min == 1 && matches!(r.max, Some(1))) && !matches!(r.max, Some(0)) {
            if let Some(body) = self.locale_repeat(r.child, Tracked(st))? {
                let from = self.ast.get(r.child).ok_or_else(internal)?;
                let ghost c2 = self.nodes@;
                let again = self.add(body, from)?;
                proof {
                    if av {
                        super::lemma_kids_below(&body, 0);
                        assert(super::kids(&body).len() == 0) by {
                            if super::kids(&body).len() > 0 {
                                assert(super::kids(&body)[0].spec_index() < 0);
                            }
                        };
                        super::lemma_grow_push(c2, Node { kind: body, span: from.span, options: from.options });
                        lemma_rframe_grow(b0.ast, n0, ir0, id, c2, self.nodes@);
                    }
                }
                if r.min == 1 {
                    if let Some(n) = r.max {
                        let ghost c3 = self.nodes@;
                        let rest = self.add(
                            NodeKind::Repeat(Repeat {
                                child: again,
                                min: 0,
                                max: Some(n - 1),
                                greed,
                            }),
                            node,
                        )?;
                        let out = try_two(child, rest, node.span.start)?;
                        proof {
                            if av {
                                lemma_rframe_link(
                                    b0.ast,
                                    n0,
                                    ir0,
                                    id,
                                    c3,
                                    Node {
                                        kind: NodeKind::Repeat(Repeat { child: again, min: 0, max: Some((n - 1) as u32), greed }),
                                        span: node.span,
                                        options: node.options,
                                    },
                                    again,
                                );
                                assert(super::kids(&NodeKind::Concat(out)) == seq![child, rest]);
                                lemma_kind_of(b0.ast, n0, ir0, id, self.nodes@, NodeKind::Concat(out));
                            }
                        }
                        return Ok(NodeKind::Concat(out));
                    }
                }
                child = again;
            }
        }
        proof {
            if av {
                assert(cand(b0.ast, n0, ir0, id, self.nodes@, child));
                assert(rframe(b0.ast, n0, ir0, id, self.nodes@));
            }
        }
        let repeat = Repeat {
            child,
            min: r.min,
            max: r.max,
            greed,
        };
        // (a `match` on `map` of the child's kind)
        let posix_word = match self.ast.get(r.child) {
            Some(n) => matches!(
                n.kind,
                ast::NodeKind::Assertion(Assertion::PosixWordStart | Assertion::PosixWordEnd)
            ),
            None => false,
        };
        if posix_word {
            let ghost cp = self.nodes@;
            proof {
                if av {
                    lemma_rframe_tree(b0.ast, n0, ir0, id, cp);
                }
            }
            let k = self.repeat_posix_word(repeat, node)?;
            proof {
                if av {
                    let ks = super::kids(&k);
                    lemma_rframe_frees(b0.ast, n0, ir0, id, cp, self.nodes@);
                    lemma_rframe_taken(b0.ast, n0, ir0, id, cp, ks[0].spec_index() as int);
                    lemma_kind_of(b0.ast, n0, ir0, id, self.nodes@, k);
                }
            }
            Ok(k)
        } else {
            proof {
                if av {
                    assert(super::kids(&NodeKind::Repeat(repeat)) == seq![child]);
                    lemma_kind_of(b0.ast, n0, ir0, id, self.nodes@, NodeKind::Repeat(repeat));
                }
            }
            Ok(NodeKind::Repeat(repeat))
        }
    }

    /// What AST node `id` lowers to under a quantifier when that differs
    /// from what it lowers to alone: a caseless character that
    /// [`case::locale_char`] takes through `lcc` alone and `fcc` repeated
    /// (written as a literal, as a caseless class of it alone, or as a
    /// class of it and its `fcc`, [`Self::locale_pair`]), whose `lcc`
    /// partners are not its `fcc` one. PW6 (#1168): the calls into
    /// [`case::locale_pair`] and [`case::lcc_others`], a step each, and
    /// their rounds, counted on `m` (at most [`leaf`]).
    // `len() != 0`, not `is_empty()`, which has no specification.
    #[allow(clippy::len_zero)]
    fn locale_repeat(&self, id: ast::NodeId, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Result<
        Option<NodeKind>,
        ParseError,
    >)
        ensures
            final(st).n <= old(st).n + leaf(),
            r matches Ok(Some(k)) ==> super::children_below(&k, 0),
            r matches Ok(Some(k)) ==> super::kind_sets_wf(&k),
            !(r == Ok::<Option<NodeKind>, ParseError>(None)) ==> {
                &&& id.spec_index() < self.ast.nodes@.len()
                &&& !crate::subset::ast_item(&self.ast.nodes@[id.spec_index() as int])
                &&& !crate::subset::ast_dig(&self.ast.nodes@[id.spec_index() as int])
                &&& !crate::subset::ast_not(&self.ast.nodes@[id.spec_index() as int])
                &&& !(self.ast.nodes@[id.spec_index() as int].kind is Group)
            },
    {
        proof {
            if id.spec_index() < self.ast.nodes@.len() {
                crate::subset::lemma_ast_not(&self.ast.nodes@[id.spec_index() as int]);
            }
        }
        let Some(node) = self.ast.get(id) else {
            return Ok(None);
        };
        let options = node.options;
        let caseless = options.compile & opt::CASELESS != 0;
        let c = match &node.kind {
            ast::NodeKind::Literal(c) if caseless => *c,
            ast::NodeKind::Class(cls) if caseless && !cls.negated && cls.items.len() == 1 => match &cls.items[0] {
                ClassItem::Literal(c) => *c,
                _ => return Ok(None),
            },
            ast::NodeKind::Class(cls) => {
                let pair = self.locale_pair(cls, options, node.span.start, Tracked(st));
                proof {
                    if !(pair == Ok::<Option<u32>, ParseError>(None)) {
                        assert(!crate::subset::good_item(cls.items@[0]));
                    }
                }
                match pair? {
                    Some(c) => c,
                    None => return Ok(None),
                }
            },
            _ => return Ok(None),
        };
        if !case::locale_char(c, options, self.classes.tables) {
            return Ok(None);
        }
        let offset = node.span.start;
        proof {
            st.n = st.n + 1;
        }
        let lcc = case::lcc_others(c, self.classes.tables, offset, Tracked(st))?;
        proof {
            st.n = st.n + 1;
        }
        let fcc = case::other_cases(c, options, self.classes.tables, self.classes.width, offset, Tracked(st))?;
        if lcc.len() == fcc.len() && (fcc.len() == 0 || (fcc.len() == 1 && lcc[0] == fcc[0])) {
            return Ok(None);
        }
        Ok(Some(if fcc.len() != 0 {
            let Some(others) = crate::room::try_boxed(fcc) else {
                return Err(heap_failed());
            };
            NodeKind::CaselessLiteral(CaselessChar { c, others })
        } else {
            NodeKind::Literal(c)
        }))
    }

    /// A quantified `[[:<:]]` or `[[:>:]]`. As upstream, the quantifier
    /// repeats the lookaround half of the rewrite only: `[[:>:]]*` is
    /// `\b(?<=\w)*`, so its `\b` is not optional. The sequence that
    /// [`Self::posix_word`] built becomes the repeat of its lookaround, and
    /// the result is a new sequence of the `\b` and that repeat, which keeps
    /// children before parents in the arena.
    fn repeat_posix_word(
        &mut self,
        repeat: Repeat,
        node: &ast::Node,
    ) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            repeat.child.spec_index() < old(self).nodes@.len(),
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            // The forest shape: the repeat takes the lookaround from the
            // sequence, whose boundary it frees, and the new sequence
            // links both.
            r matches Ok(k) ==> super::tree(old(self).nodes@) && super::free(old(self).nodes@, repeat.child.spec_index() as int) ==> {
                let ks = super::kids(&k);
                &&& super::tree(final(self).nodes@)
                &&& final(self).nodes@.len() == old(self).nodes@.len()
                &&& final(self).ir_of@ == old(self).ir_of@
                &&& forall|x: int| super::free(old(self).nodes@, x) ==> #[trigger] super::free(final(self).nodes@, x)
                &&& ks.len() == 2 && ks[1] == repeat.child
                &&& ks[0].spec_index() < old(self).nodes@.len() && ks[0].spec_index() != repeat.child.spec_index()
                &&& !super::free(old(self).nodes@, ks[0].spec_index() as int)
                &&& super::free(final(self).nodes@, ks[0].spec_index() as int)
                &&& super::free(final(self).nodes@, repeat.child.spec_index() as int)
            },
    {
        let mut repeat = repeat;
        let concat = repeat.child;
        let ghost c = concat.spec_index() as int;
        proof {
            assert(super::children_below(&self.nodes@[c].kind, c));
        }
        let ghost before = self.nodes@;
        let slot = self.nodes.get_mut(concat.index()).ok_or_else(internal)?;
        // Its two items (a `&[boundary, look]` pattern).
        let (boundary, look) = match &slot.kind {
            NodeKind::Concat(items) => {
                if items.len() != 2 {
                    return Err(internal());
                }
                match (items.first(), items.get(1)) {
                    (Some(&boundary), Some(&look)) => (boundary, look),
                    _ => return Err(internal()),
                }
            },
            _ => return Err(internal()),
        };
        repeat.child = look;
        slot.kind = NodeKind::Repeat(repeat);
        slot.span = node.span;
        slot.options = node.options;
        proof {
            assert(self.nodes@.len() == before.len());
            assert forall|k: int| 0 <= k < self.nodes@.len() implies super::children_below(&#[trigger] self.nodes@[k].kind, k) by {
                if k != c {
                    assert(self.nodes@[k] == before[k]);
                }
            }
        }
        let out = try_two(boundary, concat, node.span.start)?;
        proof {
            if super::tree(before) && super::free(before, c) {
                assert(self.nodes@ =~= before.update(c, self.nodes@[c]));
                assert(super::kids(&before[c].kind) == seq![boundary, look]);
                assert(super::kids(&self.nodes@[c].kind) == seq![look]);
                super::lemma_tree_drop_first(before, c, self.nodes@[c]);
                assert(super::kids(&before[c].kind)[0] == boundary);
                assert(!super::free(before, boundary.spec_index() as int));
                assert(super::kids(&NodeKind::Concat(out)) == seq![boundary, concat]);
            }
        }
        Ok(NodeKind::Concat(out))
    }

    // In a z3 instance of its own: in the module's shared one its cost
    // swings with what is verified before it.
    #[verifier::spinoff_prover]
    fn group(&mut self, id: ast::NodeId, g: &ast::Group, Tracked(m): Tracked<&mut Meter>) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(b) && *b == *g,
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            // The forest shape: the body's node.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                Some(k),
            ),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            (g.kind is NonCapture || g.kind is Capture) && old(self).has_lowered(g.child) ==> r == Ok::<NodeKind, ParseError>(
                old(self).grp_kind(id, g.kind is Capture, g.child),
            ) && *final(self) == *old(self),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + cbody(old(self).ast.nodes@, *g),
    {
        if let GroupKind::Conditional(_) = g.kind {
            return self.conditional(Ghost(id), g, Tracked(m));
        }
        let ghost b0 = *self;
        let child = self.child(g.child)?;
        proof {
            lemma_akids_one(b0.ast, id);
            if avail(b0.ast, b0.nodes@, b0.ir_of@, id) {
                lemma_picks_empty(b0.ast, b0.ir_of@, b0.nodes@.len() as int, id, b0.nodes@.len() as int);
                lemma_picks_child(b0.ast, b0.nodes@, b0.ir_of@, id, Seq::empty(), Seq::empty(), b0.nodes@, self.nodes@, child, 0);
            }
        }
        let kind = match &g.kind {
            GroupKind::Capture { .. } => match self.groups.get(id.index()).copied() {
                Some(group) if group > 0 => NodeKind::Capture { group, child },
                // An unnamed group under PCRE2_NO_AUTO_CAPTURE.
                _ => NodeKind::Group(child),
            },
            GroupKind::BranchReset => {
                self.facts.has_branch_reset = true;
                NodeKind::Group(child)
            }
            GroupKind::NonCapture | GroupKind::ScopedOptions(_) => NodeKind::Group(child),
            GroupKind::Atomic => NodeKind::Atomic(child),
            GroupKind::Lookaround {
                direction,
                negated,
                atomic,
            } => {
                if *direction == LookDirection::Behind {
                    self.facts.has_lookbehind = true;
                }
                let empty_body = fails_upstream(self.ast, id, *direction, *negated);
                NodeKind::Lookaround(Box::new(Lookaround {
                    direction: *direction,
                    negated: *negated,
                    atomic: *atomic,
                    child,
                    length: None,
                    branches: Box::default(),
                    empty_body,
                }))
            }
            GroupKind::ScanSubstring { .. } => match self.pending.pop() {
                Some(Pending::Scan(groups)) => NodeKind::ScanSubstring { groups, child },
                _ => return Err(internal()),
            },
            GroupKind::ScriptRun { atomic } => NodeKind::ScriptRun {
                atomic: *atomic,
                child,
            },
            GroupKind::Conditional(_) => return Err(internal()),
        };
        proof {
            if avail(b0.ast, b0.nodes@, b0.ir_of@, id) {
                assert(super::kids(&kind) =~= seq![child]);
                assert(Seq::<NodeId>::empty().push(child) =~= seq![child]);
                assert(Seq::<int>::empty().push(0) =~= seq![0int]);
                lemma_kind_picks(b0.ast, b0.nodes@, b0.ir_of@, self.nodes@, id, kind, seq![0int]);
            }
        }
        Ok(kind)
    }

    // In a z3 instance of its own: the forest shape's ghost gathering.
    #[verifier::spinoff_prover]
    fn conditional(&mut self, Ghost(id): Ghost<ast::NodeId>, g: &ast::Group, Tracked(m): Tracked<&mut Meter>) -> (r: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
            g.kind is Conditional,
            id.spec_index() < old(self).ast.nodes@.len(),
            old(self).ast.nodes@[id.spec_index() as int].kind matches ast::NodeKind::Group(b) && *b == *g,
        ensures
            r matches Ok(k) ==> super::kind_sets_wf(&k),
            // The forest shape: the branches', the assertion's and the
            // callout's nodes, one per slot, the third and later
            // branches' in an alternation added.
            r matches Ok(k) ==> avail(old(self).ast, old(self).nodes@, old(self).ir_of@, id) ==> kind_ok(
                old(self).ast,
                old(self).nodes@,
                old(self).ir_of@,
                final(self).nodes@,
                final(self).ir_of@,
                id,
                Some(k),
            ),
            r matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + cbody(old(self).ast.nodes@, *g),
    {
        let ghost b0 = *self;
        let ghost av = avail(self.ast, self.nodes@, self.ir_of@, id);
        let ghost acond = g.kind->Conditional_0;
        let ghost akn = akids(self.ast, id);
        let ghost mut ks: Seq<NodeId> = Seq::empty();
        let ghost mut sl: Seq<int> = Seq::empty();
        let ghost mut used: Set<int> = Set::empty();
        proof {
            lemma_akids_cond(self.ast, id, *g, acond);
            if av {
                lemma_cpicks_start(b0.ast, b0.nodes@, b0.ir_of@, id);
            }
        }
        let Some(Pending::Cond(cond)) = self.pending.pop() else {
            return Err(internal());
        };
        proof {
            let last = old(self).pending@.len() - 1;
            assert(old(self).pending@[last] == Pending::Cond(cond));
        }
        let body = self.ast.get(g.child).ok_or_else(internal)?;
        let single = [g.child];
        let branches: &[ast::NodeId] = match &body.kind {
            ast::NodeKind::Alternation(items) => items,
            _ => &single,
        };
        // Upstream checks the number of branches in its real compile pass,
        // at the running offset of the branch the group is in.
        let offset = self.offsets.last().copied().unwrap_or(0);
        let define = matches!(cond, PendingCond::Ready(Condition::Define));
        if define && branches.len() > 1 {
            self.defer_branch_error(codes::ERROR_DEFINE_TOO_MANY_BRANCHES, offset);
        } else if branches.len() > 2 {
            self.defer_branch_error(codes::ERROR_TOO_MANY_CONDITION_BRANCHES, offset);
        }
        let Some((&yes, rest)) = branches.split_first() else {
            return Err(internal());
        };
        let ghost nb = branches@.len() as int;
        proof {
            assert(branches@ == cbranches(b0.ast, g.child));
            assert(akn[0] == yes);
            assert(forall|j: int| 0 <= j < rest@.len() ==> #[trigger] rest@[j] == akn[1 + j]);
        }
        let ghost c0 = self.nodes@;
        let yes = self.child(yes)?;
        proof {
            if av {
                lemma_cpicks_child(b0.ast, b0.nodes@, b0.ir_of@, id, c0, self.nodes@, ks, sl, used, yes, 0);
                ks = ks.push(yes);
                sl = sl.push(0);
                used = used.insert(0);
            }
        }
        let no = if rest.is_empty() {
            None
        } else if rest.len() == 1 {
            let ghost c1 = self.nodes@;
            let n = self.child(rest[0])?;
            proof {
                if av {
                    lemma_cpicks_child(b0.ast, b0.nodes@, b0.ir_of@, id, c1, self.nodes@, ks, sl, used, n, 1);
                    ks = ks.push(n);
                    sl = sl.push(1);
                    used = used.insert(1);
                }
            }
            Some(n)
        } else {
            // Too many branches, an error recorded above: the others
            // become one alternation, which the lookbehind check measures
            // branch by branch as upstream does before it reports this.
                let mut out: Vec<NodeId> = Vec::new();
                let mut j: usize = 0;
                while j < rest.len()
                    invariant
                        forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j]).spec_index() < self.nodes@.len(),
                        yes.spec_index() < self.nodes@.len(),
                        self.ok(),
                        self.nodes@.len() >= old(self).nodes@.len(),
                        old(self).keeps(&*self),
                        j <= rest@.len(),
                        rest@.len() <= cbody(old(self).ast.nodes@, *g),
                        m.p == old(m).p && m.e == old(m).e,
                        m.n == old(m).n + j,
                        self.ir_of@ == b0.ir_of@,
                        b0.ast == self.ast,
                        av == avail(b0.ast, b0.nodes@, b0.ir_of@, id),
                        akn == akids(b0.ast, id),
                        forall|t: int| 0 <= t < rest@.len() ==> #[trigger] rest@[t] == akn[1 + t],
                        av ==> cpicks(b0.ast, b0.nodes@, b0.ir_of@, id, self.nodes@, ks, sl, used),
                        av ==> ks.len() == 1 + j && ks[0] == yes && out@ == ks.subrange(1, ks.len() as int),
                        av ==> forall|u: int| #[trigger] used.contains(u) ==> 0 <= u < 1 + j,
                        akn.len() >= nb && nb == 1 + rest@.len(),
                    decreases rest@.len() - j,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    let ghost cj = self.nodes@;
                    let ir = self.child(rest[j])?;
                    proof {
                        if av {
                            lemma_cpicks_child(b0.ast, b0.nodes@, b0.ir_of@, id, cj, self.nodes@, ks, sl, used, ir, 1 + j);
                            ks = ks.push(ir);
                            sl = sl.push(1 + j);
                            used = used.insert(1 + j);
                        }
                    }
                    try_push(&mut out, ir, body.span.start)?;
                    proof {
                        if av {
                            assert(out@ =~= ks.subrange(1, ks.len() as int));
                        }
                    }
                    j += 1;
                }
                let ghost ca = self.nodes@;
                let alt = self.add(NodeKind::Alternation(out), body)?;
                proof {
                    NodeId::lemma_index_max(alt);
                    if av {
                        lemma_cpicks_alt(b0.ast, b0.nodes@, b0.ir_of@, id, ca, ks, sl, used, 1, self.nodes@.last());
                        assert(self.nodes@ =~= ca.push(self.nodes@.last()));
                        ks = ks.subrange(0, 1).push(alt);
                        sl = sl.subrange(0, 1).push(sl[1]);
                    }
                }
                Some(alt)
        };
        let cond = match cond {
            PendingCond::Ready(c) => c,
            // The assertion and its callout are the group's own, children
            // it queued (`akids`).
            PendingCond::Assertion => match &g.kind {
                GroupKind::Conditional(ast::Condition::Assertion { callout, assertion }) => {
                    let callout = match callout {
                        Some(c) => {
                            let ghost cc = self.nodes@;
                            let x = self.child(*c)?;
                            proof {
                                if av {
                                    lemma_cpicks_child(b0.ast, b0.nodes@, b0.ir_of@, id, cc, self.nodes@, ks, sl, used, x, nb + 1);
                                    ks = ks.push(x);
                                    sl = sl.push(nb + 1);
                                    used = used.insert(nb + 1);
                                }
                            }
                            Some(x)
                        },
                        None => None,
                    };
                    let ghost cs = self.nodes@;
                    let assertion = self.child(*assertion)?;
                    proof {
                        if av {
                            lemma_cpicks_child(b0.ast, b0.nodes@, b0.ir_of@, id, cs, self.nodes@, ks, sl, used, assertion, nb);
                            ks = ks.push(assertion);
                            sl = sl.push(nb);
                            used = used.insert(nb);
                        }
                    }
                    Condition::Assertion { callout, assertion }
                },
                _ => return Err(internal()),
            },
        };
        let ghost gc = cond;
        let kind = NodeKind::Conditional(Box::new(Conditional {
            cond,
            yes,
            no,
        }));
        proof {
            if av {
                lemma_cond_kind(b0.ast, b0.nodes@, b0.ir_of@, id, self.nodes@, ks, sl, used, kind);
            }
        }
        Ok(kind)
    }

    fn recurse(
        &mut self,
        node: &ast::Node,
        r: &ast::Recurse,
        bracount: u32,
        Tracked(m): Tracked<&mut Meter>,
    ) -> (res: Result<NodeKind, ParseError>)
        requires
            old(self).ok(),
        ensures
            final(self).nodes@ == old(self).nodes@ && final(self).ir_of@ == old(self).ir_of@,
            res matches Ok(k) ==> super::kids(&k).len() == 0,
            res matches Ok(k) ==> super::kind_sets_wf(&k),
            res matches Ok(k) ==> super::children_below(&k, final(self).nodes@.len() as int),
            final(self).ok(),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            old(self).keeps(&*final(self)),
            final(m).p == old(m).p && final(m).e == old(m).e,
            final(m).n <= old(m).n + times(rlist(*r), 7 * old(self).names.spec_entries().len() + 4) + 2 * old(self).pattern@.len()
                + 3 * old(self).names.spec_entries().len() + 1,
    {
        self.facts.has_recursion = true;
        let span = node.span;
        let (group, offset) = match &r.target {
            // A call by a duplicated name calls its first group.
            Reference::Name(name) => {
                let (groups, error) = self.named(name, Tracked(m))?;
                self.node_error = error;
                (groups.first().copied().unwrap_or(0), name.offset)
            }
            target => {
                // Upstream records the offset after the number of (?n) or
                // the R of (?R), and after the closing delimiter of \g<n>.
                let offset = if self.pattern.get(span.start) == Some(&b'\\') {
                    span.end
                } else if self.pattern.get(span.start.saturating_add(2)) == Some(&b'R') {
                    span.start.saturating_add(3)
                } else {
                    self.digits_end(span.start.saturating_add(2), Tracked(m))
                };
                let (group, error) = self.group_number(target, bracount, true, offset)?;
                self.node_error = error;
                (group, offset)
            }
        };
        self.set_offset(offset);
        let returns = match &r.returns {
            Some(list) => {
                Some(self.group_list(list, bracount, span.start.saturating_add(1), false, Tracked(m))?)
            }
            None => None,
        };
        Ok(NodeKind::Recurse(Box::new(Recurse { group, returns })))
    }
}

/// `x` clamped to `usize::MAX`: where a group list's scan ends after
/// stepping to `x`, which `saturating_add` keeps in range (#1397).
spec fn sat_end(x: int) -> int {
    if x < usize::MAX {
        x
    } else {
        usize::MAX as int
    }
}

/// `10^k`: a `u32` has at most ten decimal digits ([`push_decimal`]).
spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        10 * pow10((k - 1) as nat)
    }
}

/// Whether some group of `groups` is not in `set` (`any` over
/// [`has_group`]).
fn any_unseen(set: &[u64], groups: &[u32], Tracked(m): Tracked<&mut Meter>) -> bool
    ensures
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + groups@.len(),
{
    let mut k: usize = 0;
    while k < groups.len()
        invariant
            k <= groups@.len(),
            m.p == old(m).p && m.e == old(m).e,
            m.n == old(m).n + k,
        decreases groups@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if !has_group(set, groups[k]) {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether group `g` is in the bit set `set`.
fn has_group(set: &[u64], g: u32) -> bool {
    let word = (g / 64) as usize;
    word < set.len() && (set[word] >> (g % 64)) & 1 != 0
}

/// Adds group `g` to the bit set `set`, growing it as needed.
fn add_group(set: &mut Vec<u64>, g: u32, offset: usize) -> Result<(), ParseError> {
    let word = (g / 64) as usize;
    if word >= set.len() {
        let extra = word - set.len() + 1;
        if crate::room::try_reserve_exact(set, extra).is_err() {
            return Err(ParseError {
                code: codes::ERROR_HEAP_FAILED,
                offset,
            });
        }
        crate::room::resize_within(set, word + 1, 0);
    }
    if word < set.len() {
        let w = set[word] | (1u64 << (g % 64));
        set.set(word, w);
    }
    Ok(())
}

/// [`number_in_text_order`] with a meter of its own: for the tests,
/// which compare it with the walk's numbering.
#[cfg_attr(not(test), allow(dead_code))]
fn number_in_text_order_alone(ast: &Ast, opts: &LowerOptions<'_>) -> Result<Option<(Numbering, Vec<usize>)>, ParseError> {
    let tracked mut m = Meter { n: 0, p: 0, e: 0 };
    number_in_text_order(ast, opts, Tracked(&mut m))
}

/// [`number_groups`] with a meter of its own, for the tests.
#[cfg_attr(not(test), allow(dead_code))]
fn number_groups_alone(walker: &mut Walker<'_>, ast: &Ast, opts: &LowerOptions<'_>) -> Result<Numbering, ParseError> {
    let tracked mut m = Meter { n: 0, p: 0, e: 0 };
    number_groups(walker, ast, opts, Tracked(&mut m))
}

/// Appends the decimal digits of `n`.
fn push_decimal(out: &mut Vec<u8>, n: u32, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), ParseError>)
    ensures
        r is Ok ==> final(out)@.len() > old(out)@.len(),
        r is Ok ==> final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        r is Ok ==> forall|i: int|
            old(out)@.len() <= i < final(out)@.len() ==> crate::parse::byte_is_digit(#[trigger] final(out)@[i]),
        crate::subset::heap_only(r),
        final(out)@.len() <= old(out)@.len() + 10,
        final(m).p == old(m).p && final(m).e == old(m).e,
        final(m).n <= old(m).n + 10,
 {
    let start = out.len();
    let mut n = n;
    // Ghost: the digits pushed, at most ten for a `u32`.
    let ghost mut c: nat = 0;
    proof {
        assert(pow10(10) == 10000000000) by (compute);
    }
    loop
        invariant_except_break
            c <= 9,
            (n as nat) < pow10((10 - c) as nat),
        invariant
            out@.len() >= start,
            start == old(out)@.len(),
            out@.subrange(0, start as int) == old(out)@,
            forall|i: int| start <= i < out@.len() ==> crate::parse::byte_is_digit(#[trigger] out@[i]),
            c <= 10,
            out@.len() == start + c,
            m.p == old(m).p && m.e == old(m).e,
            m.n == old(m).n + c,
        ensures
            out@.len() > start,
            start == old(out)@.len(),
            out@.subrange(0, start as int) == old(out)@,
            forall|i: int| start <= i < out@.len() ==> crate::parse::byte_is_digit(#[trigger] out@[i]),
            out@.len() <= start + 10,
            m.p == old(m).p && m.e == old(m).e,
            m.n <= old(m).n + 10,
        decreases n,
    {
        proof {
            m.n = m.n + 1;
        }
        try_push(out, b'0' + u8::try_from(n % 10).unwrap_or(0), 0)?;
        let ghost n0 = n as nat;
        n /= 10;
        proof {
            c = c + 1;
            let x = pow10((10 - c) as nat);
            assert(pow10((10 - (c - 1)) as nat) == 10 * x);
            assert((n as nat) < x) by (nonlinear_arith)
                requires
                    n0 < 10 * x,
                    n as nat == n0 / 10,
            ;
        }
        if n == 0 {
            break;
        }
        proof {
            if c == 10 {
                assert(pow10(0) == 1);
            }
        }
    }
    if let Some(digits) = out.get_mut(start..) {
        digits.reverse();
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::{ParseOptions, parse};

    /// The text-order numbering, where it answers, is the walk's.
    #[test]
    fn text_order_numbering_is_the_walks() {
        let patterns: &[(&str, u32)] = &[
            ("(a)(b(c))(d)", 0),
            ("(?<x>a)|(?<y>b)(?<z>c)", 0),
            ("(?(?=(a))(b)|(c))(d)", 0),
            ("(?(?C1)(?<=(a))(b))", 0),
            ("((?:(a)|b)(?>(c))(?=(d))(?<!(e)))*", 0),
            ("(?<n>a)(?<n>b)", opt::DUPNAMES),
            ("(a)(?:b)(c)", opt::NO_AUTO_CAPTURE),
            ("(?<a>x)(y)(?<b>z)", opt::NO_AUTO_CAPTURE),
            ("(?(DEFINE)(?<d>a))(?&d)", 0),
            ("(*scan_substring:(1)(a))(b)", 0),
            ("(?i)(a)(?-i:(b))(?x: (c) )", 0),
            ("[(](a)[)](b)", 0),
            ("\\Q(\\E(a)", 0),
            ("(a)(*:x)(b)", opt::AUTO_CALLOUT),
        ];
        for &(p, o) in patterns {
            let po = ParseOptions {
                options: o,
                ..ParseOptions::default()
            };
            let ast = parse(p.as_bytes(), &po).unwrap();
            let opts = LowerOptions::new(p.as_bytes());
            let (fast, numbered) = number_in_text_order_alone(&ast, &opts).unwrap().unwrap();
            let mut walker = Walker::new(&ast, &opts).unwrap();
            let slow = number_groups_alone(&mut walker, &ast, &opts).unwrap();
            assert_eq!(fast.groups, slow.groups, "{p}");
            assert_eq!(fast.names, slow.names, "{p}");
            assert_eq!(fast.captures, slow.captures, "{p}");
            assert_eq!(fast.dupnames, slow.dupnames, "{p}");
            assert!(numbered.iter().all(|&i| walker.visited[i]), "{p}");
        }
        // A branch reset needs the walk.
        let p = b"(?|(a)|(b))(c)";
        let ast = parse(p, &ParseOptions::default()).unwrap();
        assert!(
            number_in_text_order_alone(&ast, &LowerOptions::new(p))
                .unwrap()
                .is_none()
        );
    }
}
