//! The grouped direct emit's program is one the VM takes as it is
//! (verus/theorems/DE1.md, item 22): `gprog` of a pattern whose pieces are
//! pieces of a sequence is well formed and fits the position-register
//! table ([`lemma_gprog_wf`]), so the engine's tail verifies it without
//! checking it again, as it does the IR path's.

use crate::compile::gseq::{
    cpos, ecode, esize, galt, gcap, gcl, gclose, gcls, gcode, glits, gnc, gnl, gnr, gop, gopt,
    lemma_ecode_len, lemma_gcode_len, lemma_gcode_prefix, lemma_gnr_mono, lemma_gtables_len,
    lit_start, nxt, pchar, run_chars, wrap,
};
use crate::compile::subset::{tok_classes, tok_piece};
use crate::vm::verify::{MAX_CAPTURES, pos_regs_fit, wf};
use crate::vm::{CodeUnit, Inst, Program};
use cg_pcre2_syntax::subset::{GTok, Tok, ncap};
use vstd::prelude::*;

verus! {

/// Every piece among the elements of `es` before `n` is a piece of a
/// sequence ([`tok_piece`]).
pub(super) open spec fn gpieces(es: Seq<GTok>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> (#[trigger] es[i] matches GTok::P(x) ==> tok_piece(x))
}

/// The instruction at `pc` of `code`, the code of every element of `es`:
/// one `gcode` makes, its targets at most the code's end, its table
/// indices, registers and groups in range, and a `RepeatOne` followed by
/// an item it repeats.
pub(super) open spec fn gok(es: Seq<GTok>, code: Seq<Inst>, pc: int) -> bool {
    let n = es.len() as int;
    let top = cpos(es, n);
    let x = code[pc];
    &&& x is Char || x is CharCaseless || x is Any || x is AnyNotNewline || x is Literal || x is Class || x is RepeatOne
        || x is Split || x is Jump || x is RegSavePos || x is Capture || x is Assert
    &&& x matches Inst::Split { first, second } ==> first <= top && second <= top
    &&& x matches Inst::Jump(t) ==> t <= top
    &&& x matches Inst::Literal(l) ==> l < gnl(es, n) && glits(es, n)[l as int].len() > 0
    &&& x matches Inst::Class(l) ==> l < gnc(es, n)
    &&& x matches Inst::RegSavePos { reg } ==> reg < gnr(es, n)
    &&& x matches Inst::Capture { group, reg } ==> group == reg + 1 && reg < gnr(es, n) && reg <= top
    &&& x matches Inst::RepeatOne { min, max, .. } ==> min <= max && pc + 1 < code.len() && code[pc + 1].repeatable()
}

/// No more capturing groups open before element `m` than the code before
/// it has instructions: each one's `(` has one at least.
proof fn lemma_gnr_cpos(es: Seq<GTok>, m: int)
    requires
        0 <= m <= es.len(),
    ensures
        gnr(es, m) <= cpos(es, m),
    decreases m,
{
    if m > 0 {
        lemma_gnr_cpos(es, m - 1);
        lemma_ecode_len(es, m - 1);
    }
}

/// The class table entries grow with the elements.
proof fn lemma_gnc_mono(es: Seq<GTok>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        gnc(es, a) <= gnc(es, b),
    decreases b - a,
{
    if a < b {
        lemma_gnc_mono(es, a, b - 1);
    }
}

/// The run of literal characters a `Literal` at element `i` starts is the
/// literal table's entry `gnl(es, i)`, in the table of every element
/// through `n`, and holds a character at least.
proof fn lemma_glits_at(es: Seq<GTok>, i: int, n: int)
    requires
        0 <= i < n,
        lit_start(es, i),
    ensures
        gnl(es, i) < gnl(es, n),
        glits(es, n)[gnl(es, i)] == run_chars(es, i),
        run_chars(es, i).len() > 0,
    decreases n - i,
{
    lemma_gtables_len(es, i);
    lemma_gtables_len(es, n);
    if n == i + 1 {
        assert(glits(es, n) == glits(es, i) + seq![run_chars(es, i)]);
    } else {
        lemma_glits_at(es, i, n - 1);
        lemma_gtables_len(es, n - 1);
    }
}

/// Element `t` of all the code is in element `i`'s code, the one whose
/// code it falls in.
proof fn lemma_locate(es: Seq<GTok>, m: int, pc: int) -> (i: int)
    requires
        0 <= m <= es.len(),
        0 <= pc < cpos(es, m),
    ensures
        0 <= i < m,
        cpos(es, i) <= pc < cpos(es, i + 1),
    decreases m,
{
    lemma_ecode_len(es, m - 1);
    if pc >= cpos(es, m - 1) {
        m - 1
    } else {
        lemma_locate(es, m - 1, pc)
    }
}

/// Instruction `t` of element `i`'s code, in the code of every element of
/// `es`: [`gok`].
#[verifier::spinoff_prover]
proof fn lemma_ecode_ok(es: Seq<GTok>, i: int, t: int)
    requires
        0 <= i < es.len() < 0x1000_0000,
        es[0] is Open,
        gpieces(es, es.len() as int),
        0 <= t < esize(es, i),
    ensures
        gok(es, gcode(es, es.len() as int), cpos(es, i) + t),
{
    let n = es.len() as int;
    let code = gcode(es, n);
    let pc = cpos(es, i) + t;
    lemma_gcode_len(es, n);
    lemma_gcode_len(es, i + 1);
    lemma_gcode_prefix(es, i, n);
    lemma_gcode_prefix(es, i + 1, n);
    lemma_ecode_len(es, i);
    lemma_gnr_mono(es, i + 1, n);
    lemma_gnr_mono(es, 0, i);
    lemma_gnr_cpos(es, i);
    lemma_gtables_len(es, i);
    crate::compile::gseq::lemma_gtables_bound(es, n);
    assert(code[pc] == ecode(es, i)[t]);
    match es[i] {
        GTok::A(_) => {
            assert(gok(es, code, pc));
        },
        GTok::P(tk) => {
            assert(tok_piece(tk));
            if lit_start(es, i) {
                lemma_glits_at(es, i, n);
                assert(gok(es, code, pc));
            } else if !(pchar(es, i - 1) && tk is Char) {
                lemma_gtables_len(es, i);
                lemma_gnc_mono(es, i + 1, n);
                assert(gnc(es, i + 1) == gnc(es, i) + tok_classes(tk).len());
                if t == 0 && tk is Rep {
                    assert(code[pc + 1] == ecode(es, i)[1]);
                }
                assert(gok(es, code, pc));
            }
        },
        GTok::Open(_) => {
            if gopt(es, i) {
                let k = gclose(es, i);
                lemma_gcode_prefix(es, k + 1, n);
                lemma_gcode_len(es, k + 1);
            }
            if galt(es, i) {
                let k = nxt(es, i);
                lemma_ecode_len(es, k);
                lemma_gcode_prefix(es, k + 1, n);
                lemma_gcode_len(es, k + 1);
            }
            assert(gok(es, code, pc));
        },
        GTok::Bar => {
            let k = gclose(es, i);
            crate::compile::gseq::lemma_gcl_ge(es, i + 1, 0);
            lemma_gcode_prefix(es, k, n);
            lemma_gcode_len(es, k);
            if galt(es, i) {
                let m = nxt(es, i);
                lemma_ecode_len(es, m);
                lemma_gcode_prefix(es, m + 1, n);
                lemma_gcode_len(es, m + 1);
            }
            assert(gok(es, code, pc));
        },
        GTok::Close(_) => {
            if gcap(es, i) {
                let q = gop(es, i);
                lemma_gnr_mono(es, 0, q);
                lemma_gnr_mono(es, q + 1, n);
                lemma_gnr_cpos(es, q);
                lemma_gcode_prefix(es, q, n);
                lemma_gcode_len(es, q);
            }
            assert(gok(es, code, pc));
        },
    }
}

/// A pattern of alternatives and groups' IR is one the study reads as the
/// grouped direct emit's: every node a `plain_node`, and its classes of
/// ASCII characters (`cls_facts`), so `start_bitmap` gives its elements'
/// bitmap (`lemma_gmap`).
pub(crate) proof fn lemma_gplain(ir: &cg_pcre2_syntax::ir::Ir)
    requires
        ir.wf(),
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        cg_pcre2_syntax::subset::gshapes(ir.class_shapes@),
        cg_pcre2_syntax::subset::shapes_ok(ir.nodes@, ir.class_shapes@),
    ensures
        crate::analysis::study::plain_ir(ir),
        crate::analysis::study::cls_facts(ir),
{
    cg_pcre2_syntax::subset::lemma_cgseq_inodes(ir);
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies #[trigger] crate::analysis::study::plain_node(ir.nodes@, k) by {
        assert(cg_pcre2_syntax::subset::cignode(ir.nodes@, k));
        cg_pcre2_syntax::subset::lemma_ir_dig(&ir.nodes@[k]);
        if let cg_pcre2_syntax::ir::NodeKind::Repeat(r) = ir.nodes@[k].kind {
            if !cg_pcre2_syntax::subset::igopt_at(ir.nodes@, k) {
                cg_pcre2_syntax::subset::lemma_ir_dig(&ir.nodes@[k - 1]);
            }
        }
    }
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies (#[trigger] ir.nodes@[k].kind matches cg_pcre2_syntax::ir::NodeKind::Class(
        set,
    ) ==> cg_pcre2_syntax::subset::ascii_set(&*set)) by {
        assert(cg_pcre2_syntax::subset::cignode(ir.nodes@, k));
        cg_pcre2_syntax::subset::lemma_ir_dig(&ir.nodes@[k]);
        if let cg_pcre2_syntax::ir::NodeKind::Class(set) = ir.nodes@[k].kind {
            if cg_pcre2_syntax::subset::ir_dig(&ir.nodes@[k]) {
                cg_pcre2_syntax::subset::lemma_dig_ranges(&*set);
            }
        }
    }
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies (#[trigger] ir.nodes@[k].kind matches cg_pcre2_syntax::ir::NodeKind::Alternation(
        bs,
    ) ==> bs@.len() > 0) by {
        assert(cg_pcre2_syntax::subset::cignode(ir.nodes@, k));
    }
}

/// A grouped direct emit's program ([`super::grp::gprogram`]) of elements
/// whose pieces are pieces of a sequence, within the VM's group count:
/// well formed, and fitting the position-register table.
pub(super) proof fn lemma_gprog_wf<U: CodeUnit>(
    p: &Program<U>,
    ps: Seq<GTok>,
    options: &crate::options::CompileOptions,
    tables: crate::tables::Tables,
)
    requires
        super::grp::gprogram(p, ps, options, tables),
        gpieces(wrap(ps), wrap(ps).len() as int),
        wrap(ps).len() < 0x1000_0000,
        ncap(ps) <= MAX_CAPTURES,
    ensures
        wf(p),
        pos_regs_fit(p),
{
    let es = wrap(ps);
    let n = es.len() as int;
    let code = gcode(es, n);
    let top = cpos(es, n);
    let insts = p.insts@;
    lemma_gcode_len(es, n);
    lemma_gtables_len(es, n);
    super::grp_layout::lemma_gnr_wrap(ps, ps.len() as int);
    assert(ps.subrange(0, ps.len() as int) =~= ps);
    assert(gnr(es, n) == gnr(es, n - 1));
    assert(insts.len() == top + 1);
    assert(p.literals@.len() == gnl(es, n)) by {
        assert(crate::compile::subset::lit_values(p).len() == p.literals@.len());
    }
    assert(p.classes@.len() == gnc(es, n)) by {
        assert(crate::compile::subset::class_values(p).len() == p.classes@.len());
    }
    assert forall|pc: int| 0 <= pc < insts.len() implies {
        let x = #[trigger] insts[pc];
        &&& !(x is AtomicStart || x is AtomicEnd || x is LookStart || x is LookEnd)
        &&& !(x is RegSet || x is RegIncr)
        &&& crate::vm::verify::inst_ok(p, pc)
        &&& (crate::vm::verify::can_fall_through(x) ==> pc + 1 < insts.len())
        &&& (x matches Inst::Capture { reg, .. } ==> (reg as int) < insts.len())
    } by {
        if pc < top {
            let i = lemma_locate(es, n, pc);
            lemma_ecode_ok(es, i, pc - cpos(es, i));
            assert(insts[pc] == code[pc]);
            if let Inst::Literal(l) = code[pc] {
                let a = p.literals@[l as int]@;
                assert(crate::compile::subset::lit_values(p)[l as int] == glits(es, n)[l as int]);
                assert(crate::compile::subset::unit_values(a).len() == a.len());
            }
            if code[pc] is RepeatOne {
                assert(insts[pc + 1] == code[pc + 1]);
            }
        } else {
            assert(insts[pc] == Inst::Match);
        }
    }
    // The classes are bitmaps alone, no ranges.
    assert forall|k: int, j: int| 0 <= k < p.classes@.len() && 0 <= j < p.classes@[k].ranges@.len() implies {
        let r = #[trigger] p.classes@[k].ranges@[j];
        r.0 <= r.1
    } by {
        assert(crate::compile::subset::plain_class(p.classes@[k]));
    }
    super::lemma_none_open(insts, insts.len());
    crate::vm::verify::lemma_balanced_intro(insts);
    assert forall|i: int, j: int|
        0 <= i < insts.len() && 0 <= j < insts.len() && #[trigger] crate::vm::verify::captures_into(p, i, j) implies forall|k: int|
        0 <= k < insts.len() ==> !#[trigger] crate::vm::verify::counts_into(p, k, j) by {
        assert forall|k: int| 0 <= k < insts.len() implies !#[trigger] crate::vm::verify::counts_into(p, k, j) by {
            let x = insts[k];
            assert(!(x is RegSet || x is RegIncr));
        }
    }
}

} // verus!
