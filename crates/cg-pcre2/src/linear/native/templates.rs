//! JS7: what a pattern can put in executable code, as far as the
//! checker's certificate decides it. The certificate (`check::cert`, JS1)
//! holds of every word the C API makes executable (JS5): anchored code is
//! an `Encoded`, whose invariant proves it (`emit::encode`, JIT1 statement
//! 10), and find code an `EncodedFind`, whose invariant proves it
//! (`emit::encode_find`, statement 9). `lemma_templates` restates what it
//! gives for each word: the word is `check::enc` of an `Insn` the operand table
//! (`check::wf`) admits, so it is one of a fixed family of templates, the
//! frozen subset's encodings. The fields that can vary are bounded
//! (`fields_bounded`) by the certificate's own bounds:
//!
//! - a branch's target is a word of the code (`check::succ_ok`);
//! - a comparison's immediate is below 256 (`check::wf`);
//! - a vector constant's offset is inside the word table, `WORD_BYTES`
//!   (`check::wf`'s 272 entries of 16 bytes);
//! - a slot index is below `SLOTS` (`check::wf`);
//! - a find program's tries count (`movz w13`) is at most `KMAX`
//!   (`check::wf`).
//!
//! Every other field is the template's, and the registers are among the
//! few the operand table allows.
//!
//! The certificate does not say which values reach those fields (it
//! admits `cmp w9, #imm` for any byte `imm`); the encoder does.
//! `a64::encode` and `a64::encode_find` ensure each word they return is
//! `lowered` for its program, and `lemma_lowered` reads that through the
//! certificate (`from_program`). A unit of the pattern reaches a field in
//! two places only: a vector run's word-table offset, `256 + 16u` for a
//! run bound `u` (`splat`), which selects the table entry holding `u`
//! splatted; and the line anchors' `cmp w10` (and a find program's line
//! gate's), whose immediate is the newline unit the pattern's newline
//! convention picks. The dispatch's comparisons (`cmp w9`) are of class
//! indices (`class_index`), and state numbers appear only as branch
//! targets.
//!
//! `lemma_bt_lowered` states the same for the backtracking encoder: its
//! words are `btenc::bt_lowered`, so the only immediates are class
//! indices, site ids, statuses and the constants of `cmp_const`: 0x80
//! (`.`'s peek, #835), `K`, `k`, `S`, `s` (#1440), `I`, `i` (#2095),
//! `\R`'s newlines (#1784)
//! and `wide_unit`, a unit from 0x80 to 0xFF (verus/theorems/JIT1.md
//! statement 11). That last is a unit of the pattern's in three places:
//! a wide caseless item's member units (BT-wide, #1825,
//! `btwide::chk_insns`), each the immediate of a `cmp w9` of its own,
//! one byte, never below 0x80, at most 16 an item (one to four members
//! of two to four units); a wide caseless backreference's table units
//! (BT-refu-wide, `btrefw::kchk_insns`, `btrefw::dsp_insns`); and a wide
//! property item's trie units (BT-propw, #2094, `btpropw::ncode`,
//! `btpropw::ivs`), which come from the selected property's ranges, not
//! from a literal: `(a)\pL` has them with no caseless item or
//! backreference. Each is a unit of a UTF-8 encoding at or above U+0080;
//! the backreference's and the property's compares can be two words
//! apart (a `cmp w9, #u` and its branch per boundary), and how many there
//! are is bounded by the item's code size, not here (JIT1.md statement
//! 11, design.md).
//!
//! `xlowered` states it over x86-64's lowering of the linear profile
//! (`op::x64`, JIT1 statement 21): every instruction is one
//! `xfrom_program` admits, proved from the aarch64 placement's `all_ok`
//! (`lemma_x64_lowered`), so the same two fields carry a unit of the
//! pattern (`cmp r12d` with the newline, a word-table `movdqu`'s
//! displacement) and `cmp ebx` compares a class index.
//! `lemma_x64_js7` states it of every instruction the placed bytes hold.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::check::{self, Facts, Insn, KMAX, WORD_BYTES};
#[cfg(verus_keep_ghost)]
use super::dispatch::{all_ok, iok};
#[cfg(verus_keep_ghost)]
use super::op::x64::xbt::x64_code_bt;
#[cfg(verus_keep_ghost)]
use super::op::x64::{
    Bits, Sse, X64, enc, x64_code, x64_low, x64_op_bt, x64s, xbytes, xcode, xlen, xmem_op_bt, xop,
    xrel, xvec_op_bt, xvops,
};
#[cfg(verus_keep_ghost)]
use super::op::{Op, a64, a64_at, a64_placed};
#[cfg(verus_keep_ghost)]
use super::{Program, WIDE};

verus! {

/// The fields of `i`, at `pc` in code of `n` words, that vary with the
/// pattern, within their bounds (a slot below the widest arrays' [`WIDE`];
/// the certificate bounds it by the program's own width).
pub(crate) open spec fn fields_bounded(i: Insn, pc: int, n: int) -> bool {
    match i {
        Insn::B { .. } | Insn::BCond { .. } | Insn::CbX2 { .. } | Insn::CbW { .. } | Insn::CbX { .. } => 0 <= check::target(pc, i) < n,
        Insn::CmpImm { imm, .. } => imm < 0x100,
        Insn::LdrQTable { imm, .. } => 16 * imm + 16 <= WORD_BYTES,
        Insn::StrX2 { k, .. } | Insn::LdrSlot { k, .. } | Insn::StrSlot { k, .. } | Insn::StrPath { k, .. } => k < WIDE,
        Insn::MovzW13 { imm } => imm <= KMAX,
        _ => true,
    }
}

/// JS7: certified code is words of the template family, with only the
/// bounded fields of `fields_bounded` varying.
pub(crate) proof fn lemma_templates(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, w: u32)
    requires
        check::cert(ws, is, fs, w),
    ensures
        forall|pc: int|
            0 <= pc < ws.len() ==> ws[pc] == check::enc(#[trigger] is[pc]) && check::wf(is[pc]) && fields_bounded(
                is[pc],
                pc,
                ws.len() as int,
            ),
{
    assert forall|pc: int| 0 <= pc < ws.len() implies ws[pc] == check::enc(#[trigger] is[pc]) && check::wf(is[pc])
        && fields_bounded(is[pc], pc, ws.len() as int) by {
        assert(check::wf(is[pc]) && check::enc(is[pc]) == ws[pc]);
        assert(check::succ_ok(is, fs, pc));
    }
}

/// `c` is one of `p`'s class indices: at most some unit's class.
pub open spec fn class_index(p: Program, c: int) -> bool {
    exists|u: int| 0 <= u < 256 && c <= #[trigger] p.classes@[u] as int
}

/// `w` has the form `check::decode` reads as `cmp wN, #imm` (N in bits 5
/// to 9, `imm` in bits 10 to 17).
pub open spec fn cmp_imm_form(w: u32) -> bool {
    w & 0xFFFC_001F == 0x7100_001F
}

/// `w` has the form `check::decode` reads as `ldr qD, [x7, #16imm]`
/// (`imm` in bits 10 to 21).
pub open spec fn ldr_q_table_form(w: u32) -> bool {
    w & 0xFFC0_03E0 == 0x3DC0_00E0
}

/// JS7 at the encoder, of one word `a64::encode` or `a64::encode_find`
/// emits for `p`. A unit of the pattern reaches a field in two places
/// only: a vector constant's offset, `16 + u` entries (byte `256 + 16u`,
/// the word-table entry holding unit `u` splatted, past the 256 bytes of
/// word classes); and `cmp w10`'s immediate, which is `p`'s newline (the
/// line anchors, and a find program's line gate). A `cmp w9` (the
/// dispatch) compares a class index of `p`, and no other register is
/// compared with an immediate.
pub open spec fn lowered(w: u32, p: Program) -> bool {
    &&& cmp_imm_form(w) ==> {
        let n = (w >> 5) & 0x1F;
        let imm = (w >> 10) & 0xFF;
        &&& n == 9 || n == 10
        &&& n == 9 ==> class_index(p, imm as int)
        &&& n == 10 ==> imm == p.newline as u32
    }
    &&& ldr_q_table_form(w) ==> 16 <= (w >> 10) & 0xFFF
}

/// `lowered` in the checker's terms, of the instruction a word decodes
/// to: `cmp w9, #c` for a class index `c`, `cmp w10, #nl` for the newline
/// `nl`, and `ldr qD, [x7, #16(16 + u)]` for a unit `u`.
pub open spec fn from_program(i: Insn, p: Program) -> bool {
    match i {
        Insn::CmpImm { n, imm } => (n == 9 ==> class_index(p, imm as int)) && (n == 10 ==> imm == p.newline as u32),
        Insn::LdrQTable { imm, .. } => 16 <= imm,
        _ => true,
    }
}

/// A word that is `lowered` encodes only instructions `from_program`
/// admits.
proof fn lemma_insn(i: Insn, w: u32, p: Program)
    requires
        check::wf(i),
        check::enc(i) == w,
        lowered(w, p),
    ensures
        from_program(i, p),
{
    match i {
        Insn::CmpImm { n, imm } => {
            assert(w & 0xFFFC_001F == 0x7100_001F && (w >> 5) & 0x1F == n && (w >> 10) & 0xFF == imm) by (bit_vector)
                requires
                    w == 0x7100_001F | (imm << 10) | (n << 5),
                    imm < 0x100,
                    n < 32,
            ;
        },
        Insn::LdrQTable { d, imm } => {
            assert(w & 0xFFC0_03E0 == 0x3DC0_00E0 && (w >> 10) & 0xFFF == imm) by (bit_vector)
                requires
                    w == 0x3DC0_00E0 | (imm << 10) | d,
                    imm < 272,
                    d < 32,
            ;
        },
        _ => {},
    }
}

/// JS7 over the encoder's code: when every word of `ws` is `lowered` for
/// `p` (the postcondition of `a64::encode` and `a64::encode_find`) and the
/// certificate holds of it, every instruction is one `from_program`
/// admits. With `lemma_templates`, the fields that vary with the pattern
/// are a branch's offset, a slot index below the program's width, a `cmp w9`
/// immediate (a class index), and the two that carry a unit of the
/// pattern: a `cmp w10` immediate (the newline) and a vector constant's
/// offset (`16 + u`).
pub proof fn lemma_lowered(p: Program, ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, w: u32)
    requires
        check::cert(ws, is, fs, w),
        forall|pc: int| 0 <= pc < ws.len() ==> lowered(#[trigger] ws[pc], p),
    ensures
        forall|pc: int| 0 <= pc < ws.len() ==> from_program(#[trigger] is[pc], p),
{
    assert forall|pc: int| 0 <= pc < ws.len() implies from_program(#[trigger] is[pc], p) by {
        assert(check::wf(is[pc]) && check::enc(is[pc]) == ws[pc]);
        assert(lowered(ws[pc], p));
        lemma_insn(is[pc], ws[pc], p);
    }
}

/// The constants a backtracking template compares a unit in w9 with: 0x80
/// (`.`'s peek, #835, and the bail checks) and `K`, `k`, `S` and `s`
/// (the caseless backreference loop's bail check in UTF mode, #1440), `I`
/// and `i` (the wide caseless backreference's compare under Turkish
/// casing, BT-ref-tk, #2095, `btrefw::refw_bail_insns`), and LF, VT, FF,
/// CR and NEL (`\R`'s newlines, BT-R, #1784). None of those is a value of
/// the pattern's. The one exception is a unit from 0x80 to 0xFF
/// ([`wide_unit`]), a unit of a wide caseless member's UTF-8 encoding
/// (BT-wide, #1825, `btwide::lalt_insns`), of a wide caseless
/// backreference's table (BT-refu-wide, `btrefw`) or of a wide property's
/// ranges (BT-propw, #2094, `btpropw::ivs`): it can be the pattern's, or
/// the selected property's, but only in a byte and never below 0x80.
pub open spec fn cmp_const(imm: u32) -> bool {
    imm == 0x80 || imm == 0x4b || imm == 0x6b || imm == 0x53 || imm == 0x73 || imm == 0x49 || imm == 0x69 || (0x0a
        <= imm <= 0x0d) || imm == 0x85 || wide_unit(imm)
}

/// A unit at or above 0x80: one of a wide caseless member's encoding,
/// which BT-wide's template compares with (`btwide::lalt_units_ok`), of a
/// wide backreference table's keys and classes (`btrefw`), or of the
/// UTF-8 encodings of a wide property's ranges (`btpropw::ivs`, 0x80 to
/// 0xF4).
pub open spec fn wide_unit(imm: u32) -> bool {
    0x80 <= imm <= 0xff
}

/// JS7 for the backtracking profile, of one instruction: a compare with an
/// immediate is `cmp w9` with a class index or a site id of the program,
/// or a constant ([`cmp_const`]: no value of the pattern's but a wide
/// caseless item's member units, a wide backreference table's units or
/// the units of a wide property's ranges, [`wide_unit`], one byte from
/// 0x80 to 0xFF a `cmp w9`; BT-wide #1825, BT-refu-wide, BT-propw #2094),
/// and a `movz`
/// a status (0 to 3) into w0 or a site id into w11.
pub open spec fn from_program_bt(i: Insn, c: super::btenc::Ctx) -> bool {
    match i {
        Insn::CmpImm { n, imm } => n == 9 && ((imm as int) < c.classes || (imm as int) < c.sites || cmp_const(imm)),
        Insn::Movz { t, imm } => (t == 0 && imm <= 3) || (t == 11 && (imm as int) < c.sites),
        _ => true,
    }
}

/// A word that is `btenc::bt_lowered` encodes only instructions
/// `from_program_bt` admits.
proof fn lemma_insn_bt(i: Insn, w: u32, c: super::btenc::Ctx)
    requires
        check::wf_bt(i),
        check::enc(i) == w,
        super::btenc::bt_lowered(w, c),
    ensures
        from_program_bt(i, c),
{
    match i {
        Insn::CmpImm { n, imm } => {
            assert(w & 0xFFF0_001F == 0x7100_001F && (w >> 5) & 0x1F == n && (w >> 10) & 0x3FF == imm) by (bit_vector)
                requires
                    w == 0x7100_001F | (imm << 10) | (n << 5),
                    imm < 0x400,
                    n < 32,
            ;
        },
        Insn::Movz { t, imm } => {
            assert(w & 0xFFE0_0000 == 0x5280_0000 && (w >> 5) & 0xFFFF == imm && w & 0x1F == t) by (bit_vector)
                requires
                    w == 0x5280_0000 | (imm << 5) | t,
                    imm < 0x400,
                    t < 32,
            ;
        },
        _ => {},
    }
}

/// JS7 over the backtracking encoder's code: when every word of `ws` is
/// `btenc::bt_lowered` for the program's context `c` (the postcondition
/// of `btenc::encode`) and the backtracking certificate holds of it, every
/// instruction is one `from_program_bt` admits: the only immediates are
/// class indices, site ids, statuses and the constants of [`cmp_const`], and every
/// other field is a
/// template's, bounded by the operand table (`check::wf_bt`) and the
/// layout (`btcheck::ok_bt`). No unit, count or value of the pattern is an
/// immediate but a wide caseless item's member units, a wide
/// backreference table's units and the units of a wide property's ranges
/// ([`wide_unit`], 0x80 to 0xFF, one byte a `cmp w9`; BT-wide #1825,
/// BT-refu-wide, BT-propw #2094).
pub proof fn lemma_bt_lowered(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    c: super::btenc::Ctx,
)
    requires
        super::btcheck::cert_bt(ws, is, fs, sh),
        forall|pc: int| 0 <= pc < ws.len() ==> super::btenc::bt_lowered(#[trigger] ws[pc], c),
    ensures
        forall|pc: int| 0 <= pc < ws.len() ==> from_program_bt(#[trigger] is[pc], c),
{
    assert forall|pc: int| 0 <= pc < ws.len() implies from_program_bt(#[trigger] is[pc], c) by {
        assert(check::wf_bt(is[pc]) && check::enc(is[pc]) == ws[pc]);
        assert(super::btenc::bt_lowered(ws[pc], c));
        lemma_insn_bt(is[pc], ws[pc], c);
    }
}

// ---------------------------------------------------------------------
// JS7 over x86-64 code (`op::x64`): the linear profile's lowering.

/// A word store's or load's displacement names a slot (8 bytes each)
/// below `p`'s width.
pub(crate) open spec fn xslot_disp(disp: u32, p: Program) -> bool {
    disp % 8 == 0 && disp / 8 < p.width_spec()
}

/// JS7 over x86-64 code, of one instruction of the linear lowering
/// (`op::x64::x64s`) of code for `p`: every field that is not a register
/// or a branch's rel32 holds only what aarch64's `from_program`, `saved`
/// and `check::within` let the same operation's word hold, through the
/// register map (`op::x64::xp`), or a constant of the lowering:
/// - `cmp r32, imm32` compares only ebx (x9) with a class index of `p`
///   or r12d (x10) with `p.newline`, the one unit of the pattern a
///   compare carries;
/// - `cmp r64, imm8` is one of the two constant compares (r12 with 16,
///   rax with 0xFF), and `add`, `sub`, `shr` and `psrlw` immediates are
///   the lowerings' constants;
/// - `mov r32, imm32` sets r15d (x13) to a tries count at most `KMAX`,
///   or r11d, r12d or r13d (x8, x10, x11) to 0 or 1;
/// - a word store is to rcx (`out`) or r8 (`path`) at 8 bytes a slot
///   below the width, a `path` slot 0 or one some edge of `p` saves; a
///   word load is from r8 at such a slot, or the prologue's two stack
///   arguments at rsp + 80 and rsp + 88;
/// - a `movdqu` with a disp32 reads r10 (the word table) at `16(16 +
///   u)`, the entry holding unit `u` splatted, inside `WORD_BYTES`: the
///   other unit of the pattern code carries.
///
/// Branches' rel32 fields reach an operation of the code
/// (`op::x64::x64_code`: each target operation in `1..=len`, placed at
/// `op::x64::xpos`), so a state number appears only as a branch target.
pub(crate) open spec fn xfrom_program(i: X64, p: Program) -> bool {
    match i {
        X64::CmpImm32W { a, imm } => (a == 3 && class_index(p, imm as int)) || (a == 12 && imm == p.newline as u32),
        X64::CmpImm8 { a, imm } => (a == 12 && imm == 16) || (a == 0 && imm == 0xFF),
        X64::MovImm32 { d, imm } => (d == 15 && imm <= KMAX) || ((d == 11 || d == 12 || d == 13) && imm <= 1),
        X64::AddImm8 { imm, .. } => imm == 1 || imm == 24 || imm == 16,
        X64::SubImm8 { imm, .. } => imm == 1 || imm == 24,
        X64::SubImm8W { imm, .. } => imm == 1,
        X64::MovStore { b, disp, .. } => (b == 1 || b == 8) && xslot_disp(disp, p) && (b == 8 ==> (disp == 0
            || super::sim::bit(super::saves_all(p), (disp / 8) as int))),
        X64::MovLoad { b, disp, .. } => (b == 8 && xslot_disp(disp, p)) || (b == 4 && (disp == 80 || disp == 88)),
        X64::Bits { i } => match i {
            Bits::ShrImm8 { imm, .. } => imm == 2,
            _ => true,
        },
        X64::Sse { i } => match i {
            Sse::Psrlw { imm, .. } => imm == 4 || imm == 8,
            Sse::MovdquBD { b, disp, .. } => b == 10 && disp % 16 == 0 && 256 <= disp && disp + 16 <= WORD_BYTES,
            _ => true,
        },
        _ => true,
    }
}

/// What the aarch64 certificate's instruction set gives of operation `o`
/// for [`xfrom_program`]: its word is [`iok`] for `p`, but for a branch,
/// whose only field is its offset.
pub(crate) open spec fn xop_ok(o: Op, p: Program) -> bool {
    match o {
        Op::Jump { .. } | Op::Br { .. } | Op::BrPos { .. } | Op::BrW { .. } | Op::BrX { .. } => true,
        _ => iok(a64(o), p),
    }
}

/// JS7 over the x86-64 lowering of `os` for `p`: every instruction of
/// every operation's lowering, with its placed rel32, is
/// [`xfrom_program`].
pub(crate) open spec fn xlowered(os: Seq<Op>, p: Program) -> bool {
    forall|q: int, j: int|
        0 <= q < os.len() && 0 <= j < xop(os, q).len() ==> xfrom_program(#[trigger] xop(os, q)[j], p)
}

/// One operation's lowering is [`xfrom_program`] when its aarch64 word
/// is [`iok`]: each field of the lowering is that word's field through
/// the register map, or a constant.
proof fn lemma_xop_from(o: Op, rel: u32, p: Program)
    requires
        x64_low(o),
        xop_ok(o, p),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program(#[trigger] x64s(o, rel)[j], p),
{
    reveal(xvops);
}

/// The placed aarch64 word of each operation is [`iok`] when the placed
/// code is [`all_ok`] (`emit::encode`'s and `encode_find`'s ensures).
proof fn lemma_xop_ok(os: Seq<Op>, q: int, p: Program)
    requires
        0 <= q < os.len(),
        all_ok(a64_placed(os), p),
    ensures
        xop_ok(os[q], p),
{
    super::op::lemma_alen(os[q]);
    super::op::lemma_placed_word(os, q, 0);
    super::op::lemma_a64_ats(os, q);
    reveal(all_ok);
    assert(iok(a64_at(os, q), p));
}

/// JS7 over x86-64 code, at the operations: the x86-64 lowering of code
/// whose aarch64 placement is [`all_ok`] for `p` is [`xlowered`].
/// `emit::encode_x64` and `emit::find::encode_find_x64` ensure it of the
/// operations their bytes are `op::x64::xbytes` of.
pub(crate) proof fn lemma_x64_lowered(os: Seq<Op>, p: Program)
    requires
        x64_code(os),
        all_ok(a64_placed(os), p),
    ensures
        xlowered(os, p),
{
    assert forall|q: int, j: int| 0 <= q < os.len() && 0 <= j < xop(os, q).len() implies xfrom_program(
        #[trigger] xop(os, q)[j],
        p,
    ) by {
        lemma_xop_ok(os, q, p);
        lemma_xop_from(os[q], xrel(os, q), p);
    }
}

/// JS7 over x86-64 bytes: for [`xlowered`] code, every instruction the
/// placed code holds (`op::x64::xcode`, at the byte the model fetches
/// it from), the prologue's and the epilogue's among them, is
/// [`xfrom_program`], and the placed bytes there are its encoding.
pub(crate) proof fn lemma_x64_js7(os: Seq<Op>, p: Program)
    requires
        x64_code(os),
        xlowered(os, p),
    ensures
        forall|b: int|
            0 <= b < xcode(os).len() && #[trigger] xcode(os)[b] is Some ==> xfrom_program(xcode(os)[b].unwrap(), p) && b
                + xlen(xcode(os)[b].unwrap()) <= xbytes(os).len() && xbytes(os).subrange(
                b,
                b + xlen(xcode(os)[b].unwrap()),
            ) == enc(xcode(os)[b].unwrap()),
{
    assert forall|b: int| 0 <= b < xcode(os).len() && #[trigger] xcode(os)[b] is Some implies xfrom_program(
        xcode(os)[b].unwrap(),
        p,
    ) && b + xlen(xcode(os)[b].unwrap()) <= xbytes(os).len() && xbytes(os).subrange(
        b,
        b + xlen(xcode(os)[b].unwrap()),
    ) == enc(xcode(os)[b].unwrap()) by {
        let i = xcode(os)[b].unwrap();
        super::op::x64::lemma_x64_fetch_bytes(os, b, i);
        super::op::x64::lemma_x64_placed_from(os, b, i);
        let (q, j) = choose|q: int, j: int| 0 <= q < os.len() && 0 <= j < xop(os, q).len() && #[trigger] xop(os, q)[j] == i;
        assert(xfrom_program(xop(os, q)[j], p));
    }
}

// ---------------------------------------------------------------------
// JS7 over x86-64 code: the backtracking profile's lowering.

/// A word's displacement names one of `n` words, 8 bytes each.
pub(crate) open spec fn xword_disp(disp: u32, n: int) -> bool {
    disp % 8 == 0 && (disp / 8) < n
}

/// JS7 over x86-64 code, of one instruction of the backtracking profile's
/// lowering (`op::x64::x64s`) of code for context `c` and layout `sh`:
/// every field that is not a register or a branch's rel32 holds only what
/// [`from_program_bt`], `check::wf_bt` and `btcheck::ok_bt` let the same
/// operation's word hold, through the register map (`op::x64::xp`), or a
/// constant of the lowering:
/// - `cmp r32, imm32` compares only ebx (x9) with a class index, a site id
///   or a constant of [`cmp_const`]; `mov r32, imm32` sets edi (x0) to a status (0 to 3) or r13d
///   (x11) to a site id;
/// - `add`/`sub r64` and the 32-bit `sub`, of an imm8 or an imm32, carry
///   an operand-table immediate below 0x1000 (0x80 for an imm8: the
///   lowering's own constants, 1, 16 and 24, are below it), a frame's
///   bytes (`btcheck::fsb`) when r10 (x16) is the frame pointer pushed or
///   popped; `cmp r64, imm8` is r12 with 16; `and r64, imm8` is the call
///   link's alignment test, with 7;
/// - a word store is a block word in the store range (`[rcx + 8k]`), a
///   frame word below the frame's words (`[rax + 8k]`) or a spill word of
///   the frame (`[rsp]`, `[rsp + 8]`); a word load a block word below the
///   block's words, a frame word (`[r10 + 8k]`), a spill word or one of
///   the call's two stack arguments (`[rsp + 80]`, `[rsp + 88]`);
/// - a `movdqu` with a disp32 reads r9 (the class map) at one of the
///   vector skip's four 16-byte constants past its 256 bytes.
///
/// Branches' rel32 fields reach an operation of the code
/// (`op::x64::xbt::x64_code_bt`), so a state number appears only as a
/// branch target.
pub(crate) open spec fn xfrom_program_bt(i: X64, c: super::btenc::Ctx, sh: super::btcheck::Shape) -> bool {
    match i {
        X64::CmpImm32W { a, imm } => a == 3 && ((imm as int) < c.classes || (imm as int) < c.sites || cmp_const(imm)),
        X64::MovImm32 { d, imm } => (d == 7 && imm <= 3) || (d == 13 && (imm as int) < c.sites),
        X64::CmpImm8 { a, imm } => a == 12 && imm == 16,
        X64::AddImm8 { d, imm } => imm < 0x80 && (d == 10 ==> imm as int == super::btcheck::fsb(sh)),
        X64::SubImm8 { d, imm } => imm < 0x80 && (d == 10 ==> imm as int == super::btcheck::fsb(sh)),
        X64::SubImm8W { imm, .. } => 1 <= imm < 0x80,
        X64::AddImm32 { d, imm } => imm < 0x1000 && (d == 10 ==> imm as int == super::btcheck::fsb(sh)),
        X64::SubImm32 { d, imm } => imm < 0x1000 && (d == 10 ==> imm as int == super::btcheck::fsb(sh)),
        X64::SubImm32W { imm, .. } => 1 <= imm < 0x1000,
        X64::MovStore { b, disp, .. } => (b == 1 && disp % 8 == 0 && sh.slo <= disp / 8 < sh.shi) || (b == 0
            && xword_disp(disp, sh.fw as int)) || (b == 4 && (disp == 0 || disp == 8)),
        X64::MovLoad { b, disp, .. } => (b == 1 && xword_disp(disp, sh.bw as int)) || (b == 10 && xword_disp(
            disp,
            sh.fw as int,
        )) || (b == 4 && (disp == 0 || disp == 8 || disp == 80 || disp == 88)),
        X64::Bits { i } => match i {
            Bits::ShrImm8 { imm, .. } => imm == 2,
            Bits::AndImm8 { imm, .. } => imm == 7,
            _ => true,
        },
        X64::Sse { i } => match i {
            Sse::Psrlw { imm, .. } => imm == 4 || imm == 8,
            Sse::MovdquBD { b, disp, .. } => b == 9 && disp % 16 == 0 && 256 <= disp && disp + 16 <= 320,
            _ => true,
        },
        _ => true,
    }
}

/// The layout's bounds `btcheck::ok_bt` puts on a backtracking word's
/// fields: a block word below the block's words (a store's in the store
/// range), a frame word below the frame's, and a frame's bytes added to
/// or taken from x16.
pub(crate) open spec fn shape_bt(i: Insn, sh: super::btcheck::Shape) -> bool {
    match i {
        Insn::LdrBlk { k, .. } => k < sh.bw,
        Insn::StrBlk { k, .. } => sh.slo <= k < sh.shi,
        Insn::FrStr { k, .. } => k < sh.fw,
        Insn::FrLdr { k, .. } => k < sh.fw,
        Insn::AddImm { d, imm, .. } => d == 16 ==> imm as int == super::btcheck::fsb(sh),
        Insn::SubImm { d, imm, .. } => d == 16 ==> imm as int == super::btcheck::fsb(sh),
        _ => true,
    }
}

/// What the backtracking certificate and [`from_program_bt`] give of
/// operation `o` for [`xfrom_program_bt`]: its word's, but for a branch,
/// whose only field is its offset.
pub(crate) open spec fn xop_ok_bt(o: Op, c: super::btenc::Ctx, sh: super::btcheck::Shape) -> bool {
    match o {
        Op::Jump { .. } | Op::Br { .. } | Op::BrPos { .. } | Op::BrW { .. } | Op::BrX { .. } => true,
        _ => check::wf_bt(a64(o)) && from_program_bt(a64(o), c) && shape_bt(a64(o), sh),
    }
}

/// JS7 over the x86-64 lowering of backtracking operations `os`: every
/// instruction of every operation's lowering, with its placed rel32, is
/// [`xfrom_program_bt`].
pub(crate) open spec fn xlowered_bt(os: Seq<Op>, c: super::btenc::Ctx, sh: super::btcheck::Shape) -> bool {
    forall|q: int, j: int|
        0 <= q < os.len() && 0 <= j < xop(os, q).len() ==> xfrom_program_bt(#[trigger] xop(os, q)[j], c, sh)
}

/// One backtracking operation's lowering is [`xfrom_program_bt`] when its
/// word is [`xop_ok_bt`]: each field of the lowering is that word's
/// field through the register map, or a constant.
proof fn lemma_xop_from_bt(o: Op, rel: u32, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        x64_op_bt(o) || xmem_op_bt(o) || xvec_op_bt(o) || o is Entry || o is Ret,
        xop_ok_bt(o, c, sh),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program_bt(#[trigger] x64s(o, rel)[j], c, sh),
{
    if xvec_op_bt(o) {
        lemma_xop_from_bt_vec(o, rel, c, sh);
    } else if xmem_op_bt(o) || o is Entry || o is Ret {
    } else {
        lemma_xop_from_bt_scalar(o, rel, c, sh);
    }
}

/// [`lemma_xop_from_bt`] for a vector operation.
proof fn lemma_xop_from_bt_vec(o: Op, rel: u32, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        xvec_op_bt(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program_bt(#[trigger] x64s(o, rel)[j], c, sh),
{
    reveal(xvops);
}

/// [`lemma_xop_from_bt`] for a scalar operation: the backtracking file's
/// own by their lemmas, the shared ones by their lowering alone.
proof fn lemma_xop_from_bt_scalar(o: Op, rel: u32, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        x64_op_bt(o),
        xop_ok_bt(o, c, sh),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program_bt(#[trigger] x64s(o, rel)[j], c, sh),
{
    match o {
        Op::AddImm { .. } | Op::SubImm { .. } | Op::ChargeHeap { .. } | Op::ChargeCalls { .. } => {
            lemma_xop_from_bt_imm(o, rel, c, sh);
        },
        Op::AddReg { .. } | Op::Mov { .. } | Op::CmpReg { .. } => lemma_xop_from_bt_reg(o, rel, c, sh),
        _ => {},
    }
}

/// [`lemma_xop_from_bt_scalar`] for the adds, subtracts and charges with
/// an immediate: below 0x1000, a frame's bytes for x16.
proof fn lemma_xop_from_bt_imm(o: Op, rel: u32, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        x64_op_bt(o),
        xop_ok_bt(o, c, sh),
        o is AddImm || o is SubImm || o is ChargeHeap || o is ChargeCalls,
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program_bt(#[trigger] x64s(o, rel)[j], c, sh),
{
}

/// [`lemma_xop_from_bt_scalar`] for the register adds, moves and
/// compares: a spilled operand's word is a spill word or a stack
/// argument.
proof fn lemma_xop_from_bt_reg(o: Op, rel: u32, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        x64_op_bt(o),
        o is AddReg || o is Mov || o is CmpReg,
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xfrom_program_bt(#[trigger] x64s(o, rel)[j], c, sh),
{
}

/// JS7 over x86-64 backtracking code, at the operations: the x86-64
/// lowering of code whose aarch64 placement is the backtracking
/// certificate's (`btcheck::cert_bt`) and [`lowered`](super::btlowered::lowered)
/// for `c` (`btemit::emit`'s) is [`xlowered_bt`].
pub(crate) proof fn lemma_x64_lowered_bt(
    os: Seq<Op>,
    c: super::btenc::Ctx,
    ws: Seq<u32>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
)
    requires
        x64_code_bt(os),
        super::btlowered::lowered(a64_placed(os), c),
        super::btcheck::cert_bt(ws, a64_placed(os), fs, sh),
    ensures
        xlowered_bt(os, c, sh),
{
    assert forall|q: int, j: int| 0 <= q < os.len() && 0 <= j < xop(os, q).len() implies xfrom_program_bt(
        #[trigger] xop(os, q)[j],
        c,
        sh,
    ) by {
        let o = os[q];
        assert(x64_op_bt(o) || xmem_op_bt(o) || xvec_op_bt(o) || o is Entry || o is Ret);
        super::op::lemma_alen(o);
        super::op::lemma_a64s(o);
        super::op::lemma_placed_word(os, q, 0);
        super::op::lemma_a64_ats(os, q);
        let w = super::op::pos(os, q);
        assert(from_program_bt(a64_placed(os)[w], c));
        assert(check::wf_bt(a64_placed(os)[w]));
        assert(super::btcheck::ok_bt(fs[w], a64_placed(os)[w], sh));
        assert(xop_ok_bt(o, c, sh));
        lemma_xop_from_bt(o, xrel(os, q), c, sh);
    }
}

/// JS7 over x86-64 backtracking bytes: for [`xlowered_bt`] code, every
/// instruction the placed code holds (`op::x64::xcode`, at the byte the
/// model fetches it from), the prologue's and the epilogue's among them,
/// is [`xfrom_program_bt`], and the placed bytes there are its encoding.
pub(crate) proof fn lemma_x64_js7_bt(os: Seq<Op>, c: super::btenc::Ctx, sh: super::btcheck::Shape)
    requires
        x64_code_bt(os),
        xlowered_bt(os, c, sh),
    ensures
        forall|b: int|
            0 <= b < xcode(os).len() && #[trigger] xcode(os)[b] is Some ==> xfrom_program_bt(xcode(os)[b].unwrap(), c, sh)
                && b + xlen(xcode(os)[b].unwrap()) <= xbytes(os).len() && xbytes(os).subrange(
                b,
                b + xlen(xcode(os)[b].unwrap()),
            ) == enc(xcode(os)[b].unwrap()),
{
    super::op::x64::xbt::lemma_x64_code_bt_placed(os);
    assert forall|b: int| 0 <= b < xcode(os).len() && #[trigger] xcode(os)[b] is Some implies xfrom_program_bt(
        xcode(os)[b].unwrap(),
        c,
        sh,
    ) && b + xlen(xcode(os)[b].unwrap()) <= xbytes(os).len() && xbytes(os).subrange(
        b,
        b + xlen(xcode(os)[b].unwrap()),
    ) == enc(xcode(os)[b].unwrap()) by {
        let i = xcode(os)[b].unwrap();
        super::op::x64::lemma_x64_fetch_bytes(os, b, i);
        super::op::x64::lemma_x64_placed_from(os, b, i);
        let (q, j) = choose|q: int, j: int| 0 <= q < os.len() && 0 <= j < xop(os, q).len() && #[trigger] xop(os, q)[j] == i;
        assert(xfrom_program_bt(xop(os, q)[j], c, sh));
    }
}

} // verus!
