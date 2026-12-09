//! The backtracking JIT's encoder, layer 1 (docs/jit.md section
//! 3): a VM program ([`vm::Program`]) as aarch64 code, one
//! template per VM instruction, with the backtracking profile's ABI.
//!
//! Registers: x0 subject, x1 the current end (the window's length; the
//! checker admits `mov x1, x11` to move it, BT-send, which no template
//! emits yet), x2 the position, x3 the
//! block (the call's words, the variables, the program's data), x4 the
//! frame region's base, x5 the class map, x6 the frame top, x7 the frame
//! limit; w8 the match calls left, w9 the unit and then its class, x11
//! scratch, x13 the heap bytes left, x14 a frame's aux word, x15 a
//! repeat's count (or the unit an anchor or `\b` reads before the
//! position), x16 the frame being pushed or popped, x17 a repeat's start.
//! x18 to x30 and sp are never written.
//!
//! The block ([`B_CALLS`] ...): the call's words (the credit, the heap
//! room, the start offset, the flags and `\b`'s floor), then the variables
//! (the capture slots, the registers, the match start), then the
//! program's data (each repeat's counts, each `RegSet`'s value). A frame
//! is `4 + NV` words: the site, the position, the aux word, the heap
//! bytes left before the push, and the variables' snapshot. The calls
//! count `vm_run_c`'s fuel (VS8 bounds the VM's limit errors by it): one
//! per VM instruction step, charged for a whole straight-line block at its
//! head (`subs w8, w8, #k`), and one per backtrack onto a repeat's choice
//! point. A frame push charges the VM's frame bytes, and each variable
//! write while a frame is open the VM's trail bytes; any limit, and a full
//! frame region, bail (status 2) for the VM to rerun the attempt.
//! With no frame left the backtrack routine goes to the next start (BT-F):
//! the attempt from `B_AT` failed, so with `B_AT` at `B_HI` no match, else
//! one call charged for the next attempt, the start one on (within the
//! window) in `B_AT` and the match start, the slots from `B_UNSET` and the
//! registers from `B_ZERO`, and the first template again.
//!
//! A unit of the pattern reaches code only as a class index (`cmp w9`,
//! the class map partitions the units by every item's membership), with
//! one exception: a wide caseless item's member units (BT-wide, #1825,
//! `btwide::chk_insns`), each the immediate of a `cmp w9` of its own
//! (`templates::wide_unit`), one byte from 0x80 to 0xFF, at most 16 an
//! item (one to four members of two to four units). A count or value of
//! the pattern reaches code only through the block; a site id
//! (`movz w11`, `cmp w9`) is an index below the program's sites (JS7,
//! [`bt_lowered`]).
//!
//! Verified: every function here is total and indexes only in bounds,
//! every branch it records lands on a label placed inside the code, and
//! every word it returns is [`bt_lowered`]. Trusted: what each word does
//! (S-jit-2). `btvalidate::check_bt_program` checks the code against the
//! templates rebuilt from the program (`btsim::bt_code`), which JS3'
//! (`vm_run_c`) is to be proved from; nothing maps the code yet.

// Every `as` cast below is of a value the program bounds: a register or
// slot index below 4096 words, a class below 256, a site below 0x400, an offset within
// `MAX_WORDS` (two's complement into its field).
#![allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
// `Ctx` is ghost: it exists only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

use super::btcheck::Shape;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    ascii_class, ascii_led, first_item, first_test, lead_end, tests_ok, unit_ok, write_inst,
};
use super::btvalidate::{item_ok_x, unit_ok_x};
use crate::vm::prog::{Anchor, Class, Inst, LookKind, Newline, Program, RepeatMode};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// The most instructions the code may have (19-bit word offsets).
pub const MAX_WORDS: usize = 0x3_FFFF;

/// The block word holding the match calls left after the attempt's own.
pub const B_CALLS: u32 = 0;
/// The block word holding the heap bytes left.
pub const B_HEAP: u32 = 1;
/// The block word holding the caller's start offset.
pub const B_OFFSET: u32 = 2;
/// The block word that is 1 under `NOTEMPTY`.
pub const B_NOTEMPTY: u32 = 3;
/// The block word that is 1 under `NOTEMPTY_ATSTART`.
pub const B_NOTEMPTY_ATSTART: u32 = 4;
/// The block word that is 1 under `ENDANCHORED`.
pub const B_ENDANCHORED: u32 = 5;
/// The block word that is 1 under `NOTBOL`.
pub const B_NOTBOL: u32 = 6;
/// The block word that is 1 under `NOTEOL`.
pub const B_NOTEOL: u32 = 7;
/// The block word holding the floor `\b` looks back to
/// (`Bounds::floor`).
pub const B_FLOOR: u32 = 8;
/// The block word holding the last start the search tries (BT-F).
pub const B_HI: u32 = 9;
/// The block word holding an unset slot's word, `u64::MAX` (BT-F).
pub const B_UNSET: u32 = 10;
/// The block word holding 0, a register's first value (BT-F).
pub const B_ZERO: u32 = 11;
/// The result word: a match's end.
pub const B_END: u32 = 12;
/// The start of the attempt the code runs, which the next start follows
/// (BT-F).
pub const B_AT: u32 = 13;
/// The first variable word (slot 0).
pub const V0: u32 = 14;
/// The most variables (slots, registers and the match start) layer 1
/// encodes (BT-vars): a frame of `4 + MAX_VARS` words is below 512
/// words, so its byte size, 8 times that, is an `add`'s or `sub`'s
/// 12-bit immediate and the checker's frame (`btcheck::shape_ok`), and
/// a called group's end with its 63 returns, each restoring up to every
/// variable, is a template within 0x10000 words
/// (`btrecurse::rec_end_len_x`).
pub const MAX_VARS: u32 = 495;
/// The most capture groups layer 1 encodes: their slots, with group 0's
/// and the match start, within [`MAX_VARS`].
pub const MAX_CAPS: u32 = 246;
/// The most backtracking sites a program may have: a site id is below
/// 0x400, the operand table's bound on `cmp w9`'s and `movz w11`'s
/// immediates (`check::wf_bt`).
pub const MAX_SITES: u32 = 1023;

/// What the words may carry (JS7): the program's class count and site
/// count.
pub ghost struct Ctx {
    pub classes: int,
    pub sites: int,
}

/// `w` has the form `cmp wN, #imm` (N in bits 5 to 9, `imm` in bits 10
/// to 19).
pub open spec fn cmp_imm_form(w: u32) -> bool {
    w & 0xFFF0_001F == 0x7100_001F
}

/// `w` has the form `movz wT, #imm` (`imm` in bits 5 to 20).
pub open spec fn movz_form(w: u32) -> bool {
    w & 0xFFE0_0000 == 0x5280_0000
}

/// JS7 at the encoder, of one word [`encode`] emits: a compare with an
/// immediate is `cmp w9` with a class index, a site id or a constant
/// (`templates::cmp_const`: 0x80, `.`'s peek at a unit at or above it,
/// #835, `btsim::peek_insns`; `K`, `k`, `S`, `s`, #1440; `\R`'s
/// newlines, #1784; and `templates::wide_unit`, 0x80 to 0xFF, a wide
/// caseless member's unit, BT-wide, #1825, the one pattern value among
/// them), and a `movz` writes a status (0 to 3) into w0 or a site id
/// into w11. No other field carries a value of the pattern's.
pub open spec fn bt_lowered(w: u32, c: Ctx) -> bool {
    &&& cmp_imm_form(w) ==> {
        let imm = (w >> 10) & 0x3FF;
        (w >> 5) & 0x1F == 9 && ((imm as int) < c.classes || (imm as int) < c.sites || super::templates::cmp_const(
            imm,
        ))
    }
    &&& movz_form(w) ==> {
        let imm = (w >> 5) & 0xFFFF;
        let t = w & 0x1F;
        (t == 0 && imm <= 3) || (t == 11 && (imm as int) < c.sites)
    }
}

/// A word whose top byte is neither a `cmp wN, #imm`'s nor a `movz wT`'s
/// carries nothing JS7 bounds.
proof fn lemma_plain(w: u32, c: Ctx)
    requires
        w >> 24 != 0x71,
        w >> 24 != 0x52,
    ensures
        bt_lowered(w, c),
{
    assert(!cmp_imm_form(w) && !movz_form(w)) by (bit_vector)
        requires
            w >> 24 != 0x71,
            w >> 24 != 0x52,
    ;
}

/// A label.
type Label = usize;

/// A branch to patch once its label is placed.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
enum Fix {
    /// `b`: 26-bit offset.
    B,
    /// `b.cond`, `cbz`, `cbnz`: 19-bit offset at bit 5.
    Imm19,
}

/// `w` is a branch of `fix`'s kind.
spec fn kind(w: u32, fix: Fix) -> bool {
    match fix {
        Fix::B => w & 0xFC00_0000 == 0x1400_0000,
        Fix::Imm19 => {
            let top = w & 0xFF00_0000;
            top == 0x5400_0000 || top == 0xB400_0000 || top == 0xB500_0000 || top == 0x3400_0000 || top
                == 0x3500_0000
        },
    }
}

/// A branch of either kind carries nothing JS7 bounds, and is of one kind
/// only.
proof fn lemma_kind(w: u32, fix: Fix, c: Ctx)
    requires
        kind(w, fix),
    ensures
        bt_lowered(w, c),
        !(kind(w, Fix::B) && kind(w, Fix::Imm19)),
{
    assert(w & 0xFC00_0000 == 0x1400_0000 ==> w >> 24 != 0x71 && w >> 24 != 0x52 && w & 0xFF00_0000 != 0x5400_0000
        && w & 0xFF00_0000 != 0xB400_0000 && w & 0xFF00_0000 != 0xB500_0000 && w & 0xFF00_0000 != 0x3400_0000 && w
        & 0xFF00_0000 != 0x3500_0000) by (bit_vector);
    assert((w & 0xFF00_0000 == 0x5400_0000 || w & 0xFF00_0000 == 0xB400_0000 || w & 0xFF00_0000 == 0xB500_0000 || w
        & 0xFF00_0000 == 0x3400_0000 || w & 0xFF00_0000 == 0x3500_0000) ==> w >> 24 != 0x71 && w >> 24 != 0x52)
        by (bit_vector);
    lemma_plain(w, c);
}

/// The word offset in `w`'s branch field for `fix` (two's complement).
spec fn offset(w: u32, fix: Fix) -> int {
    match fix {
        Fix::B => {
            let f = (w & 0x03FF_FFFF) as int;
            if f >= 0x0200_0000 {
                f - 0x0400_0000
            } else {
                f
            }
        },
        Fix::Imm19 => {
            let f = ((w >> 5) & 0x7_FFFF) as int;
            if f >= 0x4_0000 {
                f - 0x8_0000
            } else {
                f
            }
        },
    }
}

/// The branch `fix` names is patched in `w`: its label is placed below the
/// code's end, and its word's field holds the offset to it.
spec fn lands(fix: (usize, Label, Fix), labels: Seq<Option<usize>>, w: Seq<u32>) -> bool {
    let (at, l, f) = fix;
    &&& at < w.len()
    &&& l < labels.len()
    &&& labels[l as int] matches Some(to) && to < w.len() && at + offset(w[at as int], f) == to
}

/// A `b` patched with `f` holds the offset `d` (or `-d`).
proof fn lemma_b(w: u32, f: u32, d: u32, back: bool)
    requires
        d < 0x4_0000,
        back ==> d > 0 && f == 0x0400_0000 - d,
        !back ==> f == d,
    ensures
        offset(w & 0xFC00_0000 | f, Fix::B) == if back {
            -(d as int)
        } else {
            d as int
        },
{
    assert((w & 0xFC00_0000 | f) & 0x03FF_FFFF == f) by (bit_vector)
        requires
            f < 0x0400_0000,
    ;
}

/// A `b.cond`, `cbz` or `cbnz` patched with `f` holds the offset `d` (or
/// `-d`).
proof fn lemma_imm19(w: u32, f: u32, d: u32, back: bool)
    requires
        d < 0x4_0000,
        back ==> d > 0 && f == 0x8_0000 - d,
        !back ==> f == d,
    ensures
        offset(w & 0xFF00_001F | f << 5, Fix::Imm19) == if back {
            -(d as int)
        } else {
            d as int
        },
{
    assert(((w & 0xFF00_001F | f << 5) >> 5) & 0x7_FFFF == f) by (bit_vector)
        requires
            f < 0x8_0000,
    ;
}

/// Code being emitted: the words, each label's place once placed, and the
/// branches to patch.
struct Asm {
    words: Vec<u32>,
    labels: Vec<Option<usize>>,
    fixes: Vec<(usize, Label, Fix)>,
    /// What the words may carry (JS7, `ok`).
    // Ghost: only the proofs read it.
    #[allow(dead_code)]
    c: Ghost<Ctx>,
}

/// The words the assembler emits whole: `ldrb w9, [x0, x2]`, `ldrb w9,
/// [x5, x9]`, `add x2, x2, #1`, `sub x2, x2, #1`, `bti c`, `ret` and `cmp
/// x2, x1`.
spec fn whole(w: u32) -> bool {
    w == 0x3862_6809 || w == 0x3869_68A9 || w == 0x9100_0442 || w == 0xD100_0442 || w == 0xD503_245F || w
        == 0xD65F_03C0 || w == 0xEB01_005F
}

/// `b`, the assembler `a` became, is still `ok` for the same context.
spec fn kept(a: Asm, b: Asm) -> bool {
    b.ok() && b.c == a.c
}

impl Asm {
    /// JS7 of the code so far, and every branch to patch is a word of its
    /// kind.
    spec fn ok(&self) -> bool {
        &&& forall|pc: int| 0 <= pc < self.words@.len() ==> bt_lowered(#[trigger] self.words@[pc], self.c@)
        &&& forall|j: int|
            0 <= j < self.fixes@.len() ==> (#[trigger] self.fixes@[j]).0 < self.words@.len() && kind(
                self.words@[self.fixes@[j].0 as int],
                self.fixes@[j].2,
            )
    }

    fn new(Ghost(c): Ghost<Ctx>) -> (r: Self)
        ensures
            r.ok(),
            r.c@ == c,
    {
        Asm { words: Vec::new(), labels: Vec::new(), fixes: Vec::new(), c: Ghost(c) }
    }

    fn label(&mut self) -> Label
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.labels.push(None);
        self.labels.len() - 1
    }

    /// Places `l` at the next word (a label that does not exist is
    /// ignored: its branches then fail `finish`).
    fn place(&mut self, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        if l < self.labels.len() {
            let at = self.words.len();
            self.labels[l] = Some(at);
        }
    }

    /// Emits `w`, one JS7 admits.
    fn emit(&mut self, w: u32)
        requires
            old(self).ok(),
            bt_lowered(w, old(self).c@),
        ensures
            kept(*old(self), *final(self)),
            final(self).words@ == old(self).words@.push(w),
            final(self).fixes@ == old(self).fixes@,
    {
        self.words.push(w);
        assert forall|j: int| 0 <= j < self.fixes@.len() implies (#[trigger] self.fixes@[j]).0 < self.words@.len()
            && kind(self.words@[self.fixes@[j].0 as int], self.fixes@[j].2) by {
            assert(old(self).fixes@[j].0 < old(self).words@.len());
        }
    }

    /// Emits `w`, whose top byte is neither a `cmp wN, #imm`'s nor a
    /// `movz`'s.
    fn plain(&mut self, w: u32)
        requires
            old(self).ok(),
            w >> 24 != 0x71,
            w >> 24 != 0x52,
        ensures
            kept(*old(self), *final(self)),
    {
        proof {
            lemma_plain(w, self.c@);
        }
        self.emit(w);
    }

    /// Emits `w`, one of the next start's vector skip's words with no
    /// field (`btsim::vscan_insns`).
    fn vword(&mut self, w: u32)
        requires
            old(self).ok(),
            w == 0xAD48_44B0 || w == 0xCB02_002A || w == 0xF100_415F || w == 0x3CE2_6800 || w == 0x6E30_8401
                || w == 0x6E21_3E24 || w == 0x0F0C_8485 || w == 0x9E66_00AA || w == 0x9100_4042 || w == 0xDAC0_014A
                || w == 0xDAC0_114A || w == 0x8B4A_0842 || w == 0xAD49_4CB2 || w == 0x6E32_8401 || w == 0x6E21_3E61
                || w == 0x4EA1_1C84,
        ensures
            kept(*old(self), *final(self)),
    {
        assert(w >> 24 != 0x71 && w >> 24 != 0x52) by (bit_vector)
            requires
                w == 0xAD48_44B0 || w == 0xCB02_002A || w == 0xF100_415F || w == 0x3CE2_6800 || w == 0x6E30_8401
                    || w == 0x6E21_3E24 || w == 0x0F0C_8485 || w == 0x9E66_00AA || w == 0x9100_4042 || w == 0xDAC0_014A
                    || w == 0xDAC0_114A || w == 0x8B4A_0842 || w == 0xAD49_4CB2 || w == 0x6E32_8401 || w == 0x6E21_3E61
                || w == 0x4EA1_1C84,
        ;
        self.plain(w);
    }

    /// Emits `w`, one of the words with no field ([`whole`]).
    fn word(&mut self, w: u32)
        requires
            old(self).ok(),
            whole(w),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(w >> 24 != 0x71 && w >> 24 != 0x52) by (bit_vector)
            requires
                w == 0x3862_6809 || w == 0x3869_68A9 || w == 0x9100_0442 || w == 0xD100_0442 || w == 0xD503_245F
                    || w == 0xD65F_03C0 || w == 0xEB01_005F,
        ;
        self.plain(w);
    }

    /// A branch to `l`: `word` with its offset field patched by `finish`.
    fn branch(&mut self, word: u32, l: Label, fix: Fix)
        requires
            old(self).ok(),
            kind(word, fix),
        ensures
            kept(*old(self), *final(self)),
    {
        let at = self.words.len();
        proof {
            lemma_kind(word, fix, self.c@);
        }
        self.emit(word);
        self.fixes.push((at, l, fix));
    }

    fn b(&mut self, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(0x1400_0000u32 & 0xFC00_0000 == 0x1400_0000) by (bit_vector);
        self.branch(0x1400_0000, l, Fix::B);
    }

    /// `b.cond` with the condition field `cb` (EQ 0, NE 1, HS 2, LO 3, HI 8,
    /// LS 9).
    fn b_cond(&mut self, cb: u32, l: Label)
        requires
            old(self).ok(),
            cb < 16,
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x5400_0000 | cb;
        assert(w & 0xFF00_0000 == 0x5400_0000) by (bit_vector)
            requires
                w == 0x5400_0000 | cb,
                cb < 16,
        ;
        self.branch(w, l, Fix::Imm19);
    }

    /// `cbz wR` / `cbnz wR`.
    fn cb_w(&mut self, r: u32, nz: bool, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = (if nz { 0x3500_0000u32 } else { 0x3400_0000u32 }) | (r & 0x1F);
        assert(w & 0xFF00_0000 == 0x3500_0000 || w & 0xFF00_0000 == 0x3400_0000) by (bit_vector)
            requires
                w == 0x3500_0000u32 | (r & 0x1F) || w == 0x3400_0000u32 | (r & 0x1F),
        ;
        self.branch(w, l, Fix::Imm19);
    }

    /// `cbz xR` / `cbnz xR`.
    fn cb_x(&mut self, r: u32, nz: bool, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = (if nz { 0xB500_0000u32 } else { 0xB400_0000u32 }) | (r & 0x1F);
        assert(w & 0xFF00_0000 == 0xB500_0000 || w & 0xFF00_0000 == 0xB400_0000) by (bit_vector)
            requires
                w == 0xB500_0000u32 | (r & 0x1F) || w == 0xB400_0000u32 | (r & 0x1F),
        ;
        self.branch(w, l, Fix::Imm19);
    }

    /// `cmp w9, #imm`: a class index or a site id.
    fn cmp_w9(&mut self, imm: u32)
        requires
            old(self).ok(),
            imm < 0x400,
            (imm as int) < old(self).c@.classes || (imm as int) < old(self).c@.sites || imm == 0x80,
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x7100_013F | imm << 10;
        assert(cmp_imm_form(w) && (w >> 10) & 0x3FF == imm && (w >> 5) & 0x1F == 9 && !movz_form(w)) by (bit_vector)
            requires
                w == 0x7100_013F | imm << 10,
                imm < 0x400,
        ;
        self.emit(w);
    }

    /// `movz wT, #imm`: a status into w0 or a site id into w11.
    fn movz(&mut self, t: u32, imm: u32)
        requires
            old(self).ok(),
            (t == 0 && imm <= 3) || (t == 11 && imm < 0x400 && (imm as int) < old(self).c@.sites),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x5280_0000 | imm << 5 | t;
        assert(movz_form(w) && (w >> 5) & 0xFFFF == imm && w & 0x1F == t && !cmp_imm_form(w)) by (bit_vector)
            requires
                w == 0x5280_0000 | imm << 5 | t,
                imm < 0x400,
                t < 32,
        ;
        self.emit(w);
    }

    /// An `ldr`/`str` of `xT` at `[xN, #8k]`: `fixed` its opcode and base
    /// bits (top byte 0xF9).
    fn mem(&mut self, fixed: u32, t: u32, k: u32)
        requires
            old(self).ok(),
            fixed == 0xF940_0060 || fixed == 0xF900_0060 || fixed == 0xF900_00C0 || fixed == 0xF940_0200,
        ensures
            kept(*old(self), *final(self)),
    {
        let w = fixed | (k & 0xFFF) << 10 | (t & 0x1F);
        assert(w >> 24 == 0xF9) by (bit_vector)
            requires
                w == fixed | (k & 0xFFF) << 10 | (t & 0x1F),
                fixed == 0xF940_0060 || fixed == 0xF900_0060 || fixed == 0xF900_00C0 || fixed == 0xF940_0200,
        ;
        self.plain(w);
    }

    /// `ldr xT, [x3, #8k]`.
    fn ldr_blk(&mut self, t: u32, k: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.mem(0xF940_0060, t, k);
    }

    /// `str xT, [x3, #8k]`.
    fn str_blk(&mut self, t: u32, k: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.mem(0xF900_0060, t, k);
    }

    /// `str xT, [x6, #8k]`.
    fn fr_str(&mut self, t: u32, k: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.mem(0xF900_00C0, t, k);
    }

    /// `ldr xT, [x16, #8k]`.
    fn fr_ldr(&mut self, t: u32, k: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.mem(0xF940_0200, t, k);
    }

    /// An arithmetic or move form `fixed | (a << 16 or << 10) | (n << 5) |
    /// d` whose top byte is `fixed`'s, which is neither 0x71 nor 0x52.
    fn op(&mut self, fixed: u32, hi: u32, n: u32, d: u32)
        requires
            old(self).ok(),
            fixed == 0x9100_0000 || fixed == 0xD100_0000 || fixed == 0xF100_0000 || fixed == 0xAA00_0000 || fixed
                == 0x8B00_0000 || fixed == 0xEB00_0000,
            hi < 0x4000,
        ensures
            kept(*old(self), *final(self)),
    {
        let w = fixed | hi << 10 | (n & 0x1F) << 5 | (d & 0x1F);
        assert(w >> 24 != 0x71 && w >> 24 != 0x52) by (bit_vector)
            requires
                w == fixed | hi << 10 | (n & 0x1F) << 5 | (d & 0x1F),
                fixed == 0x9100_0000 || fixed == 0xD100_0000 || fixed == 0xF100_0000 || fixed == 0xAA00_0000 || fixed
                    == 0x8B00_0000 || fixed == 0xEB00_0000,
                hi < 0x4000,
        ;
        self.plain(w);
    }

    /// `add xD, xN, #imm`.
    fn add_imm(&mut self, d: u32, n: u32, imm: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(imm & 0xFFF < 0x4000) by (bit_vector);
        self.op(0x9100_0000, imm & 0xFFF, n, d);
    }

    /// `sub xD, xN, #imm`.
    fn sub_imm(&mut self, d: u32, n: u32, imm: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(imm & 0xFFF < 0x4000) by (bit_vector);
        self.op(0xD100_0000, imm & 0xFFF, n, d);
    }

    /// `subs x13, x13, #imm`.
    fn subs_x13(&mut self, imm: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(imm & 0xFFF < 0x4000) by (bit_vector);
        self.op(0xF100_0000, imm & 0xFFF, 13, 13);
    }

    /// `subs w8, w8, #imm`: `imm` match calls charged. Its top byte is a
    /// `cmp wN, #imm`'s, but its destination is w8, not the zero register.
    fn subs_w8(&mut self, imm: u32)
        requires
            old(self).ok(),
            imm < 0x1000,
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x7100_0108 | imm << 10;
        assert(!cmp_imm_form(w) && !movz_form(w)) by (bit_vector)
            requires
                w == 0x7100_0108 | imm << 10,
                imm < 0x1000,
        ;
        self.emit(w);
    }

    /// `mov xD, xS`.
    fn mov(&mut self, d: u32, s: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(((s & 0x1F) << 6) < 0x4000) by (bit_vector);
        // `orr xD, xzr, xS`: Rm at 16, the zero register (31) at 5.
        self.op(0xAA00_0000, (s & 0x1F) << 6, 31, d);
    }

    /// `add xD, xN, xM`.
    fn add_reg(&mut self, d: u32, n: u32, m: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(((m & 0x1F) << 6) < 0x4000) by (bit_vector);
        self.op(0x8B00_0000, (m & 0x1F) << 6, n, d);
    }

    /// `cmp xN, xM`.
    fn cmp_reg(&mut self, n: u32, m: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(((m & 0x1F) << 6) < 0x4000) by (bit_vector);
        self.op(0xEB00_0000, (m & 0x1F) << 6, n, 31);
    }

    /// The code with every branch patched, or `None` when it is longer
    /// than [`MAX_WORDS`], a branch names a label never placed or placed
    /// at the end, or the branches are not in the order `branch` records
    /// them. Its words are [`bt_lowered`] (JS7).
    fn finish(self) -> (r: Option<Vec<u32>>)
        requires
            self.ok(),
        ensures
            r matches Some(w) ==> w@.len() == self.words@.len() && w@.len() <= MAX_WORDS
                && forall|j: int| 0 <= j < self.fixes@.len() ==> #[trigger] lands(self.fixes@[j], self.labels@, w@),
            r matches Some(w) ==> forall|pc: int| 0 <= pc < w@.len() ==> bt_lowered(#[trigger] w@[pc], self.c@),
    {
        let mut words = self.words;
        if words.len() > MAX_WORDS {
            return None;
        }
        let mut last: usize = 0;
        let mut i: usize = 0;
        while i < self.fixes.len()
            invariant
                i <= self.fixes@.len(),
                words@.len() == self.words@.len() <= MAX_WORDS,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.fixes@[j]).0 <= last,
                forall|j: int| 0 <= j < i ==> #[trigger] lands(self.fixes@[j], self.labels@, words@),
                forall|pc: int| 0 <= pc < words@.len() ==> bt_lowered(#[trigger] words@[pc], self.c@),
                forall|j: int|
                    0 <= j < self.fixes@.len() ==> (#[trigger] self.fixes@[j]).0 < words@.len() && kind(
                        words@[self.fixes@[j].0 as int],
                        self.fixes@[j].2,
                    ),
            decreases self.fixes@.len() - i,
        {
            let (at, l, fix) = self.fixes[i];
            if l >= self.labels.len() || at >= words.len() || (i > 0 && at <= last) {
                return None;
            }
            let to = match self.labels[l] {
                Some(to) => to,
                None => return None,
            };
            if to >= words.len() {
                return None;
            }
            let (back, d) = if to >= at {
                (false, to - at)
            } else {
                (true, at - to)
            };
            let w = words[at];
            proof {
                lemma_kind(w, fix, self.c@);
            }
            let patched = match fix {
                Fix::B => {
                    let f = if back {
                        (0x0400_0000 - d) as u32
                    } else {
                        d as u32
                    };
                    proof {
                        lemma_b(w, f, d as u32, back);
                    }
                    assert((w & 0xFC00_0000 | f) & 0xFC00_0000 == 0x1400_0000) by (bit_vector)
                        requires
                            w & 0xFC00_0000 == 0x1400_0000,
                            f < 0x0400_0000,
                    ;
                    w & 0xFC00_0000 | f
                },
                Fix::Imm19 => {
                    let f = if back {
                        (0x8_0000 - d) as u32
                    } else {
                        d as u32
                    };
                    proof {
                        lemma_imm19(w, f, d as u32, back);
                    }
                    assert((w & 0xFF00_001F | f << 5) & 0xFF00_0000 == w & 0xFF00_0000) by (bit_vector)
                        requires
                            f < 0x8_0000,
                    ;
                    w & 0xFF00_001F | f << 5
                },
            };
            proof {
                lemma_kind(patched, fix, self.c@);
            }
            let ghost before = words@;
            words.set(at, patched);
            assert forall|j: int| 0 <= j < self.fixes@.len() implies (#[trigger] self.fixes@[j]).0 < words@.len() && kind(
                words@[self.fixes@[j].0 as int],
                self.fixes@[j].2,
            ) by {
                if self.fixes@[j].0 == at {
                    assert(kind(w, self.fixes@[j].2));
                    assert(self.fixes@[j].2 == fix);
                }
            }
            assert forall|pc: int| 0 <= pc < words@.len() implies bt_lowered(#[trigger] words@[pc], self.c@) by {
                if pc != at {
                    assert(words@[pc] == before[pc]);
                }
            }
            assert(lands(self.fixes@[i as int], self.labels@, words@));
            assert forall|j: int| 0 <= j <= i implies #[trigger] lands(self.fixes@[j], self.labels@, words@) by {
                if j < i {
                    assert(lands(self.fixes@[j], self.labels@, before));
                    assert(self.fixes@[j].0 < at);
                    assert(words@[self.fixes@[j].0 as int] == before[self.fixes@[j].0 as int]);
                }
            }
            last = at;
            i += 1;
        }
        Some(words)
    }
}

/// The condition fields `b.cond` takes.
const EQ: u32 = 0;
const NE: u32 = 1;
const HS: u32 = 2;
const LO: u32 = 3;
const HI: u32 = 8;
const LS: u32 = 9;

/// The encoder's code for a program, and what the caller lays out for it.
#[derive(Debug)]
pub struct BtCode {
    /// The words.
    pub words: Vec<u32>,
    /// The layout the checker bounds the memory forms by.
    pub shape: Shape,
    /// The class map: each unit's class.
    pub classes: Vec<u8>,
    /// How many classes the map has.
    pub nclasses: u32,
    /// How many backtracking sites the program has.
    pub nsites: u32,
    /// The program's data words, from block word `V0 + vars`.
    pub data: Vec<u64>,
    /// The capture slots, `2 (captures + 1)`.
    pub slots: u32,
    /// The registers.
    pub regs: u32,
    /// The map has the bail class (`btsim::bchk`): its last class holds
    /// every unit at or above 0x80, and every unit read bails on it.
    pub bail: bool,
    /// The next start's vector skip's ranges (`btsim::vk_of`): each one's
    /// first unit and the span after it, the 64 bytes the C API puts past the
    /// class map.
    pub vlo: u8,
    pub vspan: u8,
    pub vlo2: u8,
    pub vspan2: u8,
    /// The fold table (BT-ref-i): the tables' lower-case map, which the C
    /// API puts at `btcheck::FOLD` past the class map.
    pub fold: Vec<u8>,
}

/// The slot of [`refine`]'s table for a unit of class `c` that `pred` says
/// `b` of.
spec fn key_of(c: u8, b: bool) -> int {
    2 * (c as int) + if b {
        1int
    } else {
        0int
    }
}

/// `units` (256 of them) refined by `pred`: two units share a class
/// after only when they shared one before and `pred` says the same of
/// both. Class numbers stay below 256 and are dense from 0.
pub(crate) fn refine(cls: &Vec<u8>, pred: &Vec<bool>) -> (r: (Vec<u8>, u32))
    requires
        cls@.len() == 256,
        pred@.len() == 256,
    ensures
        r.0@.len() == 256,
        1 <= r.1 <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] r.0@[u] as int) < r.1,
        forall|u: int, v: int|
            0 <= u < 256 && 0 <= v < 256 && #[trigger] r.0@[u] == #[trigger] r.0@[v] ==> cls@[u] == cls@[v] && pred@[u]
                == pred@[v],
{
    let mut ids: Vec<u32> = Vec::with_capacity(512);
    let mut q = 0;
    while q < 512
        invariant
            q <= 512,
            ids@.len() == q,
            forall|j: int| 0 <= j < q ==> #[trigger] ids@[j] == u32::MAX,
        decreases 512 - q,
    {
        ids.push(u32::MAX);
        q += 1;
    }
    let mut out: Vec<u8> = Vec::with_capacity(256);
    let mut next: u32 = 0;
    let mut u: usize = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            pred@.len() == 256,
            ids@.len() == 512,
            u <= 256,
            out@.len() == u,
            next <= u,
            u > 0 ==> next >= 1,
            forall|j: int| 0 <= j < 512 ==> #[trigger] ids@[j] == u32::MAX || ids@[j] < next,
            forall|j: int| 0 <= j < u ==> (#[trigger] out@[j] as int) < next,
            forall|a: int, b: int|
                0 <= a < 512 && 0 <= b < 512 && a != b && #[trigger] ids@[a] != u32::MAX ==> #[trigger] ids@[b] != ids@[a],
            forall|j: int|
                0 <= j < u ==> ids@[key_of(cls@[j], pred@[j])] == #[trigger] out@[j] as u32 && ids@[key_of(cls@[j], pred@[j])]
                    != u32::MAX,
        decreases 256 - u,
    {
        let key = 2 * (cls[u] as usize) + if pred[u] { 1 } else { 0 };
        assert(key == key_of(cls@[u as int], pred@[u as int]));
        if ids[key] == u32::MAX {
            ids.set(key, next);
            next += 1;
        }
        let id = ids[key];
        out.push(id as u8);
        u += 1;
    }
    proof {
        assert forall|a: int, b: int| 0 <= a < 256 && 0 <= b < 256 && #[trigger] out@[a] == #[trigger] out@[b] implies cls@[a]
            == cls@[b] && pred@[a] == pred@[b] by {
            let ka = key_of(cls@[a], pred@[a]);
            let kb = key_of(cls@[b], pred@[b]);
            assert(ids@[ka] == out@[a] as u32);
            assert(ids@[kb] == out@[b] as u32);
            if ka != kb {
                assert(ids@[kb] != ids@[ka]);
            }
        }
    }
    (out, next)
}

/// The units `inst` passes, as a local item of the 8-bit, non-UTF
/// program `p` (a literal's are its first unit's): `None` for an item
/// layer 1 does not encode.
fn item_units(p: &Program<u8>, inst: Inst) -> (r: Option<Vec<bool>>)
    ensures
        r matches Some(v) ==> v@.len() == 256,
{
    let nl: u32 = match p.newline {
        Newline::Lf => 10,
        Newline::Cr => 13,
        Newline::Nul => 0,
        _ => 0x100,
    };
    let mut v: Vec<bool> = Vec::with_capacity(256);
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            v@.len() == u,
        decreases 256 - u,
    {
        let b = match inst {
            Inst::Char(c) => u == c,
            Inst::CharCaseless(a, c) => u == a || u == c,
            Inst::NotChar(c) => u != c,
            Inst::NotCharCaseless(a, c) => u != a && u != c,
            Inst::Any => true,
            Inst::AnyUnit => true,
            Inst::AnyNotNewline => {
                if nl == 0x100 {
                    return None;
                }
                u != nl
            },
            Inst::Class(i) => {
                if i as usize >= p.classes.len() {
                    return None;
                }
                let c = &p.classes[i as usize];
                if !super::btvalidate::props_ok_x(c) {
                    return None;
                }
                super::btvalidate::class_has(c, u)
            },
            Inst::Prop { prop, negated } => {
                if !super::btprop::prop_item_x(inst) {
                    return None;
                }
                super::btprop::prop_unit_x(prop, negated, u)
            },
            _ => return None,
        };
        v.push(b);
        u += 1;
    }
    Some(v)
}

/// The newline unit of `p`'s convention when it is one unit (LF, CR or
/// NUL); 0x100 otherwise.
pub(crate) fn nl_of(p: &Program<u8>) -> (r: u32)
    ensures
        r <= 0x100,
{
    match p.newline {
        Newline::Lf => 10,
        Newline::Cr => 13,
        Newline::Nul => 0,
        _ => 0x100,
    }
}

/// The units that are the newline when it is one unit: none otherwise.
fn nl_units(p: &Program<u8>) -> (r: Vec<bool>)
    ensures
        r@.len() == 256,
{
    let nl = nl_of(p);
    let mut v: Vec<bool> = Vec::with_capacity(256);
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            v@.len() == u,
        decreases 256 - u,
    {
        v.push(u == nl);
        u += 1;
    }
    v
}

/// The word units by `p`'s character tables (`\b` without UCP).
pub(crate) fn word_units(p: &Program<u8>) -> (r: Vec<bool>)
    ensures
        r@.len() == 256,
{
    let mut v: Vec<bool> = Vec::with_capacity(256);
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            v@.len() == u,
        decreases 256 - u,
    {
        v.push(p.tables.is_word(u as u8));
        u += 1;
    }
    v
}

/// The anchor reads the newline convention (`btsim::reads_nl`).
pub(crate) fn reads_nl(an: Anchor) -> bool {
    match an {
        Anchor::SubjectEndOrNewline | Anchor::CircMultiline { .. } | Anchor::DollarMultiline => true,
        Anchor::Dollar { endonly } => !endonly,
        _ => false,
    }
}

/// The units equal to `c`.
pub(crate) fn unit_is(c: u8) -> (r: Vec<bool>)
    ensures
        r@.len() == 256,
{
    let mut v: Vec<bool> = Vec::with_capacity(256);
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            v@.len() == u,
        decreases 256 - u,
    {
        v.push(u == c as u32);
        u += 1;
    }
    v
}

/// Which classes of the map `cls` (of `n` classes) hold the units of
/// `units`, and how many.
fn classes_of(cls: &Vec<u8>, n: u32, units: &Vec<bool>) -> (r: (Vec<bool>, u32))
    requires
        cls@.len() == 256,
        units@.len() == 256,
        n <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < n,
    ensures
        r.0@.len() == n,
        r.1 <= n,
        forall|u: int| 0 <= u < 256 && #[trigger] units@[u] ==> r.0@[cls@[u] as int],
{
    let mut ins: Vec<bool> = Vec::with_capacity(n as usize);
    let mut c: u32 = 0;
    while c < n
        invariant
            c <= n,
            ins@.len() == c,
        decreases n - c,
    {
        ins.push(false);
        c += 1;
    }
    let mut u = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            units@.len() == 256,
            ins@.len() == n,
            forall|q: int| 0 <= q < 256 ==> (#[trigger] cls@[q] as int) < n,
            u <= 256,
            forall|w: int| 0 <= w < u && #[trigger] units@[w] ==> ins@[cls@[w] as int],
        decreases 256 - u,
    {
        if units[u] {
            ins.set(cls[u] as usize, true);
        }
        u += 1;
    }
    let mut k: u32 = 0;
    let mut c: u32 = 0;
    while c < n
        invariant
            c <= n,
            k <= c,
            ins@.len() == n,
            forall|w: int| 0 <= w < 256 && #[trigger] units@[w] ==> ins@[cls@[w] as int],
        decreases n - c,
    {
        if ins[c as usize] {
            k += 1;
        }
        c += 1;
    }
    (ins, k)
}

/// What the encoder knows of the program while it emits: the class map,
/// the label of each instruction's head, the backtrack routine's, the
/// exits', and each instruction's site and data word.
struct Plan {
    cls: Vec<u8>,
    nclasses: u32,
    nsites: u32,
    heads: Vec<Label>,
    back: Label,
    nomatch: Label,
    bail: Label,
    /// The bail class's exit (status 3).
    bail3: Label,
    /// Each instruction's site, `u32::MAX` for none.
    site: Vec<u32>,
    /// Each instruction's first data word (a block index), or 0.
    data: Vec<u32>,
    /// Each instruction's charge: at the head of a straight-line block,
    /// the block's instructions (below 4096); 0 inside one.
    chg: Vec<u32>,
    /// The variables: `V0` on are the slots, then the registers, then the
    /// match start.
    nslots: u32,
    nregs: u32,
    nv: u32,
    /// The VM's frame and trail record sizes, its heap figures.
    frame_bytes: u32,
    undo_bytes: u32,
    /// The map's last class is the bail class (`btsim::bchk`): every unit
    /// read bails on it.
    bclass: bool,
}

/// The plan is for `a`'s context and a program of `n` instructions.
spec fn plan_ok(pl: &Plan, a: &Asm, n: int) -> bool {
    &&& pl.cls@.len() == 256
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] pl.cls@[u] as int) < pl.nclasses
    &&& pl.nclasses <= 256
    &&& a.c@.classes == pl.nclasses as int
    &&& a.c@.sites == pl.nsites as int
    &&& pl.nsites <= MAX_SITES
    &&& pl.heads@.len() == n
    &&& pl.site@.len() == n
    &&& pl.data@.len() == n
    &&& forall|k: int| 0 <= k < n ==> #[trigger] pl.site@[k] == u32::MAX || pl.site@[k] < pl.nsites
    &&& 1 <= pl.nv <= MAX_VARS
    &&& pl.nslots + pl.nregs + 1 == pl.nv
    &&& pl.nslots <= MAX_VARS
    &&& pl.nregs <= MAX_VARS
    &&& forall|k: int| 0 <= k < n ==> #[trigger] pl.data@[k] < 0x3000
    &&& pl.chg@.len() == n
    &&& forall|k: int| 0 <= k < n ==> #[trigger] pl.chg@[k] < 0x1000
    &&& pl.bclass ==> 1 <= pl.nclasses
}

/// The bail class's compare after a unit's class is loaded into w9
/// (`btsim::bchk`): to the bail exit when it is the bail class.
fn bail_check(a: &mut Asm, pl: &Plan)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
    ensures
        kept(*old(a), *final(a)),
{
    if pl.bclass {
        a.cmp_w9(pl.nclasses - 1);
        a.b_cond(EQ, pl.bail3);
    }
}

/// The class set `ins` (`k` of its classes in) without the bail class:
/// no test passes a unit of it (`btsim::sets_ok`).
fn drop_b(pl: &Plan, ins: Vec<bool>, k: u32) -> (r: (Vec<bool>, u32))
    requires
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
        pl.bclass ==> 1 <= pl.nclasses,
    ensures
        r.0@.len() == pl.nclasses,
        r.1 <= pl.nclasses,
{
    if pl.bclass && ins[(pl.nclasses - 1) as usize] {
        let mut v = ins;
        v.set((pl.nclasses - 1) as usize, false);
        (v, if k > 0 { k - 1 } else { 0 })
    } else {
        (ins, k)
    }
}

/// Charges `c` match calls, one per VM instruction step (`vm_run_c`'s
/// fuel) of a straight-line block, at its head: bails when fewer are left.
fn charge(a: &mut Asm, pl: &Plan, c: u32)
    requires
        old(a).ok(),
        c < 0x1000,
    ensures
        kept(*old(a), *final(a)),
{
    if c > 0 {
        a.subs_w8(c);
        a.b_cond(LO, pl.bail);
    }
}

/// Branches to `fail` unless the unit at x2 is in `units`; advances x2
/// past it when it is. The units are tested through their classes: `cmp
/// w9, #c` against the fewer of the classes in and out. With `bb`, the
/// bail class's compare follows the class load (a narrow lone item's
/// tests have none, `btnarrow::ibail`).
fn unit_test(a: &mut Asm, pl: &Plan, units: &Vec<bool>, bb: bool, fail: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        units@.len() == 256,
    ensures
        kept(*old(a), *final(a)),
{
    let (ins, k) = classes_of(&pl.cls, pl.nclasses, units);
    let (ins, k) = drop_b(pl, ins, k);
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HS, fail);
    if k < pl.nclasses {
        a.word(0x3862_6809);  // ldrb w9, [x0, x2]
        a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
        if bb {
            bail_check(a, pl);
        }
        let take = k <= pl.nclasses - k;
        let ok = a.label();
        let mut c: u32 = 0;
        while c < pl.nclasses
            invariant
                a.ok(),
                a.c == old(a).c,
                plan_ok(pl, a, pl.heads@.len() as int),
                ins@.len() == pl.nclasses,
            decreases pl.nclasses - c,
        {
            if ins[c as usize] == take {
                a.cmp_w9(c);
                a.b_cond(EQ, if take { ok } else { fail });
            }
            c += 1;
        }
        if take {
            a.b(fail);
            a.place(ok);
        }
    }
    a.word(0x9100_0442);  // add x2, x2, #1
}

/// Charges a variable write's trail record while a frame is open, as the
/// VM records an undo then: bails when the heap runs out.
fn trail(a: &mut Asm, pl: &Plan)
    requires
        old(a).ok(),
    ensures
        kept(*old(a), *final(a)),
{
    let skip = a.label();
    a.cmp_reg(6, 4);
    a.b_cond(EQ, skip);
    a.subs_x13(pl.undo_bytes);
    a.b_cond(LO, pl.bail);
    a.place(skip);
}

/// The backtrack routine's dispatch over the sites `lo..hi`
/// (`btsim::disp_tree`), a miss going to `miss`: at the middle site, `cmp
/// w9, #mid; b.eq` to its resume template `res[mid]` and `b.lo` to the
/// tree over `lo..mid`, which follows the tree over `mid + 1..hi`. Each
/// call halves `hi - lo`: at most 11 calls deep over 1023 sites.
fn disp_tree_enc(a: &mut Asm, res: &Vec<Label>, lo: u32, hi: u32, miss: Label)
    requires
        old(a).ok(),
        lo <= hi <= MAX_SITES,
        hi as int <= old(a).c@.sites,
        hi as int <= res@.len(),
    ensures
        kept(*old(a), *final(a)),
    decreases hi - lo,
{
    if lo >= hi {
        a.b(miss);
        return;
    }
    let mid = lo + (hi - lo) / 2;
    a.cmp_w9(mid);
    a.b_cond(EQ, res[mid as usize]);
    let left = a.label();
    a.b_cond(LO, left);
    disp_tree_enc(a, res, mid + 1, hi, miss);
    a.place(left);
    disp_tree_enc(a, res, lo, mid, miss);
}

/// Pushes a frame for site `s` at x2 with aux x14 and the variables'
/// snapshot: bails when the region is full or the heap runs out. The
/// match call the frame takes was charged before it, with its block's.
fn push(a: &mut Asm, pl: &Plan, s: u32)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        s < pl.nsites,
    ensures
        kept(*old(a), *final(a)),
{
    let fsb = 8 * (4 + pl.nv);
    a.add_imm(16, 6, fsb);
    a.cmp_reg(16, 7);
    a.b_cond(HI, pl.bail);
    a.fr_str(13, 3);
    a.subs_x13(pl.frame_bytes);
    a.b_cond(LO, pl.bail);
    a.movz(11, s);
    a.fr_str(11, 0);
    a.fr_str(2, 1);
    a.fr_str(14, 2);
    let mut j: u32 = 0;
    while j < pl.nv
        invariant
            a.ok(),
            a.c == old(a).c,
            pl.nv <= MAX_VARS,
        decreases pl.nv - j,
    {
        a.ldr_blk(11, V0 + j);
        a.fr_str(11, 4 + j);
        j += 1;
    }
    a.mov(6, 16);
}

/// The repeat at `k` of the local item `units`: the run, then its floor
/// or its counts left, and its frame when it has counts to try.
fn repeat(a: &mut Asm, pl: &Plan, k: usize, units: &Vec<bool>, mode: RepeatMode, pk: bool)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        k < pl.heads@.len(),
        units@.len() == 256,
        mode != RepeatMode::Possessive ==> pl.site@[k as int] < pl.nsites,
    ensures
        kept(*old(a), *final(a)),
{
    let d = pl.data[k];
    let lp = a.label();
    let done = a.label();
    let lazy = matches!(mode, RepeatMode::Lazy);
    if lazy {
        a.ldr_blk(15, d);
    } else {
        a.mov(17, 2);
        a.ldr_blk(15, d + 1);
    }
    // With `pk` (`.` in a program with the bail class), the run that took
    // all its counts peeks at the unit after it (`btsim::pk_tail`).
    let pkl = a.label();
    a.place(lp);
    a.cb_x(15, false, if pk { pkl } else { done });
    // A greedy run ends where the item fails; a lazy one's minimum must
    // match.
    let stop = if lazy { pl.back } else { done };
    unit_test(a, pl, units, pl.bclass, stop);
    a.sub_imm(15, 15, 1);
    a.b(lp);
    if pk {
        a.place(pkl);
        peek(a, pl, done);
    }
    a.place(done);
    let next = a.label();
    if lazy {
        a.ldr_blk(14, d + 1);
        a.cb_x(14, false, next);
        push(a, pl, pl.site[k]);
    } else {
        a.ldr_blk(15, d);
        a.add_reg(14, 17, 15);
        a.cmp_reg(2, 14);
        a.b_cond(LO, pl.back);
        if matches!(mode, RepeatMode::Greedy) {
            a.b_cond(LS, next);
            push(a, pl, pl.site[k]);
        }
    }
    a.place(next);
}

/// The resume template of the repeat at `k` (site `s`), from a popped
/// frame (x2 its position, x14 its aux): a greedy repeat gives one back,
/// a lazy one takes one more, and either pushes its frame again while it
/// has counts left; then on after the item.
fn resume_repeat(a: &mut Asm, pl: &Plan, k: usize, units: &Vec<bool>, lazy: bool, bounded: bool, pk: bool)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        k < 4096,
        k + 2 < pl.heads@.len(),
        pl.site@[k as int] < pl.nsites,
        units@.len() == 256,
    ensures
        kept(*old(a), *final(a)),
{
    let cont = a.label();
    // Backtracking onto a repeat's choice point is a step of its own.
    charge(a, pl, 1);
    if lazy {
        a.cb_x(14, false, pl.bail);
        unit_test(a, pl, units, pl.bclass, pl.back);
        if pk {
            // `.`'s peek (`btsim::pk_tail`).
            let on = a.label();
            peek(a, pl, on);
            a.place(on);
        }
        if bounded {
            a.sub_imm(14, 14, 1);
            a.cb_x(14, false, cont);
        }
    } else {
        a.cmp_reg(2, 14);
        a.b_cond(LS, pl.bail);
        a.word(0xD100_0442);  // sub x2, x2, #1
        a.cmp_reg(2, 14);
        a.b_cond(LS, cont);
    }
    push(a, pl, pl.site[k]);
    a.place(cont);
    a.b(pl.heads[k + 2]);
}

/// The match: unless `NOTEMPTY`, `NOTEMPTY_ATSTART` or `ENDANCHORED`
/// refuse it (`match_ok`), the end into the result word and status 1.
fn on_match(a: &mut Asm, pl: &Plan)
    requires
        old(a).ok(),
        1 <= pl.nv <= MAX_VARS,
        pl.nslots + pl.nregs + 1 == pl.nv,
    ensures
        kept(*old(a), *final(a)),
{
    let vstart = V0 + pl.nslots + pl.nregs;
    let nonempty = a.label();
    let ends = a.label();
    a.ldr_blk(11, vstart);
    a.cmp_reg(2, 11);
    a.b_cond(NE, nonempty);
    a.ldr_blk(11, B_NOTEMPTY);
    a.cb_w(11, true, pl.back);
    a.ldr_blk(11, B_NOTEMPTY_ATSTART);
    a.cb_w(11, false, nonempty);
    a.ldr_blk(15, B_OFFSET);
    a.ldr_blk(11, vstart);
    a.cmp_reg(11, 15);
    a.b_cond(EQ, pl.back);
    a.place(nonempty);
    a.ldr_blk(11, B_ENDANCHORED);
    a.cb_w(11, false, ends);
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(NE, pl.back);
    a.place(ends);
    a.str_blk(2, B_END);
    a.movz(0, 1);
    a.word(0xD65F_03C0);  // ret
}

/// A case-sensitive backreference to group `g` (`btsim::ref_insns`): the
/// group's start and end from its slots into x15 and x14; with `unset`
/// (`PCRE2_MATCH_UNSET_BACKREF`) an unset slot goes on at once; an end
/// past the window or a start past the end backtracks, and so does a span
/// longer than the rest of the window; then a unit loop against the window
/// at x2, which advances x2 on every turn it takes back.
fn backref(a: &mut Asm, pl: &Plan, g: u32, unset: bool)
    requires
        old(a).ok(),
        g <= MAX_CAPS,
    ensures
        kept(*old(a), *final(a)),
{
    let next = a.label();
    let lp = a.label();
    a.ldr_blk(15, V0 + 2 * g);
    a.ldr_blk(14, V0 + 2 * g + 1);
    if unset {
        a.add_imm(11, 15, 1);
        a.cb_x(11, false, next);
        a.add_imm(11, 14, 1);
        a.cb_x(11, false, next);
    }
    a.cmp_reg(14, 1);
    a.b_cond(HI, pl.back);
    a.cmp_reg(15, 14);
    a.b_cond(HI, pl.back);
    a.add_reg(11, 14, 2);
    a.add_reg(10, 1, 15);
    a.cmp_reg(11, 10);
    a.b_cond(HI, pl.back);
    a.place(lp);
    a.cmp_reg(15, 14);
    a.b_cond(HS, next);
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HS, pl.back);
    a.cmp_reg(15, 1);
    a.b_cond(HS, pl.back);
    assert(0x3862_680Au32 >> 24 != 0x71 && 0x3862_680Au32 >> 24 != 0x52 && 0x386F_680Bu32 >> 24 != 0x71
        && 0x386F_680Bu32 >> 24 != 0x52 && 0x6B0B_015Fu32 >> 24 != 0x71 && 0x6B0B_015Fu32 >> 24 != 0x52) by (bit_vector);
    a.plain(0x3862_680A);  // ldrb w10, [x0, x2]
    a.plain(0x386F_680B);  // ldrb w11, [x0, x15]
    a.plain(0x6B0B_015F);  // cmp w10, w11
    a.b_cond(NE, pl.back);
    if pl.bclass {
        // The unit that matched, at or above 0x80, bails (`btsim::ref_loop_insns`, #835).
        a.word(0x3862_6809);  // ldrb w9, [x0, x2]
        a.cmp_w9(0x80);
        a.b_cond(HS, pl.bail3);
    }
    a.word(0x9100_0442);  // add x2, x2, #1
    a.add_imm(15, 15, 1);
    a.b(lp);
    a.place(next);
}

/// With a unit's class in w9, branches to `yes` when the class is in
/// `ins` (`k` of them), else to `no` (`btsim::cls_insns`): `cmp w9, #c;
/// b.eq` over the fewer of the classes in and out, then `b` to the other.
fn class_test(a: &mut Asm, pl: &Plan, ins: &Vec<bool>, k: u32, yes: Label, no: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    let take = k <= pl.nclasses - k;
    let mut c: u32 = 0;
    while c < pl.nclasses
        invariant
            a.ok(),
            a.c == old(a).c,
            plan_ok(pl, a, pl.heads@.len() as int),
            ins@.len() == pl.nclasses,
        decreases pl.nclasses - c,
    {
        if ins[c as usize] == take {
            a.cmp_w9(c);
            a.b_cond(EQ, if take { yes } else { no });
        }
        c += 1;
    }
    a.b(if take { no } else { yes });
}

/// `.`'s peek (`btsim::peek_insns`, #835): on to `on` at the window's end
/// or at a unit below 0x80 there, else the bail class's exit.
fn peek(a: &mut Asm, pl: &Plan, on: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
    ensures
        kept(*old(a), *final(a)),
{
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HS, on);
    a.word(0x3862_6809);  // ldrb w9, [x0, x2]
    a.cmp_w9(0x80);
    a.b_cond(HS, pl.bail3);
}

/// Branches to `end` at the window's end, else to `yes` or `no` as the
/// unit at x2 is in `ins` or not (`btsim::probe_at`); x2 does not move.
fn probe_at(a: &mut Asm, pl: &Plan, ins: &Vec<bool>, k: u32, end: Label, yes: Label, no: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HS, end);
    a.word(0x3862_6809);  // ldrb w9, [x0, x2]
    a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
    bail_check(a, pl);
    class_test(a, pl, ins, k, yes, no);
}

/// With x2 past 0, branches to `yes` or `no` as the unit before x2 is in
/// `ins` or not (`btsim::probe_before`), its index in x15.
fn probe_before(a: &mut Asm, pl: &Plan, ins: &Vec<bool>, k: u32, yes: Label, no: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    a.sub_imm(15, 2, 1);
    a.cmp_reg(15, 1);
    a.b_cond(HS, pl.bail);
    assert(0x386F_6809u32 >> 24 != 0x71 && 0x386F_6809u32 >> 24 != 0x52) by (bit_vector);
    a.plain(0x386F_6809);  // ldrb w9, [x0, x15]
    a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
    bail_check(a, pl);
    class_test(a, pl, ins, k, yes, no);
}

/// `\Z`'s test (`btsim::zed_insns`): to `e` at the window's end or one
/// unit before it at a newline (`ins` its classes), else backtracks.
fn zed(a: &mut Asm, pl: &Plan, ins: &Vec<bool>, k: u32, e: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(EQ, e);
    a.add_imm(15, 2, 1);
    a.cmp_reg(15, 1);
    a.b_cond(NE, pl.back);
    probe_at(a, pl, ins, k, pl.back, e, pl.back);
}

/// The anchor `an` (`btsim::anchor_insns`): on where it holds, else
/// backtracks; `ins` the classes of the newline unit (`k` of them), read
/// by `\Z`, `$` and the multiline forms only.
fn anchor(a: &mut Asm, pl: &Plan, an: Anchor, ins: &Vec<bool>, k: u32)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    let e = a.label();
    match an {
        Anchor::SubjectStart => a.cb_x(2, true, pl.back),
        Anchor::SubjectEnd => {
            a.word(0xEB01_005F);  // cmp x2, x1
            a.b_cond(NE, pl.back);
        },
        Anchor::MatchStart => {
            a.ldr_blk(11, B_OFFSET);
            a.cmp_reg(2, 11);
            a.b_cond(NE, pl.back);
        },
        Anchor::Circ => {
            a.cb_x(2, true, pl.back);
            a.ldr_blk(11, B_NOTBOL);
            a.cb_w(11, true, pl.back);
        },
        Anchor::Dollar { endonly } => {
            a.ldr_blk(11, B_NOTEOL);
            a.cb_w(11, true, pl.back);
            if endonly {
                a.word(0xEB01_005F);  // cmp x2, x1
                a.b_cond(NE, pl.back);
            } else {
                zed(a, pl, ins, k, e);
            }
        },
        Anchor::SubjectEndOrNewline => zed(a, pl, ins, k, e),
        Anchor::DollarMultiline => {
            let at_end = a.label();
            probe_at(a, pl, ins, k, at_end, e, pl.back);
            a.place(at_end);
            a.ldr_blk(11, B_NOTEOL);
            a.cb_w(11, true, pl.back);
        },
        Anchor::CircMultiline { alt_circumflex } => {
            let past = a.label();
            a.cb_x(2, true, past);
            a.ldr_blk(11, B_NOTBOL);
            a.cb_w(11, true, pl.back);
            a.b(e);
            a.place(past);
            if !alt_circumflex {
                a.word(0xEB01_005F);  // cmp x2, x1
                a.b_cond(EQ, pl.back);
                if pl.bclass {
                    // The unit at the position (`btsim::cml_pk`, #835).
                    let on = a.label();
                    peek(a, pl, on);
                    a.place(on);
                }
            }
            probe_before(a, pl, ins, k, e, pl.back);
        },
    }
    a.place(e);
}

/// `\b`, or `\B` when `negated` (`btsim::wb_insns`): the unit before x2 a
/// word unit when x2 is past the floor word and its class is in `ins`
/// (`k` of them), the unit at x2 one when it is left and its class is;
/// on where they differ (`\B`: where they do not), else backtracks.
fn boundary(a: &mut Asm, pl: &Plan, negated: bool, ins: &Vec<bool>, k: u32)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
        k <= pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    let bw = a.label();
    let bn = a.label();
    let e = a.label();
    let (rne, req) = if negated { (pl.back, e) } else { (e, pl.back) };
    a.ldr_blk(11, B_FLOOR);
    a.cmp_reg(2, 11);
    a.b_cond(LS, bn);
    probe_before(a, pl, ins, k, bw, bn);
    a.place(bw);
    probe_at(a, pl, ins, k, rne, req, rne);
    a.place(bn);
    probe_at(a, pl, ins, k, req, rne, req);
    a.place(e);
}

/// A one-step lookaround's unit test (`btsim::lut_insns`): to `fail`
/// unless the unit at the cursor x15 is in the window and in `units`, else
/// the cursor one on; with the bail class, to the bail exit at a unit of
/// it. x2 does not move.
fn look_unit(a: &mut Asm, pl: &Plan, units: &Vec<bool>, fail: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        units@.len() == 256,
    ensures
        kept(*old(a), *final(a)),
{
    let (ins, k) = classes_of(&pl.cls, pl.nclasses, units);
    let (ins, k) = drop_b(pl, ins, k);
    look_classes(a, pl, &ins, k, fail);
}

/// Every class of `n` but the last (`btsim::gset`).
fn all_but_last(n: u32) -> (r: Vec<bool>)
    ensures
        r@.len() == n,
{
    let mut g: Vec<bool> = Vec::new();
    let mut c: u32 = 0;
    while c < n
        invariant
            g@.len() == c,
            c <= n,
        decreases n - c,
    {
        g.push(c + 1 != n);
        c += 1;
    }
    g
}

/// [`look_unit`] of the class set `ins`, `k` of its classes in.
fn look_classes(a: &mut Asm, pl: &Plan, ins: &Vec<bool>, k: u32, fail: Label)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        ins@.len() == pl.nclasses,
    ensures
        kept(*old(a), *final(a)),
{
    a.cmp_reg(15, 1);
    a.b_cond(HS, fail);
    if k < pl.nclasses {
        assert(0x386F_6809u32 >> 24 != 0x71 && 0x386F_6809u32 >> 24 != 0x52) by (bit_vector);
        a.plain(0x386F_6809);  // ldrb w9, [x0, x15]
        a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
        bail_check(a, pl);
        let take = k <= pl.nclasses - k;
        let ok = a.label();
        let mut c: u32 = 0;
        while c < pl.nclasses
            invariant
                a.ok(),
                a.c == old(a).c,
                plan_ok(pl, a, pl.heads@.len() as int),
                ins@.len() == pl.nclasses,
            decreases pl.nclasses - c,
        {
            if ins[c as usize] == take {
                a.cmp_w9(c);
                a.b_cond(EQ, if take { ok } else { fail });
            }
            c += 1;
        }
        if take {
            a.b(fail);
            a.place(ok);
        }
    }
    a.add_imm(15, 15, 1);
}

/// The one-step lookaround at `k` (`btsim::look_insns`, VS-look), its
/// body's unit sets `sets`, `behind` its lookbehind's length: the cursor
/// x15 at the position (ahead) or `behind` units back (to `no` below the
/// floor word), the body's unit tests from it to `no`, then on to `ok`.
/// A positive one goes on past its `LookEnd` where the body matches and
/// backtracks where it does not; a negative one the other way round. No
/// frame is pushed and x2 does not move.
fn lookaround(a: &mut Asm, pl: &Plan, k: usize, negated: bool, behind: Option<u32>, wide: bool, sets: &Vec<Vec<bool>>)
    requires
        old(a).ok(),
        plan_ok(pl, old(a), pl.heads@.len() as int),
        k < 0x1000,
        k + 3 < pl.heads@.len(),
        forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == 256,
    ensures
        kept(*old(a), *final(a)),
{
    let cont = pl.heads[k + 3];
    let (ok, no) = if negated { (pl.back, cont) } else { (cont, pl.back) };
    match behind {
        Some(len) => {
            a.ldr_blk(11, B_FLOOR);
            a.sub_imm(15, 2, len);
            a.cmp_reg(11, 15);
            a.b_cond(HI, no);
            if pl.bclass && wide {
                // The wide guard (`btlookn::wguard_insns`, BT-look1-un):
                // every one of the `len` units before the position.
                a.sub_imm(15, 2, len);
                let g = all_but_last(pl.nclasses);
                let nm = pl.nclasses - 1;
                let mut j: u32 = 0;
                while j < len
                    invariant
                        a.ok(),
                        a.c == old(a).c,
                        plan_ok(pl, a, pl.heads@.len() as int),
                        g@.len() == pl.nclasses,
                    decreases len - j,
                {
                    look_classes(a, pl, &g, nm, no);
                    j += 1;
                }
                a.sub_imm(15, 2, len);
            } else if pl.bclass {
                // The guard (`btsim::gset`): the unit before the position,
                // which bails at or above 0x80.
                a.sub_imm(15, 2, 1);
                let g = all_but_last(pl.nclasses);
                look_classes(a, pl, &g, pl.nclasses - 1, no);
                a.sub_imm(15, 2, len);
            }
        },
        None => a.add_imm(15, 2, 0),
    }
    let mut j = 0;
    while j < sets.len()
        invariant
            a.ok(),
            a.c == old(a).c,
            plan_ok(pl, a, pl.heads@.len() as int),
            forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == 256,
        decreases sets@.len() - j,
    {
        look_unit(a, pl, &sets[j], no);
        j += 1;
    }
    a.b(ok);
}

/// The local item `inst` of `p` as the unit sets it tests, one per unit:
/// a literal's units, or one set for any other item.
pub(crate) fn item_sets(p: &Program<u8>, inst: Inst) -> (r: Option<Vec<Vec<bool>>>)
    ensures
        r matches Some(v) ==> forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j])@.len() == 256,
{
    let mut v: Vec<Vec<bool>> = Vec::new();
    match inst {
        Inst::Literal(i) => {
            if i as usize >= p.literals.len() {
                return None;
            }
            let lit = &p.literals[i as usize];
            if lit.len() == 0 || lit.len() > 64 {
                return None;
            }
            let mut j = 0;
            while j < lit.len()
                invariant
                    j <= lit@.len(),
                    forall|q: int| 0 <= q < v@.len() ==> (#[trigger] v@[q])@.len() == 256,
                decreases lit@.len() - j,
            {
                v.push(unit_is(lit[j]));
                j += 1;
            }
        },
        _ => match item_units(p, inst) {
            Some(u) => v.push(u),
            None => return None,
        },
    }
    Some(v)
}

/// Instruction `inst` only writes variables (`btsim::write_inst`).
fn write_x(inst: Inst) -> (r: bool)
    ensures
        r == write_inst(inst),
{
    matches!(inst, Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } | Inst::SetStart)
}

/// The item of an attempt's first unit test, when every way from the
/// program's first instruction reaches that test without consuming or
/// branching: the instructions before it only write variables, and it is a
/// local item or a repeat of one at least once (`btsim::first_test`).
/// `None` when the first instruction to consume is not such a test.
fn first_item_x(p: &Program<u8>) -> (r: Option<Inst>)
    ensures
        r matches Some(item) ==> first_test(*p) && item == first_item(*p),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n && write_x(p.insts[k])
        invariant
            k <= n,
            n == p.insts@.len(),
            lead_end(*p, 0) == lead_end(*p, k as int),
        decreases n - k,
    {
        k += 1;
    }
    if k >= n {
        return None;
    }
    assert(lead_end(*p, k as int) == k);
    let item = match p.insts[k] {
        Inst::RepeatOne { min, .. } => {
            if min == 0 || k + 1 >= n {
                return None;
            }
            let it = p.insts[k + 1];
            if !item_ok_x(p, it, false) {
                return None;
            }
            it
        },
        inst => {
            if !item_ok_x(p, inst, true) {
                return None;
            }
            inst
        },
    };
    assert(first_test(*p));
    Some(item)
}

/// The units an attempt's first unit test takes ([`first_item_x`]). An
/// attempt from a start whose unit is not among them fails (BT-F's skip).
fn first_units(p: &Program<u8>) -> (r: Option<Vec<bool>>)
    ensures
        r matches Some(v) ==> {
            &&& first_test(*p)
            &&& v@.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> #[trigger] v@[u] == unit_ok(*p, first_item(*p), 0, u)
        },
{
    let item = match first_item_x(p) {
        Some(it) => it,
        None => return None,
    };
    assert(tests_ok(*p, item));
    let mut v: Vec<bool> = Vec::with_capacity(256);
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            v@.len() == u,
            tests_ok(*p, item),
            super::btsim::item_units(*p, item) >= 1,
            forall|w: int| 0 <= w < u ==> #[trigger] v@[w] == unit_ok(*p, item, 0, w),
        decreases 256 - u,
    {
        v.push(unit_ok_x(p, item, 0, u));
        u += 1;
    }
    Some(v)
}

/// The next start's skip (BT-F): for each of the `n` classes of the map
/// `cls`, whether a start whose unit is of it may match: every class
/// holding a unit the program's first unit test passes ([`first_units`],
/// `btsim::skip_ok`). Empty when every class may, or when the program's
/// first unit test is not known.
pub(crate) fn skip_classes(p: &Program<u8>, cls: &Vec<u8>, n: u32) -> (r: Vec<bool>)
    ensures
        r@.len() == 0 || r@.len() == n,
        r@.len() > 0 ==> {
            &&& first_test(*p)
            &&& cls@.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < n
            &&& forall|u: int| 0 <= u < 256 && #[trigger] unit_ok(*p, first_item(*p), 0, u) ==> r@[cls@[u] as int]
        },
{
    if cls.len() != 256 || n == 0 || n > 256 {
        return Vec::new();
    }
    let units = match first_units(p) {
        Some(u) => u,
        None => return Vec::new(),
    };
    if units.len() != 256 {
        return Vec::new();
    }
    let mut u = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            u <= 256,
            forall|w: int| 0 <= w < u ==> (#[trigger] cls@[w] as int) < n,
        decreases 256 - u,
    {
        if cls[u] as u32 >= n {
            return Vec::new();
        }
        u += 1;
    }
    let (ins, k) = classes_of(cls, n, &units);
    if k >= n {
        Vec::new()
    } else {
        proof {
            assert forall|w: int| 0 <= w < 256 && #[trigger] unit_ok(*p, first_item(*p), 0, w) implies ins@[cls@[w] as int] by {
                assert(units@[w]);
            }
        }
        ins
    }
}

/// A class of ASCII characters only (`btsim::ascii_class`).
fn ascii_class_x(c: &Class) -> (r: bool)
    ensures
        r ==> ascii_class(*c),
{
    if c.negated || c.props.len() != 0 {
        return false;
    }
    let mut i = 0;
    while i < c.ranges.len()
        invariant
            i <= c.ranges@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] c.ranges@[j]).1 < 0x80,
        decreases c.ranges@.len() - i,
    {
        if c.ranges[i].1 >= 0x80 {
            return false;
        }
        i += 1;
    }
    let mut b = 16;
    while b < 32
        invariant
            16 <= b <= 32,
            forall|j: int| 16 <= j < b ==> #[trigger] c.bits[j] == 0,
        decreases 32 - b,
    {
        if c.bits[b] != 0 {
            return false;
        }
        b += 1;
    }
    true
}

/// The program is ASCII-led (`btsim::ascii_led`): its first unit test
/// passes no character whose first unit is at or above 0x80.
pub(crate) fn ascii_led_x(p: &Program<u8>) -> (r: bool)
    ensures
        r ==> ascii_led(*p),
{
    match first_item_x(p) {
        Some(Inst::Char(c)) => c < 0x80,
        Some(Inst::CharCaseless(a, b)) => a < 0x80 && b < 0x80,
        Some(Inst::Class(i)) => (i as usize) < p.classes.len() && ascii_class_x(&p.classes[i as usize]),
        Some(Inst::Literal(i)) => (i as usize) < p.literals.len() && p.literals[i as usize].len() >= 1
            && p.literals[i as usize][0] < 0x80,
        _ => false,
    }
}

/// The skip `skip` (of the map's `n` classes, or empty for none) also
/// taking the bail class when `bail`, unless `p` is ASCII-led: a start at
/// a unit of it is left to its attempt, whose first read of it goes to the
/// bail class's exit (status 3 with that start in `B_AT`). An ASCII-led
/// program's attempt from such a start fails in UTF mode
/// (`btskip::lemma_led_rejects`), so the skip steps over it.
pub(crate) fn skip_bail(p: &Program<u8>, skip: Vec<bool>, n: u32, bail: bool) -> (r: Vec<bool>)
    requires
        skip@.len() == 0 || (skip@.len() == n && 1 <= n),
    ensures
        r@.len() == skip@.len(),
        bail && r@.len() > 0 ==> r@[n - 1] || ascii_led(*p),
        forall|c: int| 0 <= c < r@.len() && #[trigger] skip@[c] ==> r@[c],
{
    if bail && skip.len() > 0 && !ascii_led_x(p) {
        let mut v = skip;
        v.set((n - 1) as usize, true);
        v
    } else {
        skip
    }
}

/// Instruction `inst` goes on to the next one when it does not fail, inside
/// its block: a local item or a state item. A backreference ends its block
/// (`btsim::straight`).
fn straight(inst: Inst) -> (r: bool)
    ensures
        r == super::btsim::straight(inst),
{
    !matches!(
        inst,
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Match | Inst::RepeatOne { .. } | Inst::Backref { .. }
            | Inst::BackrefList { .. } | Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd
            | Inst::Verb { .. }
            | Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::Recurse { .. }
            | Inst::GroupEnd { .. } | Inst::ScriptRun { .. } | Inst::Callout(_) | Inst::BackrefWide { .. }
    )
}

/// Whether the instruction at `pc` of `p` is a one-step lookaround
/// (`spec::look1_at`, VS-look): a `LookStart` that is atomic or negative,
/// not a condition, ahead or behind by one length, whose body is one
/// local item and whose `LookEnd` follows it.
pub(crate) fn look1_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::look1_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n || n - pc < 3 {
        return false;
    }
    let body = matches!(
        p.insts[pc + 1],
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
            | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline | Inst::Literal(_)
    );
    if !body || !matches!(p.insts[pc + 2], Inst::LookEnd) {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => {
            cond_no.is_none() && (look.atomic || look.negated) && end as usize == pc + 2 && match look.kind {
                LookKind::Ahead => true,
                LookKind::Behind { min, max } => min == max,
                _ => false,
            }
        },
        _ => false,
    }
}

/// Whether the instruction at `pc` of `p` is a lookaround the state model
/// runs as a group (`spec::look_g_at`, VS-group): atomic or negative, not
/// a condition, ahead, or behind by one length outside UTF mode, its
/// `LookEnd` past it, and not a one-step lookaround.
pub(crate) fn look_g_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::look_g_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n || look1_x(p, pc) {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => {
            cond_no.is_none() && (look.atomic || look.negated) && pc < end as usize && (end as usize) < n && matches!(
                p.insts[end as usize],
                Inst::LookEnd
            ) && match look.kind {
                LookKind::Ahead => true,
                LookKind::Behind { min, max } => min == max && (!p.utf || crate::vm::spec_lbu::behind_ok_x(p, max)),
                _ => false,
            }
        },
        _ => false,
    }
}

/// Whether the instruction at `pc` of `p` is an assertion condition the
/// state model runs (`spec::look_c_at`, VS-look-cond): its `cond_no`
/// set, its `LookEnd` past it, ahead, or behind by one length outside
/// UTF mode.
pub(crate) fn look_c_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::look_c_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => {
            cond_no.is_some() && pc < end as usize && (end as usize) < n && matches!(p.insts[end as usize], Inst::LookEnd)
                && match look.kind {
                LookKind::Ahead => true,
                LookKind::Behind { min, max } => min == max && !p.utf,
                _ => false,
            }
        },
        _ => false,
    }
}

/// `spec::accept_at`: an unnamed `(*ACCEPT)` at `k` (BT-accept).
pub(crate) fn accept_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::accept_at(*p, k as int),
{
    k < p.insts.len() && matches!(p.insts[k], Inst::Verb { verb: crate::vm::prog::Verb::Accept, name: None })
}

/// Whether `p` has an assertion condition the state model runs
/// (`spec::look_c_at`, BT-look-cond).
pub(crate) fn has_look_c_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == !crate::vm::spec::no_look_c(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::look_c_at(*p, j),
        decreases p.insts@.len() - k,
    {
        if look_c_x(p, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// The charges `chg` of `p` (`charges`') cut it into blocks: each block
/// starts at the first instruction, after one that is not straight, and
/// wherever a branch goes, and its head charges its instructions, the
/// rest nothing (below 4096 calls).
pub(crate) open spec fn blocks_ok(p: Program<u8>, chg: Seq<u32>) -> bool {
    let n = p.insts@.len() as int;
    &&& chg.len() == n
    &&& n >= 1 ==> chg[0] > 0
    &&& forall|k: int| 0 <= k < n ==> (#[trigger] chg[k]) < 0x1000
    &&& forall|k: int| 0 <= k < n && #[trigger] chg[k] == 0 ==> k >= 1 && super::btsim::straight(p.insts@[k - 1])
    &&& forall|j: int, k: int|
        0 <= j < n && 0 <= k < n && #[trigger] super::btsim::goes_to(p.insts@[j], j, k) ==> chg[k] > 0
    &&& forall|k: int|
        0 <= k < n && #[trigger] chg[k] > 0 ==> k + chg[k] <= n && (k + chg[k] == n || chg[k + chg[k]] > 0) && forall|i: int|
            1 <= i < chg[k] ==> #[trigger] chg[k + i] == 0
}

/// Each instruction's charge (`Plan::chg`): a block starts at the first
/// instruction, after one that is not [`straight`], and at every place a
/// branch goes to (a `Jump`'s target, a `Split`'s two, a `RepeatOne`'s
/// continuation); its head charges its instructions, the rest nothing.
pub(crate) fn charges(p: &Program<u8>) -> (r: Vec<u32>)
    requires
        p.insts@.len() < 0x1000,
    ensures
        r@.len() == p.insts@.len(),
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] < 0x1000,
        blocks_ok(*p, r@),
{
    let n = p.insts.len();
    let mut head: Vec<bool> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            head@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] head@[q] == (q == 0 || !super::btsim::straight(p.insts@[q - 1])),
        decreases n - k,
    {
        head.push(k == 0 || !straight(p.insts[k - 1]));
        k += 1;
    }
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len() < 0x1000,
            k <= n,
            head@.len() == n,
            forall|q: int| 0 <= q < n && (q == 0 || !super::btsim::straight(p.insts@[q - 1])) ==> #[trigger] head@[q],
            forall|j: int, b: int|
                0 <= j < k && 0 <= b < n && #[trigger] super::btsim::goes_to(p.insts@[j], j, b) ==> head@[b],
        decreases n - k,
    {
        match p.insts[k] {
            Inst::Jump(t) => if (t as usize) < n {
                head.set(t as usize, true);
            },
            Inst::Split { first, second } => {
                if (first as usize) < n {
                    head.set(first as usize, true);
                }
                if (second as usize) < n {
                    head.set(second as usize, true);
                }
            },
            Inst::RepeatOne { .. } => if k + 2 < n {
                head.set(k + 2, true);
            },
            // A condition's "no" branch (BT-cond).
            Inst::Cond { no, .. } => if (no as usize) < n {
                head.set(no as usize, true);
            },
            // A counted group's test's or an empty-iteration check's exit
            // (BT-count).
            Inst::Repeat { exit, .. } => {
                if (exit as usize) < n {
                    head.set(exit as usize, true);
                }
                if k + 1 < n {
                    head.set(k + 1, true);
                }
            },
            Inst::NullCheck { exit, .. } => if (exit as usize) < n {
                head.set(exit as usize, true);
            },
            // A call's group (BT-recurse).
            Inst::Recurse { target, .. } => if (target as usize) < n {
                head.set(target as usize, true);
            },
            Inst::LookStart { end, cond_no, .. } => {
                if k + 3 < n {
                    head.set(k + 3, true);
                }
                // A group lookaround's exit past its `LookEnd` (BT-group).
                if (end as usize) < n - 1 {
                    head.set(end as usize + 1, true);
                }
                // An assertion condition's "no" branch (BT-look-cond).
                if let Some(t) = cond_no {
                    if (t as usize) < n {
                        head.set(t as usize, true);
                    }
                }
            },
            _ => {},
        }
        k += 1;
    }
    // A called group's end where an `(*ACCEPT)` returns through a call
    // (BT-accept-rec, #1771, `btsim::acc_rec_ok`): in a program with both,
    // every `GroupEnd` starts a block, as the accept's template branches
    // to it.
    if super::btvalidate::has_accept_x(p) && super::btrecurse::has_rec_x(p) {
        let mut k = 0;
        while k < n
            invariant
                n == p.insts@.len() < 0x1000,
                k <= n,
                head@.len() == n,
                forall|q: int| 0 <= q < n && (q == 0 || !super::btsim::straight(p.insts@[q - 1])) ==> #[trigger] head@[q],
                forall|j: int, b: int|
                    0 <= j < n && 0 <= b < n && #[trigger] super::btsim::goes_to(p.insts@[j], j, b) ==> head@[b],
            decreases n - k,
        {
            if let Inst::GroupEnd { .. } = p.insts[k] {
                head.set(k, true);
            }
            k += 1;
        }
    }
    // The instructions from each one to its block's end, last first.
    let mut run: Vec<u32> = Vec::with_capacity(n);
    while run.len() < n
        invariant
            run@.len() <= n,
        decreases n - run@.len(),
    {
        run.push(0);
    }
    let mut k = n;
    while k > 0
        invariant
            n == p.insts@.len() < 0x1000,
            k <= n,
            head@.len() == n,
            run@.len() == n,
            forall|q: int| k <= q < n ==> #[trigger] run_ok(head@, run@, q),
        decreases k,
    {
        k -= 1;
        proof {
            if k + 1 < n {
                assert(run_ok(head@, run@, k + 1));
            }
        }
        let rest = if k + 1 < n && !head[k + 1] {
            run[k + 1]
        } else {
            0
        };
        let ghost r0 = run@;
        run.set(k, rest + 1);
        proof {
            assert forall|q: int| k <= q < n implies #[trigger] run_ok(head@, run@, q) by {
                if q > k {
                    assert(run_ok(head@, r0, q));
                    if q + 1 < n {
                        assert(run@[q + 1] == r0[q + 1]);
                    }
                } else {
                    if k + 1 < n {
                        assert(run@[k + 1] == r0[k + 1]);
                    }
                }
            }
        }
    }
    let mut chg: Vec<u32> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len() < 0x1000,
            k <= n,
            head@.len() == n,
            run@.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] run_ok(head@, run@, q),
            chg@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] chg@[q] == if head@[q] {
                run@[q]
            } else {
                0
            },
        decreases n - k,
    {
        chg.push(if head[k] {
            run[k]
        } else {
            0
        });
        k += 1;
    }
    proof {
        lemma_blocks(*p, head@, run@, chg@);
    }
    chg
}

/// `run[q]` counts the instructions from `q` to its block's end: one, and
/// the next one's when that is not a head.
pub(crate) open spec fn run_ok(head: Seq<bool>, run: Seq<u32>, q: int) -> bool {
    &&& 1 <= run[q] as int <= run.len() - q
    &&& run[q] as int == 1 + if q + 1 < run.len() && !head[q + 1] {
        run[q + 1] as int
    } else {
        0int
    }
}

/// What `charges`' tables give: every head charges its block, the
/// instructions up to the next head.
proof fn lemma_blocks(p: Program<u8>, head: Seq<bool>, run: Seq<u32>, chg: Seq<u32>)
    requires
        head.len() == p.insts@.len() && run.len() == p.insts@.len() && chg.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        forall|q: int| 0 <= q < head.len() && (q == 0 || !super::btsim::straight(p.insts@[q - 1])) ==> #[trigger] head[q],
        forall|j: int, b: int|
            0 <= j < head.len() && 0 <= b < head.len() && #[trigger] super::btsim::goes_to(p.insts@[j], j, b) ==> head[b],
        forall|q: int| 0 <= q < run.len() ==> #[trigger] run_ok(head, run, q),
        forall|q: int| 0 <= q < chg.len() ==> #[trigger] chg[q] == if head[q] {
            run[q]
        } else {
            0
        },
    ensures
        blocks_ok(p, chg),
{
    let n = p.insts@.len() as int;
    assert forall|k: int| 0 <= k < n && #[trigger] chg[k] == 0 implies k >= 1 && super::btsim::straight(p.insts@[k - 1]) by {
        assert(run_ok(head, run, k));
        assert(!head[k]);
    }
    assert forall|j: int, k: int|
        0 <= j < n && 0 <= k < n && #[trigger] super::btsim::goes_to(p.insts@[j], j, k) implies chg[k] > 0 by {
        assert(head[k]);
        assert(run_ok(head, run, k));
    }
    assert forall|k: int| 0 <= k < n && #[trigger] chg[k] > 0 implies k + chg[k] <= n && (k + chg[k] == n || chg[k
        + chg[k]] > 0) && forall|i: int| 1 <= i < chg[k] ==> #[trigger] chg[k + i] == 0 by {
        lemma_run(head, run, k);
        assert(run_ok(head, run, k));
        if k + chg[k] < n {
            assert(run_ok(head, run, k + chg[k]));
        }
    }
    assert forall|k: int| 0 <= k < n implies (#[trigger] chg[k]) < 0x1000 by {
        assert(run_ok(head, run, k));
    }
    if n >= 1 {
        assert(run_ok(head, run, 0));
    }
}

/// From `k`, the `run[k] - 1` instructions after it are not heads, and the
/// one past them is a head or the end.
proof fn lemma_run(head: Seq<bool>, run: Seq<u32>, k: int)
    requires
        head.len() == run.len(),
        0 <= k < run.len(),
        forall|q: int| 0 <= q < run.len() ==> #[trigger] run_ok(head, run, q),
    ensures
        k + run[k] == run.len() || head[k + run[k]],
        forall|i: int| 1 <= i < run[k] ==> !#[trigger] head[k + i] && run[k + i] == run[k] - i,
{
    assert(run_ok(head, run, k));
    assert forall|i: int| 1 <= i < run[k] implies !#[trigger] head[k + i] && run[k + i] == run[k] - i by {
        lemma_run_at(head, run, k, i);
    }
    if run[k] > 1 {
        let i = run[k] - 1;
        lemma_run_at(head, run, k, i);
        assert(run_ok(head, run, k + i));
    }
    if k + run[k] < run.len() {
        assert(run_ok(head, run, k + run[k]));
    }
}

/// [`lemma_run`] at the `i`th instruction after `k`.
proof fn lemma_run_at(head: Seq<bool>, run: Seq<u32>, k: int, i: int)
    requires
        head.len() == run.len(),
        0 <= k < run.len(),
        1 <= i < run[k],
        forall|q: int| 0 <= q < run.len() ==> #[trigger] run_ok(head, run, q),
    ensures
        !head[k + i] && run[k + i] == run[k] - i,
    decreases i,
{
    assert(run_ok(head, run, k));
    if i > 1 {
        lemma_run_at(head, run, k, i - 1);
        assert(run_ok(head, run, k + (i - 1)));
    }
}

/// The VM's frame and trail record sizes (its heap figures,
/// `MatchState::heap_used`), each at most 4095 or `None`.
pub(crate) fn vm_sizes() -> (r: Option<(u32, u32)>)
    ensures
        r matches Some((f, u)) ==> f < 0x1000 && u < 0x1000,
{
    let f = std::mem::size_of::<crate::vm::Frame>();
    let u = std::mem::size_of::<crate::vm::Undo>();
    if f < 0x1000 && u < 0x1000 {
        Some((f as u32, u as u32))
    } else {
        None
    }
}

/// The code for the VM program `p` (layer 1), or `None` when `p` has an
/// instruction or a size layer 1 does not encode: the program is 8-bit,
/// UCP or not (a UTF program's code is its code outside UTF mode, which
/// reads units below 0x80 only, bailing at the bail class or run by
/// `vm::bt` over such units, `btutf`); every instruction
/// is a local item (a class whose properties have operands the tables
/// take, `btsim::props_ok`, `.` under a single-unit newline, a literal of
/// at most 64 units), `Split`, `Jump`, `Fail`, `Match`, a `RepeatOne` of a
/// non-literal local item, a state item (`Save`, `Capture`, `RegSet`,
/// `RegSavePos`, `SetStart`) within the tables, or a case-sensitive
/// `Backref` to one of the program's groups (BT3: `BackrefList` and the
/// caseless forms are refused), an anchor (BT-WB: `\Z`, `$` and the
/// multiline forms only under a single-unit newline), or a word boundary
/// (BT-WB, by the program's own tables); at most [`MAX_CAPS`] groups,
/// [`MAX_VARS`] variables (slots, registers and the match start; BT-vars)
/// and [`MAX_SITES`] sites. `RegIncr` waits for the counted repeats it serves (layer 4),
/// which bound the register it counts. Its words are [`bt_lowered`] for
/// its class and site counts (JS7).
pub fn encode(p: &Program<u8>) -> (r: Option<BtCode>)
    ensures
        r matches Some(c) ==> c.words@.len() <= MAX_WORDS && c.classes@.len() == 256 && c.nclasses <= 256
            && c.nsites <= MAX_SITES && forall|pc: int|
            0 <= pc < c.words@.len() ==> bt_lowered(
                #[trigger] c.words@[pc],
                Ctx { classes: c.nclasses as int, sites: c.nsites as int },
            ),
{
    let n = p.insts.len();
    if n == 0 || n >= 0x1000 || p.captures > MAX_CAPS || p.regs > MAX_VARS {
        return None;
    }
    let nslots = 2 * (p.captures + 1);
    let nregs = p.regs;
    let nv = nslots + nregs + 1;
    if nv > MAX_VARS {
        return None;
    }
    let (frame_bytes, undo_bytes) = match vm_sizes() {
        Some(s) => s,
        None => return None,
    };
    // The class map, the sites and the data, in one pass that also
    // refuses what layer 1 does not encode.
    let mut cls: Vec<u8> = Vec::with_capacity(256);
    while cls.len() < 256
        invariant
            cls@.len() <= 256,
            forall|u: int| 0 <= u < cls@.len() ==> #[trigger] cls@[u] == 0,
        decreases 256 - cls@.len(),
    {
        cls.push(0);
    }
    let mut nclasses: u32 = 1;
    let mut site: Vec<u32> = Vec::with_capacity(n);
    let mut dataw: Vec<u32> = Vec::with_capacity(n);
    let mut data: Vec<u64> = Vec::new();
    let mut nsites: u32 = 0;
    let d0 = V0 + nv;
    let mut looks = false;
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            n <= 4096,
            k <= n,
            cls@.len() == 256,
            1 <= nclasses <= 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < nclasses,
            site@.len() == k,
            dataw@.len() == k,
            nsites <= MAX_SITES,
            forall|q: int| 0 <= q < k ==> #[trigger] site@[q] == u32::MAX || site@[q] < nsites,
            data@.len() <= 2 * k,
            forall|q: int| 0 <= q < k ==> #[trigger] dataw@[q] < 0x3000,
            d0 <= V0 + MAX_VARS,
            p.captures <= MAX_CAPS,
            nslots == 2 * (p.captures + 1),
            nregs == p.regs,
            nregs <= MAX_VARS,
        decreases n - k,
    {
        let inst = p.insts[k];
        let mut s = u32::MAX;
        let mut dw: u32 = 0;
        match inst {
            // A call and a called group's end (BT-recurse): only the
            // emitter lays them out.
            Inst::Recurse { .. } | Inst::GroupEnd { .. } => {
                return None;
            },
            Inst::Split { first, second } => {
                if first as usize >= n || second as usize >= n || nsites >= MAX_SITES {
                    return None;
                }
                s = nsites;
                nsites += 1;
            },
            Inst::Jump(t) => {
                if t as usize >= n {
                    return None;
                }
            },
            Inst::Fail | Inst::Match | Inst::SetStart => {},
            Inst::Save(j) => {
                if j >= nslots {
                    return None;
                }
            },
            Inst::Capture { group, reg } => {
                if reg >= nregs || group > p.captures {
                    return None;
                }
            },
            Inst::RegSavePos { reg } => {
                if reg >= nregs {
                    return None;
                }
            },
            Inst::RegSet { reg, value } => {
                if reg >= nregs {
                    return None;
                }
                dw = d0 + data.len() as u32;
                data.push(value as u64);
            },
            Inst::Backref { group, caseless } => {
                if caseless || group > p.captures {
                    return None;
                }
            },
            // A one-step lookaround (BT2a): its body has a template of its
            // own, whose unit sets the map refines by, and its lookbehind
            // length is a 12-bit immediate. In UTF mode, one the read-set
            // bridge carries (VS-look-U, `vm::bt::utf_looks`), with the
            // bail class (checked below).
            Inst::LookStart { look, .. } => {
                if !look1_x(p, k) || k + 3 >= n {
                    return None;
                }
                if p.utf && !crate::vm::bt::look1_utf_x(p, k) {
                    return None;
                }
                looks = true;
                if let LookKind::Behind { max, .. } = look.kind {
                    if max >= 0x1000 {
                        return None;
                    }
                }
            },
            Inst::LookEnd => {
                if k < 2 || !look1_x(p, k - 2) {
                    return None;
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                if k + 2 >= n || matches!(p.insts[k + 1], Inst::Literal(_)) {
                    return None;
                }
                if !matches!(mode, RepeatMode::Possessive) {
                    if nsites >= MAX_SITES {
                        return None;
                    }
                    s = nsites;
                    nsites += 1;
                }
                let unbounded = max == u32::MAX;
                dw = d0 + data.len() as u32;
                // Greedy and possessive: the minimum, then the maximum. Lazy:
                // the minimum, then the counts left past it (none: 0).
                data.push(min as u64);
                data.push(
                    match mode {
                        RepeatMode::Lazy => if unbounded {
                            u64::MAX
                        } else if max > min {
                            (max - min) as u64
                        } else {
                            0
                        },
                        _ => if unbounded {
                            u64::MAX
                        } else {
                            max as u64
                        },
                    },
                );
            },
            // An anchor that reads the newline needs it one unit; the map
            // gives that unit a class of its own either way.
            Inst::Assert(an) => {
                let nl = nl_of(p);
                if reads_nl(an) && nl == 0x100 {
                    return None;
                }
                if nl < 0x100 {
                    let (c2, m2) = refine(&cls, &unit_is(nl as u8));
                    cls = c2;
                    nclasses = m2;
                }
            },
            // `\b` reads the word units of the program's own tables.
            Inst::WordBoundary { .. } => {
                let (c2, m2) = refine(&cls, &word_units(p));
                cls = c2;
                nclasses = m2;
            },
            _ => {
                let sets = match item_sets(p, inst) {
                    Some(v) => v,
                    None => return None,
                };
                let mut j = 0;
                while j < sets.len()
                    invariant
                        cls@.len() == 256,
                        1 <= nclasses <= 256,
                        forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < nclasses,
                        forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == 256,
                    decreases sets@.len() - j,
                {
                    // A test no unit passes (BT-nounit) is taken too: its
                    // class set is empty, so it fails on every unit, as
                    // `btemit::class_map` takes it.
                    let (c2, m2) = refine(&cls, &sets[j]);
                    cls = c2;
                    nclasses = m2;
                    j += 1;
                }
            },
        }
        site.push(s);
        dataw.push(dw);
        k += 1;
    }
    if d0 as usize + data.len() > 0x1000 {
        return None;
    }
    // A UTF program's map gets the bail class when it has room for it:
    // every unit at or above 0x80 moves to a class of its own, the last
    // (`btemit::bail_classes`).
    let bclass = p.utf && nclasses < 256;
    if p.utf && looks && !bclass {
        return None;
    }
    if bclass {
        let mut u: usize = 0x80;
        while u < 256
            invariant
                cls@.len() == 256,
                1 <= nclasses < 256,
                0x80 <= u <= 256,
                forall|w: int| 0 <= w < 256 ==> (#[trigger] cls@[w] as int) <= nclasses,
            decreases 256 - u,
        {
            cls.set(u, nclasses as u8);
            u += 1;
        }
        nclasses += 1;
    }
    let chg = charges(p);
    let mut a = Asm::new(Ghost(Ctx { classes: nclasses as int, sites: nsites as int }));
    let mut heads: Vec<Label> = Vec::with_capacity(n);
    while heads.len() < n
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            heads@.len() <= n,
        decreases n - heads@.len(),
    {
        let l = a.label();
        heads.push(l);
    }
    let back = a.label();
    let nomatch = a.label();
    let bail = a.label();
    let bail3 = a.label();
    let next = a.label();
    let pl = Plan {
        cls,
        nclasses,
        nsites,
        heads,
        back,
        nomatch,
        bail,
        bail3,
        site,
        data: dataw,
        chg,
        nslots,
        nregs,
        nv,
        frame_bytes,
        undo_bytes,
        bclass,
    };
    // Entry, the exits, then the prologue: the match calls and the heap.
    // With a skip the entry goes to a stub past the dispatch that loads them
    // and enters the next start's skip at the call's start
    // (`btsim::stub_insns`).
    let skip = skip_bail(p, skip_classes(p, &pl.cls, pl.nclasses), pl.nclasses, pl.bclass);
    let (vec, vlo, vspan, vec2, vlo2, vspan2) = super::btvalidate::vec_of(&pl.cls, &skip, pl.bclass);
    let start = a.label();
    let stub = a.label();
    let skipl = a.label();
    a.word(0xD503_245F);  // bti c
    a.b(if skip.len() > 0 {
        stub
    } else {
        start
    });
    a.place(nomatch);
    a.movz(0, 0);
    a.word(0xD65F_03C0);  // ret
    a.place(bail);
    a.movz(0, 2);
    a.word(0xD65F_03C0);
    a.place(bail3);
    a.movz(0, 3);
    a.word(0xD65F_03C0);
    a.place(start);
    if skip.len() > 0 {
        a.ldr_blk(13, B_HEAP);
    } else {
        a.ldr_blk(8, B_CALLS);
    }
    a.ldr_blk(13, B_HEAP);
    // One template per instruction, in order.
    let mut k = 0;
    while k < n
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
            n == p.insts@.len(),
            n <= 4096,
        decreases n - k,
    {
        a.place(pl.heads[k]);
        charge(&mut a, &pl, pl.chg[k]);
        let vslot = V0;
        let vreg = V0 + pl.nslots;
        match p.insts[k] {
            Inst::Split { first, second } => {
                if pl.site[k] == u32::MAX || second as usize >= n || first as usize >= n {
                    return None;
                }
                push(&mut a, &pl, pl.site[k]);
                if first as usize != k + 1 {
                    a.b(pl.heads[first as usize]);
                }
            },
            Inst::Jump(t) => {
                if t as usize >= n {
                    return None;
                }
                if t as usize != k + 1 {
                    a.b(pl.heads[t as usize]);
                }
            },
            Inst::Fail => a.b(pl.back),
            Inst::Match => on_match(&mut a, &pl),
            Inst::SetStart => {
                a.str_blk(2, V0 + pl.nslots + pl.nregs);
                trail(&mut a, &pl);
            },
            Inst::Save(j) => {
                if j >= pl.nslots {
                    return None;
                }
                a.str_blk(2, vslot + j);
                trail(&mut a, &pl);
            },
            Inst::Capture { group, reg } => {
                if reg >= pl.nregs || group > MAX_CAPS {
                    return None;
                }
                a.ldr_blk(11, vreg + reg);
                a.str_blk(11, vslot + 2 * group);
                trail(&mut a, &pl);
                a.str_blk(2, vslot + 2 * group + 1);
                trail(&mut a, &pl);
            },
            Inst::RegSavePos { reg } => {
                if reg >= pl.nregs {
                    return None;
                }
                a.str_blk(2, vreg + reg);
                trail(&mut a, &pl);
            },
            Inst::RegSet { reg, .. } => {
                if reg >= pl.nregs {
                    return None;
                }
                a.ldr_blk(11, pl.data[k]);
                a.str_blk(11, vreg + reg);
                trail(&mut a, &pl);
            },
            Inst::LookStart { look, .. } => {
                if k + 3 >= n {
                    return None;
                }
                let sets = match item_sets(p, p.insts[k + 1]) {
                    Some(v) => v,
                    None => return None,
                };
                let behind = match look.kind {
                    LookKind::Behind { max, .. } => Some(max),
                    _ => None,
                };
                let wide = super::btlookn::look1_wide_x(p, k);
                if let Some(len) = behind {
                    if pl.bclass && wide && len > super::btlookn::LOOKN_MAX {
                        return None;
                    }
                }
                lookaround(&mut a, &pl, k, look.negated, behind, wide, &sets);
            },
            // Reached only by a branch into a lookaround's body, where the
            // VM spec has no answer: the bail exit.
            Inst::LookEnd => a.b(pl.bail),
            Inst::Backref { group, caseless } => {
                if caseless || group > MAX_CAPS {
                    return None;
                }
                backref(&mut a, &pl, group, p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0);
            },
            Inst::RepeatOne { mode, .. } => {
                if k + 2 >= n {
                    return None;
                }
                let units = match item_units(p, p.insts[k + 1]) {
                    Some(u) => u,
                    None => return None,
                };
                if !matches!(mode, RepeatMode::Possessive) && pl.site[k] == u32::MAX {
                    return None;
                }
                let pk = pl.bclass && matches!(p.insts[k + 1], Inst::Any | Inst::AnyNotNewline);
                repeat(&mut a, &pl, k, &units, mode, pk);
                // On after the item, which has a template of its own.
                a.b(pl.heads[k + 2]);
            },
            Inst::Assert(an) => {
                let (ins, kk) = classes_of(&pl.cls, pl.nclasses, &nl_units(p));
                let (ins, kk) = drop_b(&pl, ins, kk);
                anchor(&mut a, &pl, an, &ins, kk);
            },
            Inst::WordBoundary { negated } => {
                let (ins, kk) = classes_of(&pl.cls, pl.nclasses, &word_units(p));
                let (ins, kk) = drop_b(&pl, ins, kk);
                boundary(&mut a, &pl, negated, &ins, kk);
            },
            inst => {
                let sets = match item_sets(p, inst) {
                    Some(v) => v,
                    None => return None,
                };
                // A narrow item's tests without the bail compare (BT-narrow).
                let bb = pl.bclass && !super::btnarrow::narrow_x(p, &inst);
                let mut j = 0;
                while j < sets.len()
                    invariant
                        a.ok(),
                        a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
                        plan_ok(&pl, &a, n as int),
                        forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == 256,
                    decreases sets@.len() - j,
                {
                    unit_test(&mut a, &pl, &sets[j], bb, pl.back);
                    j += 1;
                }
                if pl.bclass && matches!(inst, Inst::Any | Inst::AnyNotNewline) {
                    // `.`'s peek (#835, `btsim::peek_insns`): the unit after the
                    // one it took, through the class map, to the bail exit at the
                    // bail class's, else on.
                    let on = a.label();
                    peek(&mut a, &pl, on);
                    a.place(on);
                }
            },
        }
        k += 1;
    }
    // The backtrack routine: pop the top frame (none: no match), restore
    // the position (bounded again), the heap figure, the aux word and the
    // variables, and go to the site's resume template.
    a.place(pl.back);
    let fsb = 8 * (4 + pl.nv);
    a.sub_imm(16, 6, fsb);
    a.cmp_reg(16, 4);
    a.b_cond(LO, next);
    a.mov(6, 16);
    a.fr_ldr(2, 1);
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HI, pl.bail);
    a.fr_ldr(13, 3);
    a.fr_ldr(14, 2);
    let mut j: u32 = 0;
    while j < pl.nv
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
        decreases pl.nv - j,
    {
        a.fr_ldr(11, 4 + j);
        a.str_blk(11, V0 + j);
        j += 1;
    }
    a.fr_ldr(9, 0);
    // The dispatch: up to `btsim::DISP_CHAIN_MAX` sites one compare per
    // site, in site order (`btsim::disp_chain`); more, a search tree over
    // the site ids (`btsim::disp_tree`), a miss to the bail after it.
    let chain = pl.nsites as usize <= super::btsim::DISP_CHAIN_MAX;
    let mut res: Vec<Label> = Vec::with_capacity(pl.nsites as usize);
    let mut s: u32 = 0;
    while s < pl.nsites
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
            res@.len() == s,
            s <= pl.nsites,
        decreases pl.nsites - s,
    {
        let l = a.label();
        res.push(l);
        if chain {
            a.cmp_w9(s);
            a.b_cond(EQ, l);
        }
        s += 1;
    }
    if !chain {
        let miss = a.label();
        disp_tree_enc(&mut a, &res, 0, pl.nsites, miss);
        a.place(miss);
    }
    a.b(pl.bail);
    if skip.len() > 0 {
        a.place(stub);
        a.ldr_blk(8, B_CALLS);
        a.ldr_blk(13, B_HEAP);
        a.b(skipl);
    }
    // The next start (BT-F): the attempt from `B_AT` failed. At `B_HI`, no
    // match; else charge the next attempt's own match call; at the window's
    // end, no match; else the start one on, the variables as
    // `start_config` sets them, and the first template again.
    a.place(next);
    a.ldr_blk(11, B_AT);
    a.ldr_blk(15, B_HI);
    a.cmp_reg(11, 15);
    a.b_cond(HS, pl.nomatch);
    a.subs_w8(1);
    a.b_cond(LO, pl.bail);
    a.ldr_blk(2, B_AT);
    a.word(0xEB01_005F);  // cmp x2, x1
    a.b_cond(HS, pl.nomatch);
    a.word(0x9100_0442);  // add x2, x2, #1
    // The skip (`btsim::skip_insns`): a start whose unit the first unit
    // test rejects fails at once, so the loop steps over it with no
    // attempt's set-up, and the attempt found is charged its own call (the
    // loop's back edge gives up what the charge above paid).
    if skip.len() > 0 {
        let mut k: u32 = 0;
        let mut c: u32 = 0;
        while c < pl.nclasses
            invariant
                k <= c,
                c <= pl.nclasses,
                skip@.len() == pl.nclasses,
            decreases pl.nclasses - c,
        {
            if skip[c as usize] {
                k += 1;
            }
            c += 1;
        }
        let take = k <= pl.nclasses - k;
        let test = a.label();
        let rej = a.label();
        let go = a.label();
        a.place(skipl);
        a.ldr_blk(11, B_HI);
        // The vector scan (`btsim::vscan_insns`, `vscan2_insns`) when the
        // units the skip takes are one range or two: 16 units a step while 16
        // are left.
        if vec {
            let lp = a.label();
            let fnd = a.label();
            a.vword(0xAD48_44B0);  // ldp q16, q17, [x5, #256]
            if vec2 {
                a.vword(0xAD49_4CB2);  // ldp q18, q19, [x5, #288]
            }
            a.place(lp);
            a.vword(0xCB02_002A);  // sub x10, x1, x2
            a.vword(0xF100_415F);  // cmp x10, #16
            a.b_cond(LO, test);
            a.vword(0x3CE2_6800);  // ldr q0, [x0, x2]
            a.vword(0x6E30_8401);  // sub v1.16b, v0.16b, v16.16b
            a.vword(0x6E21_3E24);  // cmhs v4.16b, v17.16b, v1.16b
            if vec2 {
                a.vword(0x6E32_8401);  // sub v1.16b, v0.16b, v18.16b
                a.vword(0x6E21_3E61);  // cmhs v1.16b, v19.16b, v1.16b
                a.vword(0x4EA1_1C84);  // orr v4.16b, v4.16b, v1.16b
            }
            a.vword(0x0F0C_8485);  // shrn v5.8b, v4.8h, #4
            a.vword(0x9E66_00AA);  // fmov x10, d5
            a.cb_x(10, true, fnd);
            a.vword(0x9100_4042);  // add x2, x2, #16
            a.b(lp);
            a.place(fnd);
            a.vword(0xDAC0_014A);  // rbit x10, x10
            a.vword(0xDAC0_114A);  // clz x10, x10
            a.vword(0x8B4A_0842);  // add x2, x2, x10, lsr #2
        }
        a.place(test);
        a.word(0xEB01_005F);  // cmp x2, x1
        a.b_cond(HS, pl.nomatch);
        a.word(0x3862_6809);  // ldrb w9, [x0, x2]
        a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
        let mut c: u32 = 0;
        while c < pl.nclasses
            invariant
                a.ok(),
                a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
                plan_ok(&pl, &a, n as int),
                skip@.len() == pl.nclasses,
            decreases pl.nclasses - c,
        {
            if skip[c as usize] == take {
                a.cmp_w9(c);
                a.b_cond(EQ, if take { go } else { rej });
            }
            c += 1;
        }
        if !take {
            a.b(go);
        }
        a.place(rej);
        a.word(0x9100_0442);  // add x2, x2, #1
        a.b(test);
        a.place(go);
        a.cmp_reg(2, 11);
        a.b_cond(HI, pl.nomatch);
        a.subs_w8(1);
        a.b_cond(LO, pl.bail);
    }
    // The start's read (`btsim::sread_insns`, #835): with the bail class
    // and no skip, the start's unit is read before its attempt, so an
    // attempt from inside a character bails (status 3) whatever it reads.
    if pl.bclass && skip.len() == 0 {
        let st = a.label();
        a.str_blk(2, B_AT);
        a.word(0xEB01_005F);  // cmp x2, x1
        a.b_cond(HS, st);
        a.word(0x3862_6809);  // ldrb w9, [x0, x2]
        a.word(0x3869_68A9);  // ldrb w9, [x5, x9]
        a.cmp_w9(pl.nclasses - 1);
        a.b_cond(EQ, pl.bail3);
        a.place(st);
    }
    a.str_blk(2, B_AT);
    a.str_blk(2, V0 + pl.nslots + pl.nregs);
    a.ldr_blk(11, B_UNSET);
    let mut j: u32 = 0;
    while j < pl.nslots
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
        decreases pl.nslots - j,
    {
        a.str_blk(11, V0 + j);
        j += 1;
    }
    a.ldr_blk(11, B_ZERO);
    let mut j: u32 = 0;
    while j < pl.nregs
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
        decreases pl.nregs - j,
    {
        a.str_blk(11, V0 + pl.nslots + j);
        j += 1;
    }
    a.b(pl.heads[0]);
    // The resume templates, by instruction.
    let mut k = 0;
    while k < n
        invariant
            a.ok(),
            a.c@ == (Ctx { classes: nclasses as int, sites: nsites as int }),
            plan_ok(&pl, &a, n as int),
            res@.len() == pl.nsites,
            n == p.insts@.len(),
            n <= 4096,
        decreases n - k,
    {
        let s = pl.site[k];
        if s != u32::MAX {
            a.place(res[s as usize]);
            match p.insts[k] {
                Inst::Split { second, .. } => {
                    if second as usize >= n {
                        return None;
                    }
                    a.b(pl.heads[second as usize]);
                },
                Inst::RepeatOne { max, mode, .. } => {
                    if k + 2 >= n {
                        return None;
                    }
                    let units = match item_units(p, p.insts[k + 1]) {
                        Some(u) => u,
                        None => return None,
                    };
                    let pk = pl.bclass && matches!(p.insts[k + 1], Inst::Any | Inst::AnyNotNewline);
                    resume_repeat(&mut a, &pl, k, &units, matches!(mode, RepeatMode::Lazy), max != u32::MAX, pk);
                },
                _ => return None,
            }
        }
        k += 1;
    }
    let words = match a.finish() {
        Some(w) => w,
        None => return None,
    };
    let bw = d0 + data.len() as u32;
    Some(
        BtCode {
            words,
            shape: Shape { fw: 4 + pl.nv, bw, slo: B_END, shi: d0, x12: false },
            classes: pl.cls,
            nclasses,
            nsites,
            data,
            slots: pl.nslots,
            regs: pl.nregs,
            bail: pl.bclass,
            vlo,
            vspan,
            vlo2,
            vspan2,
            fold: super::btvalidate::fold_of(p),
        },
    )
}

} // verus!
