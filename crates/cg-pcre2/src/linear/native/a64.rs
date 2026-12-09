//! The aarch64 encoder: a [`Program`] as code with the [`Entry`](super::Entry)
//! ABI, from a fixed subset of instructions (docs/jit.md section 2.2, frozen
//! for the checker).
//!
//! Registers: x0 subject, x1 length, x2 position, x3 output slots, x4 path
//! slots, x5 class table, x6 the last match's end, x7 the word table; w8
//! "this step recorded", w9 the unit's class, x10 and x11 scratch. Every
//! load of the subject at x2 follows `cmp x2, x1; b.hs` on its path, and
//! every load at x2 - 1 follows `cbz x2` not taken.
//!
//! The steps compare class numbers, which the class table (data) maps
//! units to, and the vector runs load their range constants from data
//! ([`super::CODE_DATA`]). A unit of the pattern reaches a word only as a
//! vector constant's offset or as the line anchors' newline immediate
//! (JS7, `templates::lowered`).
//!
//! Verified: every function here is total and indexes only in bounds, and
//! the words of [`encode`] and [`encode_find`] are `templates::lowered`
//! for the program.
//! Trusted: what each word does (S-jit-2), and that the code implements
//! the program (S-jit-1).

// Every `as` cast below is of a value bounded by the program: a slot below
// 16, an offset within `MAX_WORDS` (two's complement into its field).
#![allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]

use vstd::prelude::*;

use super::{
    Block, Edge, LOOK_END, LOOK_END_LINE, LOOK_NOT_WORD, LOOK_START, LOOK_START_LINE, LOOK_WORD,
    Program, Record, WIDE, has, run_ranges,
};
// The emitter's limits, so the reference encoder lays out as it does.
use super::dispatch::EQ_CLASSES;
use super::emit::VECTOR_RANGES;

verus! {

/// The most instructions a program's code may have: every conditional
/// branch reaches every instruction (19-bit word offsets).
pub const MAX_WORDS: usize = 0x3_FFFF;

/// A branch condition.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
enum Cond {
    Eq,
    Ne,
    Hs,
    Lo,
}

/// `c`'s condition field.
fn cond_bits(c: Cond) -> (r: u32)
    ensures
        r < 4,
{
    match c {
        Cond::Eq => 0,
        Cond::Ne => 1,
        Cond::Hs => 2,
        Cond::Lo => 3,
    }
}

/// A label: a block's head, a block's end code, the return, or a local one.
pub(super) type Label = usize;

/// A branch to patch once its label is placed.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
enum Fix {
    /// `b`: 26-bit offset.
    B,
    /// `b.cond`, `cbz`, `cbnz`: 19-bit offset at bit 5.
    Imm19,
}

/// Code being emitted for a program: the words, each label's place once
/// placed, and the branches to patch.
struct Asm {
    words: Vec<u32>,
    labels: Vec<Option<usize>>,
    fixes: Vec<(usize, Label, Fix)>,
    /// The program the code is for: what its words may carry (JS7,
    /// `ok`).
    // Ghost: only the proofs read it.
    #[allow(dead_code)]
    p: Ghost<Program>,
}

/// `w` is a branch of `fix`'s kind, whose offset field `finish` patches:
/// `b` (top six bits), or `b.cond`, `cbz`, `cbnz` (top byte).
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

/// The words the assembler emits whole (`Asm::emit`): forms with no
/// field to fill.
spec fn fixed(w: u32) -> bool {
    w == 0xD503_245F || w == 0xD65F_03C0 || w == 0xEB01_005F || w == 0x6B0B_015F || w == 0x9100_0442 || w
        == 0xAA06_03E0 || w == 0xAA02_03E6 || w == 0xCB02_002A || w == 0xF100_415F || w == 0x3CE2_6800 || w
        == 0x4EA1_1C84 || w == 0x4E21_1C84 || w == 0x0F0C_8485 || w
        == 0x9E66_00AA || w == 0xDAC0_014A || w == 0xDAC0_114A || w == 0x9100_4042 || w == 0x8B4A_0842 || w
        == 0xB100_04DF || w == 0xAA02_03EC || w == 0xAA0C_03E2 || w == 0x5100_05AD
}

/// A word whose top byte is neither `cmp wN, #imm`'s nor `ldr qD, [x7,
/// #16imm]`'s carries no immediate JS7 bounds.
proof fn lemma_plain(w: u32, p: Program)
    requires
        w >> 24 != 0x71,
        w >> 24 != 0x3D,
    ensures
        super::templates::lowered(w, p),
{
    assert(w & 0xFFFC_001F != 0x7100_001F && w & 0xFFC0_03E0 != 0x3DC0_00E0) by (bit_vector)
        requires
            w >> 24 != 0x71,
            w >> 24 != 0x3D,
    ;
}

/// The whole words carry no immediate JS7 bounds.
proof fn lemma_fixed(w: u32, p: Program)
    requires
        fixed(w),
    ensures
        super::templates::lowered(w, p),
{
    assert(w >> 24 != 0x71 && w >> 24 != 0x3D) by (bit_vector)
        requires
            w == 0xD503_245F || w == 0xD65F_03C0 || w == 0xEB01_005F || w == 0x6B0B_015F || w == 0x9100_0442 || w
                == 0xAA06_03E0 || w == 0xAA02_03E6 || w == 0xCB02_002A || w == 0xF100_415F || w == 0x3CE2_6800 || w
                == 0x4EA1_1C84 || w == 0x4E21_1C84 || w == 0x0F0C_8485 || w
                == 0x9E66_00AA || w == 0xDAC0_014A || w == 0xDAC0_114A || w == 0x9100_4042 || w == 0x8B4A_0842 || w
                == 0xB100_04DF || w == 0xAA02_03EC || w == 0xAA0C_03E2 || w == 0x5100_05AD,
    ;
    lemma_plain(w, p);
}

/// A branch of either kind carries no immediate JS7 bounds, and is of one
/// kind only.
proof fn lemma_kind(w: u32, fix: Fix, p: Program)
    requires
        kind(w, fix),
    ensures
        super::templates::lowered(w, p),
        !(kind(w, Fix::B) && kind(w, Fix::Imm19)),
{
    assert(w & 0xFC00_0000 == 0x1400_0000 ==> w >> 24 != 0x71 && w >> 24 != 0x3D && w & 0xFF00_0000 != 0x5400_0000
        && w & 0xFF00_0000 != 0xB400_0000 && w & 0xFF00_0000 != 0xB500_0000 && w & 0xFF00_0000 != 0x3400_0000 && w
        & 0xFF00_0000 != 0x3500_0000) by (bit_vector);
    assert((w & 0xFF00_0000 == 0x5400_0000 || w & 0xFF00_0000 == 0xB400_0000 || w & 0xFF00_0000 == 0xB500_0000 || w
        & 0xFF00_0000 == 0x3400_0000 || w & 0xFF00_0000 == 0x3500_0000) ==> w >> 24 != 0x71 && w >> 24 != 0x3D)
        by (bit_vector);
    lemma_plain(w, p);
}

/// `b`, the assembler `a` became, is still `ok` for the same
/// program.
spec fn kept(a: Asm, b: Asm) -> bool {
    b.ok() && b.p == a.p
}

impl Asm {
    /// JS7 of the code so far: every word is `templates::lowered` for the program,
    /// and every branch to patch is a word of its kind.
    spec fn ok(&self) -> bool {
        &&& forall|pc: int| 0 <= pc < self.words@.len() ==> super::templates::lowered(#[trigger] self.words@[pc], self.p@)
        &&& forall|j: int|
            0 <= j < self.fixes@.len() ==> (#[trigger] self.fixes@[j]).0 < self.words@.len() && kind(
                self.words@[self.fixes@[j].0 as int],
                self.fixes@[j].2,
            )
    }

    fn new(Ghost(p): Ghost<Program>) -> (r: Self)
        ensures
            r.ok(),
            r.p@ == p,
    {
        Asm { words: Vec::new(), labels: Vec::new(), fixes: Vec::new(), p: Ghost(p) }
    }

    /// The number of words emitted.
    fn len(&self) -> usize {
        self.words.len()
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

    /// Places `l` at the next word (a label that does not exist is ignored:
    /// its branches then fail `finish`).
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

    /// Emits `w`, a whole word (`fixed`) or one whose fields JS7 bounds.
    fn emit(&mut self, w: u32)
        requires
            old(self).ok(),
            fixed(w) || super::templates::lowered(w, old(self).p@),
        ensures
            kept(*old(self), *final(self)),
            final(self).words@ == old(self).words@.push(w),
            final(self).fixes@ == old(self).fixes@,
    {
        proof {
            if fixed(w) {
                lemma_fixed(w, self.p@);
            }
        }
        self.words.push(w);
        assert forall|j: int| 0 <= j < self.fixes@.len() implies (#[trigger] self.fixes@[j]).0 < self.words@.len()
            && kind(self.words@[self.fixes@[j].0 as int], self.fixes@[j].2) by {
            assert(old(self).fixes@[j].0 < old(self).words@.len());
        }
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
            lemma_kind(word, fix, self.p@);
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

    fn b_cond(&mut self, c: Cond, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let cb = cond_bits(c);
        let w = 0x5400_0000 | cb;
        assert(w & 0xFF00_0000 == 0x5400_0000) by (bit_vector)
            requires
                w == 0x5400_0000 | cb,
                cb < 4,
        ;
        self.branch(w, l, Fix::Imm19);
    }

    /// `cbz x2` / `cbnz x2`.
    fn cb_x2(&mut self, nonzero: bool, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(0xB500_0002u32 & 0xFF00_0000 == 0xB500_0000 && 0xB400_0002u32 & 0xFF00_0000 == 0xB400_0000)
            by (bit_vector);
        self.branch(if nonzero { 0xB500_0002 } else { 0xB400_0002 }, l, Fix::Imm19);
    }

    /// `cbnz w8`.
    fn cbnz_w8(&mut self, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(0x3500_0008u32 & 0xFF00_0000 == 0x3500_0000) by (bit_vector);
        self.branch(0x3500_0008, l, Fix::Imm19);
    }

    /// `cbnz x10`.
    fn cbnz_x10(&mut self, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(0xB500_000Au32 & 0xFF00_0000 == 0xB500_0000) by (bit_vector);
        self.branch(0xB500_000A, l, Fix::Imm19);
    }

    /// `cmp x2, x1`.
    fn cmp_at_len(&mut self)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.emit(0xEB01_005F);
    }

    /// `cmp wN, #imm` (JS7): `cmp w9` (the dispatch) with a class index of
    /// the program, or `cmp w10` (the line anchors) with its newline.
    fn cmp_imm(&mut self, n: u32, imm: u8)
        requires
            old(self).ok(),
            (n == 9 && super::templates::class_index(old(self).p@, imm as int)) || (n == 10 && imm == old(self).p@.newline),
        ensures
            kept(*old(self), *final(self)),
    {
        let i = imm as u32;
        let w = 0x7100_001F | i << 10 | (n & 0x1F) << 5;
        assert((w >> 10) & 0xFF == i && (w >> 5) & 0x1F == n && w >> 24 == 0x71) by (bit_vector)
            requires
                w == 0x7100_001F | i << 10 | (n & 0x1F) << 5,
                i < 0x100,
                n < 32,
        ;
        assert(w & 0xFFC0_03E0 != 0x3DC0_00E0) by (bit_vector)
            requires
                w >> 24 == 0x71,
        ;
        self.emit(w);
    }

    /// `ldrb wT, [xN, xM]`.
    fn ldrb(&mut self, t: u32, n: u32, m: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x3860_6800 | (m & 0x1F) << 16 | (n & 0x1F) << 5 | (t & 0x1F);
        assert(w >> 24 == 0x38) by (bit_vector)
            requires
                w == 0x3860_6800 | (m & 0x1F) << 16 | (n & 0x1F) << 5 | (t & 0x1F),
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `ldr qD, [x7, #(256 + 16 * u)]`: unit `u` 16 times, from the
    /// constant tables ([`super::CODE_DATA`]).
    fn splat(&mut self, d: u32, u: u8)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let v = u as u32;
        let off = 16 + v;
        let w = 0x3DC0_00E0 | off << 10 | (d & 0x1F);
        assert((w >> 10) & 0xFFF == off && w >> 24 == 0x3D) by (bit_vector)
            requires
                w == 0x3DC0_00E0 | off << 10 | (d & 0x1F),
                off < 0x110,
        ;
        assert(w & 0xFFFC_001F != 0x7100_001F) by (bit_vector)
            requires
                w >> 24 == 0x3D,
        ;
        self.emit(w);
    }

    /// `sub xT, x2, #1`.
    fn sub_at_1(&mut self, t: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0xD100_0440 | (t & 0x1F);
        assert(w >> 24 == 0xD1) by (bit_vector)
            requires
                w == 0xD100_0440 | (t & 0x1F),
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `movz wT, #imm` (imm below 16 bits).
    fn movz(&mut self, t: u32, imm: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x5280_0000 | (imm & 0xFFFF) << 5 | (t & 0x1F);
        assert(w >> 24 == 0x52) by (bit_vector)
            requires
                w == 0x5280_0000 | (imm & 0xFFFF) << 5 | (t & 0x1F),
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `str x2, [xB, #8k]` (k below 32).
    fn str_at(&mut self, base: u32, k: usize)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(k & 0x1F < 32) by (bit_vector);
        let f = (k & 0x1F) as u32;
        let w = 0xF900_0002 | f << 10 | (base & 0x1F) << 5;
        assert(w >> 24 == 0xF9) by (bit_vector)
            requires
                w == 0xF900_0002 | f << 10 | (base & 0x1F) << 5,
                f < 32,
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `out[k] = path[k]`: `ldr x11, [x4, #8k]; str x11, [x3, #8k]`.
    fn copy_slot(&mut self, k: usize)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(k & 0x1F < 32) by (bit_vector);
        let k = (k & 0x1F) as u32;
        let ld = 0xF940_008B | k << 10;
        let st = 0xF900_006B | k << 10;
        assert(ld >> 24 == 0xF9 && st >> 24 == 0xF9) by (bit_vector)
            requires
                ld == 0xF940_008B | k << 10,
                st == 0xF900_006B | k << 10,
                k < 32,
        ;
        proof {
            lemma_plain(ld, self.p@);
            lemma_plain(st, self.p@);
        }
        self.emit(ld);
        self.emit(st);
    }

    /// `mov x6, x2`: the match ends here.
    fn found_here(&mut self)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        self.emit(0xAA02_03E6);
    }

    /// `movz w13, #imm` (imm below 16): a find program's tries.
    fn movz_w13(&mut self, imm: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0x5280_000D | (imm & 0xF) << 5;
        assert(w >> 24 == 0x52) by (bit_vector)
            requires
                w == 0x5280_000D | (imm & 0xF) << 5,
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `str xT, [x4, #8k]` (k below 32): a find program's path store.
    fn str_path(&mut self, t: u32, k: u32)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        let w = 0xF900_0080 | (k & 0x1F) << 10 | (t & 0x1F);
        assert(w >> 24 == 0xF9) by (bit_vector)
            requires
                w == 0xF900_0080 | (k & 0x1F) << 10 | (t & 0x1F),
        ;
        proof {
            lemma_plain(w, self.p@);
        }
        self.emit(w);
    }

    /// `cbz w13`: a find program's tries spent.
    fn cbz_w13(&mut self, l: Label)
        requires
            old(self).ok(),
        ensures
            kept(*old(self), *final(self)),
    {
        assert(0x3400_000Du32 & 0xFF00_0000 == 0x3400_0000) by (bit_vector);
        self.branch(0x3400_000D, l, Fix::Imm19);
    }

    /// The code with every branch patched, or `None` when it is longer
    /// than [`MAX_WORDS`], a branch names a label never placed or placed
    /// at the end, or the branches are not in the order `branch` records
    /// them. Its words are `templates::lowered` for the program (JS7).
    fn finish(self) -> (r: Option<Vec<u32>>)
        requires
            self.ok(),
        ensures
            r matches Some(w) ==> w@.len() == self.words@.len() && w@.len() <= MAX_WORDS
                && forall|j: int| 0 <= j < self.fixes@.len() ==> #[trigger] lands(self.fixes@[j], self.labels@, w@),
            r matches Some(w) ==> forall|pc: int|
                0 <= pc < w@.len() ==> super::templates::lowered(#[trigger] w@[pc], self.p@),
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
                forall|pc: int| 0 <= pc < words@.len() ==> super::templates::lowered(#[trigger] words@[pc], self.p@),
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
            // The offset in words, two's complement in the field's width.
            let (back, d) = if to >= at {
                (false, to - at)
            } else {
                (true, at - to)
            };
            let w = words[at];
            proof {
                lemma_kind(w, fix, self.p@);
            }
            let patched = match fix {
                Fix::B => {
                    let f = if back { (0x0400_0000 - d) as u32 } else { d as u32 };
                    proof { lemma_b(w, f, d as u32, back); }
                    assert((w & 0xFC00_0000 | f) & 0xFC00_0000 == 0x1400_0000) by (bit_vector)
                        requires
                            w & 0xFC00_0000 == 0x1400_0000,
                            f < 0x0400_0000,
                    ;
                    w & 0xFC00_0000 | f
                },
                Fix::Imm19 => {
                    let f = if back { (0x8_0000 - d) as u32 } else { d as u32 };
                    proof { lemma_imm19(w, f, d as u32, back); }
                    assert((w & 0xFF00_001F | f << 5) & 0xFF00_0000 == w & 0xFF00_0000) by (bit_vector)
                        requires
                            f < 0x8_0000,
                    ;
                    w & 0xFF00_001F | f << 5
                },
            };
            proof {
                lemma_kind(patched, fix, self.p@);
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
            assert forall|pc: int| 0 <= pc < words@.len() implies super::templates::lowered(#[trigger] words@[pc], self.p@) by {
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

/// The word offset in `w`'s branch field for `fix` (two's complement).
spec fn offset(w: u32, fix: Fix) -> int {
    match fix {
        Fix::B => {
            let f = (w & 0x03FF_FFFF) as int;
            if f >= 0x0200_0000 { f - 0x0400_0000 } else { f }
        },
        Fix::Imm19 => {
            let f = ((w >> 5) & 0x7_FFFF) as int;
            if f >= 0x4_0000 { f - 0x8_0000 } else { f }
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

/// A `b` patched with `f`, the offset `d` (or `-d`) in its 26-bit field,
/// holds that offset.
proof fn lemma_b(w: u32, f: u32, d: u32, back: bool)
    requires
        d < 0x4_0000,
        back ==> d > 0 && f == 0x0400_0000 - d,
        !back ==> f == d,
    ensures
        offset(w & 0xFC00_0000 | f, Fix::B) == if back { -(d as int) } else { d as int },
{
    assert((w & 0xFC00_0000 | f) & 0x03FF_FFFF == f) by (bit_vector)
        requires f < 0x0400_0000;
}

/// A `b.cond`, `cbz` or `cbnz` patched with `f`, the offset `d` (or `-d`)
/// in its 19-bit field at bit 5, holds that offset.
proof fn lemma_imm19(w: u32, f: u32, d: u32, back: bool)
    requires
        d < 0x4_0000,
        back ==> d > 0 && f == 0x8_0000 - d,
        !back ==> f == d,
    ensures
        offset(w & 0xFF00_001F | f << 5, Fix::Imm19) == if back { -(d as int) } else { d as int },
{
    assert(((w & 0xFF00_001F | f << 5) >> 5) & 0x7_FFFF == f) by (bit_vector)
        requires f < 0x8_0000;
}

} // verus!
verus! {

/// Branches to `fail` unless every look in `looks` holds at x2 (OP1's
/// `looks_hold`). Uses w10 and w11.
fn looks(a: &mut Asm, looks: u8, newline: u8, fail: Label)
    requires
        old(a).ok(),
        newline == old(a).p@.newline,
    ensures
        kept(*old(a), *final(a)),
{
    if looks & LOOK_START != 0 {
        a.cb_x2(true, fail);
    }
    if looks & LOOK_END != 0 {
        a.cmp_at_len();
        a.b_cond(Cond::Ne, fail);
    }
    if looks & LOOK_START_LINE != 0 {
        let ok = a.label();
        a.cb_x2(false, ok);
        a.sub_at_1(10);
        a.ldrb(10, 0, 10);
        a.cmp_imm(10, newline);
        a.b_cond(Cond::Ne, fail);
        a.place(ok);
    }
    if looks & LOOK_END_LINE != 0 {
        let ok = a.label();
        a.cmp_at_len();
        a.b_cond(Cond::Hs, ok);
        a.ldrb(10, 0, 2);
        a.cmp_imm(10, newline);
        a.b_cond(Cond::Ne, fail);
        a.place(ok);
    }
    if looks & (LOOK_WORD | LOOK_NOT_WORD) != 0 {
        let before = a.label();
        let after = a.label();
        a.movz(10, 0);
        a.cb_x2(false, before);
        a.sub_at_1(10);
        a.ldrb(10, 0, 10);
        a.ldrb(10, 7, 10);
        a.place(before);
        a.movz(11, 0);
        a.cmp_at_len();
        a.b_cond(Cond::Hs, after);
        a.ldrb(11, 0, 2);
        a.ldrb(11, 7, 11);
        a.place(after);
        // cmp w10, w11
        a.emit(0x6B0B_015F);
        if looks & LOOK_WORD != 0 {
            a.b_cond(Cond::Eq, fail);
        }
        if looks & LOOK_NOT_WORD != 0 {
            a.b_cond(Cond::Ne, fail);
        }
    }
}

/// The record at x2 (OP1 `record`): `out[k]` for `k < n` is x2 for a saved
/// slot and the path's otherwise, and x6 becomes x2.
fn record(a: &mut Asm, r: Record, n: usize)
    requires
        old(a).ok(),
    ensures
        kept(*old(a), *final(a)),
{
    let mut k: usize = 0;
    while k < n && k < WIDE
        invariant
            k <= WIDE,
            kept(*old(a), *a),
        decreases WIDE - k,
    {
        if r.saves & (1u32 << (k as u32)) != 0 {
            a.str_at(3, k);
        } else {
            a.copy_slot(k);
        }
        k += 1;
    }
    a.found_here();
}

/// One edge from a block whose record is `rec` (a block `heads` does not
/// name returns: `encode` refuses such a program first).
fn edge(a: &mut Asm, e: Edge, rec: Option<Record>, newline: u8, wd: usize, heads: &Vec<Label>, ret: Label)
    requires
        wd <= 32,
        old(a).ok(),
        newline == old(a).p@.newline,
    ensures
        kept(*old(a), *final(a)),
{
    match e {
        Edge::Stop => a.b(ret),
        Edge::Go { looks: lk, saves, wins, to } => {
            if wins {
                match rec {
                    Some(r) => {
                        if r.looks == 0 {
                            a.b(ret);
                            return;
                        }
                        a.cbnz_w8(ret);
                    },
                    None => {},
                }
            }
            if lk != 0 {
                looks(a, lk, newline, ret);
            }
            let mut k: usize = 0;
            while k < wd
                invariant
                    k <= wd <= 32,
                    kept(*old(a), *a),
                decreases wd - k,
            {
                if saves & (1u32 << (k as u32)) != 0 {
                    a.str_at(4, k);
                }
                k += 1;
            }
            // add x2, x2, #1
            a.emit(0x9100_0442);
            if (to as usize) < heads.len() {
                a.b(heads[to as usize]);
            } else {
                a.b(ret);
            }
        },
    }
}

/// The runs of consecutive classes in `to` (at most 256) with the same
/// target, each as its first class and the target: the leaves of
/// [`dispatch`]'s search tree.
pub(super) fn target_runs(to: &Vec<Label>) -> (r: Vec<(u8, Label)>)
    ensures
        r@.len() <= to@.len(),
        r@.len() <= 256,
        forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).0 < to@.len(),
{
    let mut ranges: Vec<(u8, Label)> = Vec::new();
    let mut c: usize = 0;
    while c < to.len() && c < 256
        invariant
            c <= 256,
            c <= to@.len(),
            ranges@.len() <= c,
            forall|j: int| 0 <= j < ranges@.len() ==> (#[trigger] ranges@[j]).0 < c,
        decreases 256 - c,
    {
        let l = to[c];
        let fresh = ranges.len() == 0 || ranges[ranges.len() - 1].1 != l;
        if fresh {
            ranges.push((c as u8, l));
        }
        c += 1;
    }
    ranges
}

/// Branches on w9's class to `to[class]` (at most 256 classes): a search
/// tree over the runs of consecutive classes with the same target
/// (`cmp w9, #first; b.hs` per level), the left half of each split first,
/// then the right half at its label; a step costs about two instructions
/// per level, not one compare per class.
#[verifier::spinoff_prover]
fn dispatch(a: &mut Asm, to: &Vec<Label>)
    requires
        old(a).ok(),
        forall|c: int| 0 <= c < to@.len() ==> super::templates::class_index(old(a).p@, c),
    ensures
        kept(*old(a), *final(a)),
{
    let ranges = target_runs(to);
    assert forall|j: int| 0 <= j < ranges@.len() implies super::templates::class_index(
        old(a).p@,
        (#[trigger] ranges@[j]).0 as int,
    ) by {
        assert(ranges@[j].0 < to@.len());
    }
    if ranges.len() == 0 {
        return;
    }
    // Each range is taken once as a leaf and each split once: 2n - 1 steps.
    let mut todo: Vec<(usize, usize, Option<Label>)> = Vec::new();
    todo.push((0, ranges.len(), None));
    let mut fuel: usize = 2 * ranges.len();
    while fuel > 0
        invariant
            ranges@.len() <= 256,
            kept(*old(a), *a),
            forall|j: int|
                0 <= j < ranges@.len() ==> super::templates::class_index(old(a).p@, (#[trigger] ranges@[j]).0 as int),
            forall|j: int| 0 <= j < todo@.len() ==> #[trigger] todo@[j].0 <= todo@[j].1 <= ranges@.len(),
        decreases fuel,
    {
        fuel -= 1;
        let (lo, hi, at) = match todo.pop() {
            Some(t) => t,
            None => break,
        };
        match at {
            Some(l) => a.place(l),
            None => {},
        }
        if hi - lo <= 1 {
            if lo < ranges.len() {
                a.b(ranges[lo].1);
            }
            continue;
        }
        let mid = lo + (hi - lo) / 2;
        let right = a.label();
        a.cmp_imm(9, ranges[mid].0);
        a.b_cond(Cond::Hs, right);
        todo.push((mid, hi, Some(right)));
        todo.push((lo, mid, None));
    }
}

/// The target of all but at most [`EQ_CLASSES`] of `to`'s classes (at most
/// 256), and how many are off it, when there is one: the dispatch
/// [`equality`] emits.
pub(super) fn common_target(to: &Vec<Label>) -> (r: Option<(Label, usize)>)
    ensures
        r matches Some((_, off)) ==> off <= EQ_CLASSES,
{
    // The targets and how many classes each has.
    let mut counts: Vec<(Label, usize)> = Vec::new();
    let mut c: usize = 0;
    while c < to.len() && c < 256
        invariant
            c <= 256,
        decreases 256 - c,
    {
        let l = to[c];
        let mut j: usize = 0;
        let mut seen = false;
        while j < counts.len()
            invariant
                j <= counts@.len(),
                c < 256,
            decreases counts@.len() - j,
        {
            if counts[j].0 == l {
                let n = counts[j].1;
                if n < 256 {
                    counts[j] = (l, n + 1);
                }
                seen = true;
            }
            j += 1;
        }
        if !seen {
            counts.push((l, 1));
        }
        c += 1;
    }
    if counts.len() == 0 {
        return None;
    }
    let mut common: Label = counts[0].0;
    let mut most: usize = counts[0].1;
    let mut j: usize = 1;
    while j < counts.len()
        invariant
            j <= counts@.len(),
        decreases counts@.len() - j,
    {
        if counts[j].1 > most {
            common = counts[j].0;
            most = counts[j].1;
        }
        j += 1;
    }
    let n = if to.len() < 256 {
        to.len()
    } else {
        256
    };
    if most > n || n - most > EQ_CLASSES {
        return None;
    }
    Some((common, n - most))
}

/// [`dispatch`] by equality when every class but at most [`EQ_CLASSES`]
/// has one target ([`common_target`]; `cmp w9, #c; b.eq` for each other
/// class, then `b` to that target): a literal state, where the tree would
/// take two levels for one class. Whether it emitted the dispatch.
fn equality(a: &mut Asm, to: &Vec<Label>) -> bool
    requires
        old(a).ok(),
        forall|c: int| 0 <= c < to@.len() ==> super::templates::class_index(old(a).p@, c),
    ensures
        kept(*old(a), *final(a)),
{
    let common = match common_target(to) {
        Some((common, _)) => common,
        None => return false,
    };
    let n = if to.len() < 256 {
        to.len()
    } else {
        256
    };
    let mut c: usize = 0;
    while c < n
        invariant
            n <= 256,
            n <= to@.len(),
            kept(*old(a), *a),
            forall|c: int| 0 <= c < to@.len() ==> super::templates::class_index(old(a).p@, c),
        decreases n - c,
    {
        if to[c] != common {
            a.cmp_imm(9, c as u8);
            a.b_cond(Cond::Eq, to[c]);
        }
        c += 1;
    }
    a.b(common);
    true
}

/// The ranges of units [`vector_run`] tests for `blk`'s run, and whether
/// they are the exit set's (the units that leave the run) or the run
/// set's: the set with fewer ranges, or `None` when both have more than
/// [`VECTOR_RANGES`] and the run has no vector scan.
pub(super) fn vector_ranges(p: &Program, blk: &Block) -> (r: Option<(bool, Vec<(u8, u8)>)>)
    ensures
        r matches Some((_, rs)) ==> 1 <= rs@.len() <= VECTOR_RANGES,
        r matches Some((_, rs)) ==> forall|j: int| 0 <= j < rs@.len() ==> #[trigger] rs@[j].0 <= rs@[j].1,
{
    let rl = run_ranges(p, blk, true);
    let re = run_ranges(p, blk, false);
    let exit_set = re.len() <= rl.len();
    let rs = if exit_set {
        re
    } else {
        rl
    };
    if rs.len() == 0 || rs.len() > VECTOR_RANGES {
        return None;
    }
    Some((exit_set, rs))
}

/// The run's vector scan (OP1 `run`, 16 units at a time): while at least
/// 16 units are left, `ldr q0, [x0, x2]` (so no load passes the subject),
/// a mask of the units that leave the run, from the exit set's ranges or
/// the complement of the run set's, whichever has fewer; at the first
/// leaving unit, x2 moves to it. Then the unit-at-a-time loop at `scalar`
/// goes on from x2 (it finishes the last 15 units). Nothing when both
/// sets have more than [`VECTOR_RANGES`] ranges ([`vector_ranges`]).
fn vector_run(a: &mut Asm, p: &Program, blk: &Block, scalar: Label)
    requires
        old(a).ok(),
    ensures
        kept(*old(a), *final(a)),
{
    let (exit_set, rs) = match vector_ranges(p, blk) {
        Some(v) => v,
        None => return,
    };
    // The constants: v(16+2k) the range's first unit, v(17+2k) its width.
    let mut k: usize = 0;
    while k < rs.len()
        invariant
            k <= rs@.len() <= VECTOR_RANGES,
            forall|j: int| 0 <= j < rs@.len() ==> #[trigger] rs@[j].0 <= rs@[j].1,
            kept(*old(a), *a),
        decreases rs@.len() - k,
    {
        let (lo, hi) = rs[k];
        let kk = k as u32;
        a.splat(16 + 2 * kk, lo);
        a.splat(17 + 2 * kk, hi - lo);
        k += 1;
    }
    let top = a.label();
    let found = a.label();
    a.place(top);
    // sub x10, x1, x2; cmp x10, #16; b.lo scalar
    a.emit(0xCB02_002A);
    a.emit(0xF100_415F);
    a.b_cond(Cond::Lo, scalar);
    // ldr q0, [x0, x2]
    a.emit(0x3CE2_6800);
    let mut k: u32 = 0;
    while (k as usize) < rs.len()
        invariant
            rs@.len() <= VECTOR_RANGES,
            k <= VECTOR_RANGES,
            kept(*old(a), *a),
        decreases VECTOR_RANGES - k,
    {
        // sub v1.16b, v0.16b, v(16+2k).16b
        let vm = 16 + 2 * k;
        let sub = 0x6E20_8401 | vm << 16u32;
        assert(sub >> 24 == 0x6E) by (bit_vector)
            requires
                sub == 0x6E20_8401 | vm << 16u32,
                vm < 32,
        ;
        proof {
            lemma_plain(sub, a.p@);
        }
        a.emit(sub);
        let into: u32 = if k == 0 {
            4
        } else {
            1
        };
        if exit_set {
            // cmhs vI.16b, v(17+2k).16b, v1.16b: in the exit range
            let vn = 17 + 2 * k;
            let cmhs = 0x6E20_3C00 | 1u32 << 16u32 | vn << 5u32 | into;
            assert(cmhs >> 24 == 0x6E) by (bit_vector)
                requires
                    cmhs == 0x6E20_3C00 | 1u32 << 16u32 | vn << 5u32 | into,
                    vn < 32,
                    into <= 4,
            ;
            proof {
                lemma_plain(cmhs, a.p@);
            }
            a.emit(cmhs);
        } else {
            // cmhi vI.16b, v1.16b, v(17+2k).16b: outside the run range
            let vn = 17 + 2 * k;
            let cmhi = 0x6E20_3400 | vn << 16u32 | 1u32 << 5u32 | into;
            assert(cmhi >> 24 == 0x6E) by (bit_vector)
                requires
                    cmhi == 0x6E20_3400 | vn << 16u32 | 1u32 << 5u32 | into,
                    vn < 32,
                    into <= 4,
            ;
            proof {
                lemma_plain(cmhi, a.p@);
            }
            a.emit(cmhi);
        }
        if k > 0 {
            // orr / and v4.16b, v4.16b, v1.16b
            a.emit(
                if exit_set {
                    0x4EA1_1C84
                } else {
                    0x4E21_1C84
                },
            );
        }
        k += 1;
    }
    // shrn v5.8b, v4.8h, #4; fmov x10, d5; cbnz x10, found: four mask
    // bits per unit, zero when no unit leaves
    a.emit(0x0F0C_8485);
    a.emit(0x9E66_00AA);
    a.cbnz_x10(found);
    // add x2, x2, #16; b top
    a.emit(0x9100_4042);
    a.b(top);
    a.place(found);
    // rbit x10, x10; clz x10, x10; add x2, x2, x10, lsr #2
    a.emit(0xDAC0_014A);
    a.emit(0xDAC0_114A);
    a.emit(0x8B4A_0842);
}

/// Whether [`vector_run`] emits a scan for `blk` ([`vector_ranges`]).
fn vectorized(p: &Program, blk: &Block) -> bool {
    vector_ranges(p, blk).is_some()
}

/// The run's dispatch on w9's class: to `stay` for a class of the run,
/// to `leave` for every other ([`run_targets`]).
fn run_dispatch(a: &mut Asm, p: &Program, blk: &Block, stay: Label, leave: Label)
    requires
        old(a).ok(),
        old(a).p@ == *p,
    ensures
        kept(*old(a), *final(a)),
{
    let to = run_targets(blk, class_count(p), stay, leave);
    if !equality(a, &to) {
        dispatch(a, &to);
    }
}

/// The classes `p`'s units fall in (at most 256): each below it is a class
/// index of `p`.
pub(super) fn class_count(p: &Program) -> (r: usize)
    ensures
        1 <= r <= 256,
        forall|c: int| 0 <= c < r ==> super::templates::class_index(*p, c),
{
    let mut most: usize = 1;
    let mut b: usize = 0;
    assert(0 <= p.classes@[0] as int);
    while b < 256
        invariant
            b <= 256,
            1 <= most <= 256,
            exists|u: int| 0 <= u < 256 && most - 1 <= #[trigger] p.classes@[u] as int,
        decreases 256 - b,
    {
        let c = p.classes[b] as usize + 1;
        if c > most {
            most = c;
            assert(most - 1 <= p.classes@[b as int] as int);
        }
        b += 1;
    }
    let ghost u = choose|u: int| 0 <= u < 256 && most - 1 <= #[trigger] p.classes@[u] as int;
    assert forall|c: int| 0 <= c < most implies super::templates::class_index(*p, c) by {
        assert(c <= p.classes@[u] as int);
    }
    most
}

/// The arm of `blk` that lists class `c`, if any.
fn arm_of(blk: &Block, c: u8) -> (r: Option<usize>)
    ensures
        r matches Some(j) ==> j < blk.arms@.len(),
{
    let mut j: usize = 0;
    while j < blk.arms.len()
        invariant
            j <= blk.arms@.len(),
        decreases blk.arms@.len() - j,
    {
        if has(&blk.arms[j].0, c) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// The targets of the `classes` classes in the unit-at-a-time loop of
/// `blk`'s run: `next` for a class in the run, `step` for one that leaves
/// it.
pub(super) fn run_targets(blk: &Block, classes: usize, next: Label, step: Label) -> (r: Vec<Label>)
    requires
        classes <= 256,
    ensures
        r@.len() == classes,
{
    let mut to: Vec<Label> = Vec::new();
    let mut c: usize = 0;
    while c < classes
        invariant
            classes <= 256,
            c <= classes,
            to@.len() == c,
        decreases classes - c,
    {
        to.push(
            if has(&blk.run, c as u8) {
                next
            } else {
                step
            },
        );
        c += 1;
    }
    to
}

/// The targets of the `classes` classes in `blk`'s step: `arms[j]` for a
/// class that arm `j` is the first to list ([`arm_of`]), `def` for the
/// others.
pub(super) fn arm_targets(blk: &Block, classes: usize, arms: &Vec<Label>, def: Label) -> (r: Vec<Label>)
    requires
        classes <= 256,
        arms@.len() == blk.arms@.len(),
    ensures
        r@.len() == classes,
{
    let mut to: Vec<Label> = Vec::new();
    let mut c: usize = 0;
    while c < classes
        invariant
            classes <= 256,
            c <= classes,
            to@.len() == c,
            arms@.len() == blk.arms@.len(),
        decreases classes - c,
    {
        to.push(
            match arm_of(blk, c as u8) {
                Some(j) => arms[j],
                None => def,
            },
        );
        c += 1;
    }
    to
}

fn block(a: &mut Asm, p: &Program, i: usize, heads: &Vec<Label>, ret: Label)
    requires
        i < p.blocks@.len(),
        i < heads@.len(),
        old(a).ok(),
        old(a).p@ == *p,
    ensures
        kept(*old(a), *final(a)),
{
    let blk: &Block = &p.blocks[i];
    let n = p.slots as usize;
    a.place(heads[i]);
    if i == 0 {
        a.b(ret);
        return;
    }
    let end = a.label();
    let step = a.label();
    let scalar = a.label();
    // The gate: the first unit tested alone, the vector scan entered only
    // after it stays, as most runs are shorter than the scan's set-up.
    if blk.run.len() > 0 && vectorized(p, blk) {
        let scan = a.label();
        a.cmp_at_len();
        a.b_cond(Cond::Hs, end);
        a.ldrb(9, 0, 2);
        a.ldrb(9, 5, 9);
        run_dispatch(a, p, blk, scan, step);
        a.place(scan);
        a.emit(0x9100_0442);
        vector_run(a, p, blk, scalar);
    }
    // run(s) and step(s): the unit's class in w9.
    a.place(scalar);
    a.cmp_at_len();
    a.b_cond(Cond::Hs, end);
    a.ldrb(9, 0, 2);
    a.ldrb(9, 5, 9);
    let classes = class_count(p);
    if blk.run.len() > 0 {
        let next = a.label();
        run_dispatch(a, p, blk, next, step);
        a.place(next);
        a.emit(0x9100_0442);
        a.b(scalar);
    }
    a.place(step);
    // record(s)
    match blk.record {
        Some(r) => {
            if r.looks == 0 {
                record(a, r, n);
            } else {
                let skip = a.label();
                a.movz(8, 0);
                looks(a, r.looks, p.newline, skip);
                record(a, r, n);
                a.movz(8, 1);
                a.place(skip);
            }
        },
        None => {},
    }
    // The edges: the arms' compares, then the default inline.
    let mut arms: Vec<Label> = Vec::new();
    while arms.len() < blk.arms.len()
        invariant
            arms@.len() <= blk.arms@.len(),
            kept(*old(a), *a),
        decreases blk.arms@.len() - arms@.len(),
    {
        let l = a.label();
        arms.push(l);
    }
    let def = a.label();
    let to = arm_targets(blk, classes, &arms, def);
    if !equality(a, &to) {
        dispatch(a, &to);
    }
    a.place(def);
    edge(a, blk.default, blk.record, p.newline, p.width(), heads, ret);
    let mut j: usize = 0;
    while j < blk.arms.len()
        invariant
            j <= blk.arms@.len(),
            arms@.len() == blk.arms@.len(),
            kept(*old(a), *a),
            old(a).p@ == *p,
        decreases blk.arms@.len() - j,
    {
        a.place(arms[j]);
        edge(a, blk.arms[j].1, blk.record, p.newline, p.width(), heads, ret);
        j += 1;
    }
    // end: x2 is the length here.
    a.place(end);
    match blk.end {
        Some(r) => {
            looks(a, r.looks, p.newline, ret);
            record(a, r, n);
        },
        None => {},
    }
    a.b(ret);
}

/// `p`'s edges all name its blocks.
fn edges_in(p: &Program) -> bool {
    let n = p.blocks.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == p.blocks@.len(),
        decreases n - i,
    {
        let blk = &p.blocks[i];
        let mut j: usize = 0;
        while j < blk.arms.len()
            invariant
                j <= blk.arms@.len(),
            decreases blk.arms@.len() - j,
        {
            match blk.arms[j].1 {
                Edge::Go { to, .. } => {
                    if to as usize >= n {
                        return false;
                    }
                },
                Edge::Stop => {},
            }
            j += 1;
        }
        match blk.default {
            Edge::Go { to, .. } => {
                if to as usize >= n {
                    return false;
                }
            },
            Edge::Stop => {},
        }
        i += 1;
    }
    true
}

/// `e`'s block, if it names one below `n`.
fn target(e: Edge, n: usize) -> (r: Option<usize>)
    ensures
        r matches Some(t) ==> t < n,
{
    match e {
        Edge::Go { to, .. } => if (to as usize) < n {
            Some(to as usize)
        } else {
            None
        },
        Edge::Stop => None,
    }
}

/// Marks `t` reached, queueing it the first time.
fn reach(seen: &mut Vec<bool>, order: &mut Vec<usize>, t: Option<usize>)
    requires
        t matches Some(t) ==> t < old(seen)@.len(),
        old(order)@.len() <= old(seen)@.len(),
        forall|k: int| 0 <= k < old(order)@.len() ==> (#[trigger] old(order)@[k]) < old(seen)@.len(),
    ensures
        final(seen)@.len() == old(seen)@.len(),
        final(order)@.len() <= final(seen)@.len(),
        final(order)@.len() >= old(order)@.len(),
        forall|k: int| 0 <= k < old(order)@.len() ==> final(order)@[k] == old(order)@[k],
        forall|k: int| 0 <= k < final(order)@.len() ==> (#[trigger] final(order)@[k]) < final(seen)@.len(),
{
    match t {
        Some(t) if !seen[t] && order.len() < seen.len() => {
            seen.set(t, true);
            order.push(t);
        },
        _ => {},
    }
}

/// The blocks a search can enter from `p.start`: every other block's code
/// would never run, so [`encode`] emits none for it.
pub(super) fn reachable(p: &Program) -> (r: Vec<bool>)
    ensures
        r@.len() == p.blocks@.len(),
{
    let n = p.blocks.len();
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n
        invariant
            seen@.len() <= n,
            n == p.blocks@.len(),
        decreases n - seen@.len(),
    {
        seen.push(false);
    }
    let mut order: Vec<usize> = Vec::new();
    if (p.start as usize) < n {
        reach(&mut seen, &mut order, Some(p.start as usize));
    }
    let mut k: usize = 0;
    while k < order.len()
        invariant
            seen@.len() == n,
            n == p.blocks@.len(),
            order@.len() <= n,
            k <= order@.len(),
            forall|j: int| 0 <= j < order@.len() ==> (#[trigger] order@[j]) < n,
        decreases n - k,
    {
        let blk = &p.blocks[order[k]];
        let mut j: usize = 0;
        while j < blk.arms.len()
            invariant
                j <= blk.arms@.len(),
                seen@.len() == n,
                order@.len() <= n,
                k < order@.len(),
                forall|j: int| 0 <= j < order@.len() ==> (#[trigger] order@[j]) < n,
            decreases blk.arms@.len() - j,
        {
            reach(&mut seen, &mut order, target(blk.arms[j].1, n));
            j += 1;
        }
        reach(&mut seen, &mut order, target(blk.default, n));
        k += 1;
    }
    seen
}

/// `p` as aarch64 code (little-endian words) and each block's first word
/// (`heads[i]` for block `i`; `u32::MAX` for a block no search enters,
/// which has no code), or `None` when it is too large for its branches or
/// names a block it does not have. `check::check_code` reads only the
/// words, and its certificate covers runs from word 0; in the tests,
/// `check_program`'s `validate` checks the code against the program block by block from
/// the heads (JS3). `Asm::finish` proves that each branch the assembler
/// records holds the offset of a label placed inside the code; that every
/// branch in the code lands inside it is the checker's to prove (JS1).
/// Every word is `templates::lowered` for `p` (JS7): a unit of the pattern reaches a
/// field only as a vector constant's word-table offset (`16 + u`) or as
/// `cmp w10`'s newline immediate; `cmp w9` compares class indices.
pub fn encode(p: &Program) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    ensures
        r matches Some((w, f)) ==> w@.len() <= MAX_WORDS && f@.len() == p.blocks@.len(),
        r matches Some((w, f)) ==> forall|pc: int| 0 <= pc < w@.len() ==> super::templates::lowered(#[trigger] w@[pc], *p),
{
    if p.slots as usize > WIDE || p.start as usize >= p.blocks.len() || !edges_in(p) {
        return None;
    }
    let mut a = Asm::new(Ghost(*p));
    let mut heads: Vec<Label> = Vec::new();
    while heads.len() < p.blocks.len()
        invariant
            heads@.len() <= p.blocks@.len(),
            a.ok(),
            a.p@ == *p,
        decreases p.blocks@.len() - heads@.len(),
    {
        let l = a.label();
        heads.push(l);
    }
    let ret = a.label();
    // bti c
    a.emit(0xD503_245F);
    a.b(heads[p.start as usize]);
    a.place(ret);
    // mov x0, x6; ret
    a.emit(0xAA06_03E0);
    a.emit(0xD65F_03C0);
    // A block no search enters has no code, and `u32::MAX` for its head.
    let live = reachable(p);
    let mut firsts: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < p.blocks.len()
        invariant
            i <= p.blocks@.len(),
            heads@.len() == p.blocks@.len(),
            live@.len() == p.blocks@.len(),
            firsts@.len() == i,
            a.ok(),
            a.p@ == *p,
        decreases p.blocks@.len() - i,
    {
        if !live[i] {
            firsts.push(u32::MAX);
            i += 1;
            continue;
        }
        let at = a.len();
        if at > MAX_WORDS {
            return None;
        }
        firsts.push(at as u32);
        block(&mut a, p, i, &heads, ret);
        if a.len() > MAX_WORDS {
            return None;
        }
        i += 1;
    }
    match a.finish() {
        Some(words) => Some((words, firsts)),
        None => None,
    }
}


/// The scan of an unanchored search (`Find::scan`, a block with a run
/// alone): a vector scan when the run has one, then the unit-at-a-time
/// loop from `scalar`, to `step` at a unit that leaves the run and to
/// `end` at the subject's end.
fn scan_run(a: &mut Asm, p: &Program, blk: &Block, scalar: Label, step: Label, end: Label)
    requires
        old(a).ok(),
        old(a).p@ == *p,
    ensures
        kept(*old(a), *final(a)),
{
    // No gate before this scan, as block has: the scan stops only at a unit
    // that can start a match, so its runs are mostly long ones.
    if blk.run.len() > 0 {
        vector_run(a, p, blk, scalar);
    }
    a.place(scalar);
    a.cmp_at_len();
    a.b_cond(Cond::Hs, end);
    a.ldrb(9, 0, 2);
    a.ldrb(9, 5, 9);
    if blk.run.len() > 0 {
        let next = a.label();
        run_dispatch(a, p, blk, next, step);
        a.place(next);
        a.emit(0x9100_0442);
        a.b(scalar);
    }
}

/// `p`'s unanchored search as aarch64 code (JF1): the start scan, then
/// at most `tries` anchored searches of `p`, each from the next position
/// the scan leaves, with the path set back between them. The words, and
/// each block's first word (`u32::MAX` for a block with no code), then the
/// try's end and the try's first word. The code has the
/// [`Entry`](super::Entry) ABI and returns the match's end in x0
/// (`usize::MAX` for none) with path slot 0 the match's start, or, for
/// none, `usize::MAX` (no position matches) or the first position not
/// tried. `find` is `find_of(p)`. Every word is `templates::lowered` for
/// `p` (JS7), as [`encode`]'s are: the driver adds the scan's run and
/// dispatch, the line gate's `cmp w10` with the newline, and words whose
/// fields are a slot, the tries (at most 15) or a branch offset.
pub fn encode_find(p: &Program, find: &super::Find, tries: u32) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    ensures
        r matches Some((w, f)) ==> w@.len() <= MAX_WORDS && f@.len() == p.blocks@.len() + 2,
        r matches Some((w, f)) ==> forall|pc: int| 0 <= pc < w@.len() ==> super::templates::lowered(#[trigger] w@[pc], *p),
{
    if p.slots as usize > WIDE || p.start as usize >= p.blocks.len() || !edges_in(p) || tries == 0 || tries > 15 {
        return None;
    }
    let mut a = Asm::new(Ghost(*p));
    let mut heads: Vec<Label> = Vec::new();
    while heads.len() < p.blocks.len()
        invariant
            heads@.len() <= p.blocks@.len(),
            a.ok(),
            a.p@ == *p,
        decreases p.blocks@.len() - heads@.len(),
    {
        let l = a.label();
        heads.push(l);
    }
    let ret = a.label();
    let scan = a.label();
    let scalar = a.label();
    let step = a.label();
    let end = a.label();
    let tried = a.label();
    let skip = a.label();
    let hit = a.label();
    let miss = a.label();
    let resume = a.label();
    // bti c; movz w13, #tries
    a.emit(0xD503_245F);
    a.movz_w13(tries);
    a.place(scan);
    scan_run(&mut a, p, &find.scan, scalar, step, end);
    a.place(step);
    if find.line {
        looks(&mut a, LOOK_START_LINE, p.newline, skip);
    }
    // try: mov x12, x2; b start
    a.place(tried);
    a.emit(0xAA02_03EC);
    a.b(heads[p.start as usize]);
    if find.line {
        // skip: on to the unit after the next newline, then the scan; at the
        // end, the end's code.
        // cmp x2, x1; b.hs end; ldrb w10, [x0, x2]; add x2, x2, #1;
        // cmp w10, #nl; b.ne skip; b scan
        a.place(skip);
        a.cmp_at_len();
        a.b_cond(Cond::Hs, end);
        a.ldrb(10, 0, 2);
        a.emit(0x9100_0442);
        a.cmp_imm(10, p.newline);
        a.b_cond(Cond::Ne, skip);
        a.b(scan);
    }
    // end: x2 is the length; try there too when a match can end the
    // subject at its start (a branch back to `tried` would be a loop).
    a.place(end);
    if find.at_end {
        a.emit(0xAA02_03EC);
        a.b(heads[p.start as usize]);
    } else {
        a.b(miss);
    }
    let live = reachable(p);
    let mut firsts: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < p.blocks.len()
        invariant
            i <= p.blocks@.len(),
            heads@.len() == p.blocks@.len(),
            live@.len() == p.blocks@.len(),
            firsts@.len() == i,
            a.ok(),
            a.p@ == *p,
        decreases p.blocks@.len() - i,
    {
        if !live[i] {
            firsts.push(u32::MAX);
            i += 1;
            continue;
        }
        let at = a.len();
        if at > MAX_WORDS {
            return None;
        }
        firsts.push(at as u32);
        block(&mut a, p, i, &heads, ret);
        if a.len() > MAX_WORDS {
            return None;
        }
        i += 1;
    }
    // The try's end: x6 is all ones when it found no match.
    let at = a.len();
    if at > MAX_WORDS {
        return None;
    }
    firsts.push(at as u32);
    a.place(ret);
    // cmn x6, #1; b.ne hit
    a.emit(0xB100_04DF);
    a.b_cond(Cond::Ne, hit);
    // str x6, [x4, #8k] for each slot an edge saves
    let mut k: u32 = 0;
    while k < 32
        invariant
            k <= 32,
            a.ok(),
            a.p@ == *p,
        decreases 32 - k,
    {
        if find.resets & (1u32 << k) != 0 {
            a.str_path(6, k);
        }
        k += 1;
    }
    // sub w13, w13, #1; mov x2, x12; cmp x2, x1; b.hs miss; add x2, x2, #1;
    // cbz w13, resume; b scan
    a.emit(0x5100_05AD);
    a.emit(0xAA0C_03E2);
    a.cmp_at_len();
    a.b_cond(Cond::Hs, miss);
    a.emit(0x9100_0442);
    a.cbz_w13(resume);
    a.b(scan);
    // hit: str x12, [x4]; mov x0, x6; ret
    a.place(hit);
    a.str_path(12, 0);
    a.emit(0xAA06_03E0);
    a.emit(0xD65F_03C0);
    // miss: str x6, [x4]; mov x0, x6; ret
    a.place(miss);
    a.str_path(6, 0);
    a.emit(0xAA06_03E0);
    a.emit(0xD65F_03C0);
    // resume: mov x12, x2; str x12, [x4]; mov x0, x6; ret
    a.place(resume);
    a.emit(0xAA02_03EC);
    a.str_path(12, 0);
    a.emit(0xAA06_03E0);
    a.emit(0xD65F_03C0);
    let t = match a.labels.get(tried) {
        Some(Some(t)) => *t,
        _ => return None,
    };
    if t > MAX_WORDS {
        return None;
    }
    firsts.push(t as u32);
    match a.finish() {
        Some(words) => Some((words, firsts)),
        None => None,
    }
}

} // verus!

/// Whether [`block`] puts a gate before block `i`'s run, as the
/// validator's gate mutants need to know without reading the code.
#[cfg(test)]
pub(super) fn gated(p: &Program, i: usize) -> bool {
    let blk = &p.blocks[i];
    i > 0 && !blk.run.is_empty() && vectorized(p, blk)
}
