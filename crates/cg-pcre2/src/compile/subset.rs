//! The programs [`compile`](super::compile) makes of the direct emit's
//! subset ([`cg_pcre2_syntax::subset`]), as specifications: the direct
//! emit's proof (verus/theorems/DE1.md) shows its program is the same.

#[cfg(verus_keep_ghost)]
use crate::options::{UCP, UTF};
#[cfg(verus_keep_ghost)]
use crate::vm::{Bsr, Class, CodeUnit, InPlace, Inst, Newline, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::{codes, regex::CompileError};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{ClassSet, Ir, Node, NodeId, NodeKind, covers, in_range};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{Tok, ir_ascii, ir_items_toks, set_chars, tok_char};
use vstd::prelude::*;

verus! {

/// The longest sequence of items the direct emit takes: well below what
/// the compiler's `u32` instruction and table indices hold.
pub const SEQ_MAX: usize = 0x1_0000;

/// The most code the compiler makes of a sequence shorter than [`SEQ_MAX`]:
/// two instructions for a repeated item, and room for two more.
pub const CODE_MAX: usize = 0x2_0004;

/// The most elements of a pattern of alternatives and groups the grouped
/// direct emit takes: at three instructions an element (an optional
/// capturing group's `(` before its alternatives), its code stays below
/// [`CODE_MAX`].
pub const GSEQ_MAX: usize = 0xaaa0;

/// The instruction one item compiles to on its own, with `nc` classes
/// made before: its character, `.` either way, or the class table's next
/// entry.
pub open spec fn item_inst(t: Tok, nc: int) -> Inst {
    match t {
        Tok::Char(c) => Inst::Char(c),
        Tok::CharI(c, o) => Inst::CharCaseless(c, o),
        Tok::Any => Inst::Any,
        Tok::AnyNl => Inst::AnyNotNewline,
        Tok::Class(_) => Inst::Class(nc as u32),
        _ => Inst::Fail,
    }
}

/// The `RepeatOne` mode of a repeat's greed.
pub open spec fn rep_mode(g: cg_pcre2_syntax::ast::Greed) -> RepeatMode {
    match g {
        cg_pcre2_syntax::ast::Greed::Greedy => RepeatMode::Greedy,
        cg_pcre2_syntax::ast::Greed::Lazy => RepeatMode::Lazy,
        cg_pcre2_syntax::ast::Greed::Possessive => RepeatMode::Possessive,
    }
}

/// The code one piece compiles to, with `nc` classes made before: an
/// item's instruction, or for a repeated item `RepeatOne` and the item's.
pub open spec fn tok_code(t: Tok, nc: int) -> Seq<Inst> {
    match t {
        Tok::Rep(b, min, max, g) => seq![
            Inst::RepeatOne {
                min,
                max: match max {
                    Some(m) => m,
                    None => u32::MAX,
                },
                mode: rep_mode(g),
            },
            item_inst(*b, nc),
        ],
        _ => seq![item_inst(t, nc)],
    }
}

/// The mark a class's view ([`class_view`]) holds or not to say whether
/// the class is upstream's class opcode (`Class::class_op`, #417): a
/// value no character takes, as `cg_pcre2_syntax::subset::not_mark` and
/// `type_mark` are.
pub open spec fn op_mark() -> u32 {
    0xffff_fffd
}

/// The class table entry of a class token's set `ms`: its members, but
/// for `[^c]`'s ([`cg_pcre2_syntax::subset::not_tset`]), which the
/// compiler makes a negated class as any other, so its entry holds
/// [`cg_pcre2_syntax::subset::not_mark`] too, and not [`op_mark`]:
/// upstream compiles it to a negated character (`OP_NOT`), not a class
/// opcode. Opaque: the code proofs carry an entry without reading it, and
/// `lemma_cview_low`, `lemma_cview_dig` and `lemma_cview_not` give it.
#[verifier::opaque]
pub open spec fn cview(ms: ISet<u32>) -> ISet<u32> {
    if cg_pcre2_syntax::subset::not_tset(ms) {
        ms.insert(cg_pcre2_syntax::subset::not_mark()).remove(op_mark())
    } else {
        ms
    }
}

/// The class table entries one item adds: its members ([`cview`]), for a
/// class.
pub open spec fn tok_classes(t: Tok) -> Seq<ISet<u32>> {
    match t {
        Tok::Class(ms) => seq![cview(ms)],
        Tok::Rep(b, _, _, _) => match *b {
            Tok::Class(ms) => seq![cview(ms)],
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// A class set of characters below 256 is its own entry: a negated one
/// holds [`cg_pcre2_syntax::subset::not_mark`] too, a positive one no 256.
pub proof fn lemma_cview_low(set: &ClassSet)
    requires
        cg_pcre2_syntax::subset::low_set(set),
    ensures
        cview(set_chars(set)) == set_chars(set),
        !cg_pcre2_syntax::subset::not_tset(set_chars(set)),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(cview);

    let m = cg_pcre2_syntax::subset::not_mark();
    if covers(set.ranges@, m as int) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], m as int);
    }
    if covers(set.ranges@, 256) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], 256);
    }
    assert(!cg_pcre2_syntax::subset::not_tset(set_chars(set)));
}

/// `\d`'s set is its own entry: it holds no 256.
pub proof fn lemma_cview_dig()
    ensures
        cview(cg_pcre2_syntax::subset::dig_set()) == cg_pcre2_syntax::subset::dig_set(),
        !cg_pcre2_syntax::subset::not_tset(cg_pcre2_syntax::subset::dig_set()),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(cview);

    assert(!cg_pcre2_syntax::subset::dig_set().contains(256u32));
}

/// `[^c]`'s token's entry is its node's set's, every character but `c`,
/// without [`op_mark`].
pub proof fn lemma_cview_not(n: &Node)
    requires
        cg_pcre2_syntax::subset::ir_not(n),
    ensures
        n.kind matches NodeKind::Class(set) && cview(cg_pcre2_syntax::subset::not_set(cg_pcre2_syntax::subset::not_char(n)))
            == set_chars(&*set).remove(op_mark()),
        cg_pcre2_syntax::subset::not_tset(cg_pcre2_syntax::subset::not_set(cg_pcre2_syntax::subset::not_char(n))),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(cview);

    cg_pcre2_syntax::subset::lemma_ir_not(n);
    let set = n.kind->Class_0;
    let c = cg_pcre2_syntax::subset::not_char(n);
    let ns = cg_pcre2_syntax::subset::not_set(c);
    let m = cg_pcre2_syntax::subset::not_mark();
    cg_pcre2_syntax::subset::lemma_cls_char(c);
    assert(ns.contains(256u32) && !ns.contains(m));
    assert forall|x: u32| #[trigger] cview(ns).contains(x) == set_chars(&*set).remove(op_mark()).contains(x) by {
        if covers(set.ranges@, x as int) {
            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], x as int);
            assert(k == 0);
        } else {
            assert(!in_range(set.ranges@[0], x as int));
        }
    }
    assert(cview(ns) =~= set_chars(&*set).remove(op_mark()));
}

/// Item `i` of `ts` is a literal character.
pub open spec fn lit_at(ts: Seq<Tok>, i: int) -> bool {
    0 <= i < ts.len() && ts[i] is Char
}

/// How many literal characters `ts` has from `i` on, up to its first
/// other item.
pub open spec fn run_len(ts: Seq<Tok>, i: int) -> int
    decreases ts.len() - i,
{
    if lit_at(ts, i) {
        1 + run_len(ts, i + 1)
    } else {
        0
    }
}

/// Item `i` of `ts` starts a run of two or more literal characters, which
/// compiles to one `Literal`.
pub open spec fn long_at(ts: Seq<Tok>, i: int) -> bool {
    run_len(ts, i) >= 2 && i + run_len(ts, i) <= ts.len()
}

/// Where the piece of `ts` after the one at `i` starts: past a run of two
/// or more literal characters, else at the next item.
pub open spec fn seg_next(ts: Seq<Tok>, i: int) -> int {
    if long_at(ts, i) {
        i + run_len(ts, i)
    } else {
        i + 1
    }
}

/// The characters of the literal items of `ts` from `s` to `e`.
pub open spec fn kind_chars(ts: Seq<Tok>, s: int, e: int) -> Seq<u32> {
    Seq::new((e - s) as nat, |k: int| tok_char(ts[s + k]))
}

/// The code of the items of `ts` from `i` on, with `nl` literals and `nc`
/// classes made before: each run of two or more literal characters one
/// `Literal`, the literal table's next entry; every other item its own
/// instruction ([`item_inst`]).
pub open spec fn seq_code(ts: Seq<Tok>, i: int, nl: int, nc: int) -> Seq<Inst>
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() {
        if long_at(ts, i) {
            seq![Inst::Literal(nl as u32)] + seq_code(ts, seg_next(ts, i), nl + 1, nc)
        } else {
            tok_code(ts[i], nc) + seq_code(ts, seg_next(ts, i), nl, nc + tok_classes(ts[i]).len())
        }
    } else {
        Seq::empty()
    }
}

/// The literal table entries the items of `ts` from `i` on add: the
/// characters of each run of two or more literal characters.
pub open spec fn seq_lits(ts: Seq<Tok>, i: int) -> Seq<Seq<u32>>
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() {
        if long_at(ts, i) {
            seq![kind_chars(ts, i, seg_next(ts, i))] + seq_lits(ts, seg_next(ts, i))
        } else {
            seq_lits(ts, seg_next(ts, i))
        }
    } else {
        Seq::empty()
    }
}

/// The class table entries the items of `ts` from `i` on add: the
/// members of each class.
pub open spec fn seq_classes(ts: Seq<Tok>, i: int) -> Seq<ISet<u32>>
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() {
        if long_at(ts, i) {
            seq_classes(ts, seg_next(ts, i))
        } else {
            tok_classes(ts[i]) + seq_classes(ts, seg_next(ts, i))
        }
    } else {
        Seq::empty()
    }
}

/// The code of a sequence of items: its pieces' ([`seq_code`]), then
/// `Match`.
pub open spec fn seq_prog(ts: Seq<Tok>) -> Seq<Inst> {
    seq_code(ts, 0, 0, 0).push(Inst::Match)
}

/// The values of the code units of each of `ls`.
pub open spec fn values_of<U: CodeUnit>(ls: Seq<Vec<U>>) -> Seq<Seq<u32>> {
    Seq::new(ls.len(), |j: int| unit_values(ls[j]@))
}

/// The values of each of `p`'s literals' code units.
pub open spec fn lit_values<U: CodeUnit>(p: &Program<U>) -> Seq<Seq<u32>> {
    values_of(p.literals@)
}

/// The characters a VM class of its bitmap alone holds: the bitmap's, or
/// for a negated class every other; and for a class tested in place in a
/// repeat's minimum, the type mark (`cg_pcre2_syntax::subset::type_mark`),
/// as `\d`'s token holds it. [`op_mark`] stands for `Class::class_op`
/// (#417): a negated class holds it when it is a class opcode, so a
/// `[^c]`, upstream's `OP_NOT`, does not; a positive one when it differs
/// from being tested in place nowhere, so a sequence's positive classes
/// (a class opcode just when tested in place nowhere) never do. A class
/// token's set holds it just as its class does ([`cview`]).
pub open spec fn class_view(c: Class) -> ISet<u32> {
    ISet::new(
        |ch: u32| if ch == op_mark() {
            c.class_op != (!c.negated && c.in_place == InPlace::Never)
        } else {
            (bit_set(c.bits, ch) != c.negated) || (ch == cg_pcre2_syntax::subset::type_mark() && c.in_place == InPlace::Minimum)
        },
    )
}

/// How a class of a sequence's characters `s` tests in place: always for
/// a case pair's ([`cg_pcre2_syntax::subset::pair_set`]), which upstream
/// compiles to the first character matched caselessly (`OP_CHARI`); in a
/// repeat's minimum for `\d`'s, which holds the type mark but not 256 (a
/// negated class holds both), upstream's `OP_DIGIT`; never for any other.
pub open spec fn in_place_of(s: ISet<u32>) -> InPlace {
    if cg_pcre2_syntax::subset::pair_set(s) {
        InPlace::Always
    } else if s.contains(cg_pcre2_syntax::subset::type_mark()) && !s.contains(256u32) {
        InPlace::Minimum
    } else {
        InPlace::Never
    }
}

/// The characters the class node `n` of `set` stands for to the program:
/// `\d`'s token's for `\d`'s node, else its set's.
pub open spec fn cls_view(n: Node, set: &ClassSet) -> ISet<u32> {
    if cg_pcre2_syntax::subset::ir_dig(&n) {
        cg_pcre2_syntax::subset::dig_set()
    } else {
        set_chars(set)
    }
}

/// A VM class that is its bitmap alone, positive or negated: no ranges
/// above it, no property tests, and a test in place just for a case
/// pair's characters ([`in_place_of`]).
pub open spec fn plain_class(c: Class) -> bool {
    &&& c.ranges@.len() == 0
    &&& c.props@.len() == 0
    &&& c.in_place == in_place_of(class_view(c))
}

/// The characters each of `cs`'s bitmaps holds.
pub open spec fn class_sets(cs: Seq<Class>) -> Seq<ISet<u32>> {
    Seq::new(cs.len(), |j: int| class_view(cs[j]))
}

/// The characters each of `p`'s classes holds.
pub open spec fn class_values<U>(p: &Program<U>) -> Seq<ISet<u32>> {
    class_sets(p.classes@)
}

/// Every class of `p` is its bitmap alone ([`plain_class`]).
pub open spec fn plain_classes<U>(p: &Program<U>) -> bool {
    forall|j: int| 0 <= j < p.classes@.len() ==> plain_class(#[trigger] p.classes@[j])
}

/// An item of a sequence as a [`Tok`]: an ASCII character, `.` either
/// way, or a class.
pub open spec fn tok_item(t: Tok) -> bool {
    (t matches Tok::Char(c) && c < 0x80) || (t matches Tok::CharI(c, o) && c < 0x80 && o < 0x80) || t is Any || t is AnyNl || t is Class
}

/// Every item of `ts` is an item of a sequence ([`tok_item`]).
pub open spec fn all_items(ts: Seq<Tok>) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> tok_item(#[trigger] ts[k])
}

/// The run of literal characters from `i` on is `run_len` long: each
/// item before its end is a literal, and the end is the last item or not
/// a literal.
pub proof fn lemma_run_len(ts: Seq<Tok>, i: int)
    requires
        0 <= i <= ts.len(),
    ensures
        0 <= run_len(ts, i) <= ts.len() - i,
        forall|k: int| i <= k < i + run_len(ts, i) ==> lit_at(ts, k),
        i + run_len(ts, i) == ts.len() || !lit_at(ts, i + run_len(ts, i)),
    decreases ts.len() - i,
{
    if lit_at(ts, i) {
        lemma_run_len(ts, i + 1);
    }
}

/// A run of literal characters from `s` to `e`, with no literal at `e`,
/// is `e - s` long.
pub proof fn lemma_run_len_exact(ts: Seq<Tok>, s: int, e: int)
    requires
        0 <= s <= e <= ts.len(),
        forall|k: int| s <= k < e ==> lit_at(ts, k),
        e == ts.len() || !lit_at(ts, e),
    ensures
        run_len(ts, s) == e - s,
    decreases e - s,
{
    if s < e {
        lemma_run_len_exact(ts, s + 1, e);
    }
}

/// The next piece of `ts` starts after `i`, at most at the end.
pub proof fn lemma_seg_next(ts: Seq<Tok>, i: int)
    requires
        0 <= i < ts.len(),
    ensures
        i < seg_next(ts, i) <= ts.len(),
        long_at(ts, i) ==> forall|k: int| i <= k < seg_next(ts, i) ==> lit_at(ts, k),
        long_at(ts, i) ==> seg_next(ts, i) == ts.len() || !lit_at(ts, seg_next(ts, i)),
        !long_at(ts, i) ==> !lit_at(ts, i) || i + 1 == ts.len() || !lit_at(ts, i + 1),
{
    lemma_run_len(ts, i);
    if !long_at(ts, i) && lit_at(ts, i) && i + 1 < ts.len() {
        lemma_run_len(ts, i + 1);
    }
}

/// The code, literals and classes of the items from `i` on are no more
/// than the items, every literal holds two characters or more, and each
/// instruction is an item's, a `Literal` that names one of the literals,
/// or a `Class` that names one of the classes.
pub proof fn lemma_seq_code(ts: Seq<Tok>, i: int, nl: int, nc: int)
    requires
        0 <= i <= ts.len(),
        0 <= nl,
        0 <= nc,
        nl + ts.len() - i <= u32::MAX,
        nc + ts.len() - i <= u32::MAX,
        all_items(ts),
    ensures
        seq_code(ts, i, nl, nc).len() <= ts.len() - i,
        seq_lits(ts, i).len() <= ts.len() - i,
        seq_classes(ts, i).len() <= ts.len() - i,
        forall|t: int| 0 <= t < seq_lits(ts, i).len() ==> (#[trigger] seq_lits(ts, i)[t]).len() >= 2,
        forall|pc: int| 0 <= pc < seq_code(ts, i, nl, nc).len() ==> {
            let inst = #[trigger] seq_code(ts, i, nl, nc)[pc];
            ||| (inst matches Inst::Char(c) && c < 0x80)
            ||| (inst matches Inst::CharCaseless(c, o) && c < 0x80 && o < 0x80)
            ||| inst is Any
            ||| inst is AnyNotNewline
            ||| (inst matches Inst::Literal(j) && nl <= j < nl + seq_lits(ts, i).len())
            ||| (inst matches Inst::Class(j) && nc <= j < nc + seq_classes(ts, i).len())
        },
    decreases ts.len() - i,
{
    if i < ts.len() {
        lemma_seg_next(ts, i);
        let n = seg_next(ts, i);
        let code = seq_code(ts, i, nl, nc);
        let lits = seq_lits(ts, i);
        let cls = seq_classes(ts, i);
        assert(tok_item(ts[i]));
        if long_at(ts, i) {
            lemma_seq_code(ts, n, nl + 1, nc);
            assert(lits =~= seq![kind_chars(ts, i, n)] + seq_lits(ts, n));
            assert forall|t: int| 0 <= t < lits.len() implies (#[trigger] lits[t]).len() >= 2 by {
                if t > 0 {
                    assert(lits[t] == seq_lits(ts, n)[t - 1]);
                }
            }
            assert forall|pc: int| 0 <= pc < code.len() implies {
                let inst = #[trigger] code[pc];
                ||| (inst matches Inst::Char(c) && c < 0x80)
                ||| (inst matches Inst::CharCaseless(c, o) && c < 0x80 && o < 0x80)
                ||| inst is Any
                ||| inst is AnyNotNewline
                ||| (inst matches Inst::Literal(j) && nl <= j < nl + lits.len())
                ||| (inst matches Inst::Class(j) && nc <= j < nc + cls.len())
            } by {
                if pc > 0 {
                    assert(code[pc] == seq_code(ts, n, nl + 1, nc)[pc - 1]);
                }
            }
        } else {
            let d = tok_classes(ts[i]).len() as int;
            assert(tok_code(ts[i], nc) == seq![item_inst(ts[i], nc)]);
            lemma_seq_code(ts, n, nl, nc + d);
            assert(lits == seq_lits(ts, n));
            assert(cls == tok_classes(ts[i]) + seq_classes(ts, n));
            assert forall|pc: int| 0 <= pc < code.len() implies {
                let inst = #[trigger] code[pc];
                ||| (inst matches Inst::Char(c) && c < 0x80)
                ||| (inst matches Inst::CharCaseless(c, o) && c < 0x80 && o < 0x80)
                ||| inst is Any
                ||| inst is AnyNotNewline
                ||| (inst matches Inst::Literal(j) && nl <= j < nl + lits.len())
                ||| (inst matches Inst::Class(j) && nc <= j < nc + cls.len())
            } by {
                if pc > 0 {
                    assert(code[pc] == seq_code(ts, n, nl, nc + d)[pc - 1]);
                }
            }
        }
    }
}

/// The characters of the items of `ts` from `s` to `e`, one by one.
pub proof fn lemma_kind_chars(ts: Seq<Tok>, s: int, e: int)
    requires
        0 <= s <= e <= ts.len(),
    ensures
        kind_chars(ts, s, e).len() == e - s,
        forall|k: int| 0 <= k < e - s ==> #[trigger] kind_chars(ts, s, e)[k] == tok_char(ts[s + k]),
{
}

/// A VM class of a [`low_class`] of a set, tested in place as its
/// characters say ([`in_place_of`]) and a class opcode just when tested
/// in place nowhere and not `[^c]` (`not`), is its bitmap alone, and
/// holds the set's characters, without [`op_mark`] for `[^c]`.
pub proof fn lemma_low_class_view(c: Class, set: &ClassSet, not: bool)
    requires
        low_class(c, set),
        low_set(set),
        c.in_place == in_place_of(set_chars(set)),
        c.class_op == (c.in_place == InPlace::Never && !not),
        not ==> set.negated,
    ensures
        plain_class(c),
        class_view(c) == (if not {
            set_chars(set).remove(op_mark())
        } else {
            set_chars(set)
        }),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(low_class);
    // Its characters are no `\d`'s, so it is tested in place in no
    // repeat's minimum.
    cg_pcre2_syntax::subset::lemma_low_not_dig(set);
    assert(c.in_place != InPlace::Minimum);
    // A negated class holds 256, which no case pair does: it is tested in
    // place nowhere.
    if set.negated {
        assert(set_chars(set).contains(256u32)) by {
            if covers(set.ranges@, 256) {
                let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], 256);
                assert(set.ranges@[k].1 < 256);
            }
        }
        if cg_pcre2_syntax::subset::pair_set(set_chars(set)) {
            let a = choose|a: u32| cg_pcre2_syntax::subset::letter(a) && !cg_pcre2_syntax::subset::odd_case(a)
                && #[trigger] cg_pcre2_syntax::subset::pair_of(a) == set_chars(set);
            assert(cg_pcre2_syntax::subset::pair_of(a).contains(256u32));
        }
        assert(c.in_place == InPlace::Never);
    }
    let want = if not {
        set_chars(set).remove(op_mark())
    } else {
        set_chars(set)
    };
    assert forall|ch: u32| #[trigger] class_view(c).contains(ch) == want.contains(ch) by {
        if covers(set.ranges@, ch as int) {
            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], ch as int);
            assert(set.ranges@[k].1 < 256);
        }
    }
    assert(class_view(c) =~= want);
}

/// `\d`'s token's characters test in place in a repeat's minimum: they
/// hold the type mark, not 256, and are no case pair's.
pub proof fn lemma_dig_in_place()
    ensures
        in_place_of(cg_pcre2_syntax::subset::dig_set()) == InPlace::Minimum,
{
    broadcast use vstd::iset::lemma_iset_new;

    let d = cg_pcre2_syntax::subset::dig_set();
    assert(d.contains(cg_pcre2_syntax::subset::type_mark()));
    assert(!d.contains(256u32));
    assert(!cg_pcre2_syntax::subset::pair_set(d)) by {
        if cg_pcre2_syntax::subset::pair_set(d) {
            let a = choose|a: u32| cg_pcre2_syntax::subset::letter(a) && !cg_pcre2_syntax::subset::odd_case(a) && #[trigger] cg_pcre2_syntax::subset::pair_of(
                a,
            ) == d;
            assert(cg_pcre2_syntax::subset::pair_of(a).contains(a));
        }
    }
}

/// A VM class of `\d`'s set, tested in place in a repeat's minimum, is
/// its bitmap alone and holds `\d`'s token's characters.
pub proof fn lemma_dig_class_view(c: Class, set: &ClassSet)
    requires
        low_class(c, set),
        cg_pcre2_syntax::subset::dig_ranges(set),
        c.in_place == InPlace::Minimum,
        !c.class_op,
    ensures
        plain_class(c),
        class_view(c) == cg_pcre2_syntax::subset::dig_set(),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(low_class);
    cg_pcre2_syntax::subset::lemma_dig_ranges(set);
    lemma_dig_in_place();
    let d = cg_pcre2_syntax::subset::dig_set();
    assert forall|ch: u32| #[trigger] class_view(c).contains(ch) == d.contains(ch) by {
        if covers(set.ranges@, ch as int) {
            let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] in_range(set.ranges@[k], ch as int);
            assert(set.ranges@[k] == (0x30u32, 0x39u32));
        }
        if 0x30 <= ch <= 0x39 {
            assert(in_range(set.ranges@[0], ch as int));
        }
    }
    assert(class_view(c) =~= d);
}

/// Two VM classes that are their bitmaps alone and hold the same
/// characters are the same, field by field.
pub proof fn lemma_class_view_eq(a: Class, b: Class)
    requires
        plain_class(a),
        plain_class(b),
        class_view(a) == class_view(b),
    ensures
        same_class(a, b),
{
    broadcast use vstd::iset::lemma_iset_new;

    // A negated class holds the characters from 256 up, a positive one none.
    assert(a.negated == b.negated) by {
        assert(class_view(a).contains(256u32) == a.negated);
        assert(class_view(b).contains(256u32) == b.negated);
    }
    assert forall|c: u32| c < 256 implies (#[trigger] bit_set(a.bits, c) <==> bit_set(b.bits, c)) by {
        assert(class_view(a).contains(c) == (bit_set(a.bits, c) != a.negated));
        assert(class_view(b).contains(c) == (bit_set(b.bits, c) != b.negated));
        assert(class_view(a).contains(c) == class_view(b).contains(c));
    }
    lemma_bits_eq(a.bits, b.bits);
    assert(a.ranges@ =~= b.ranges@);
    assert(a.props@ =~= b.props@);
    // A class opcode just as its view holds `op_mark` against its negation
    // and test in place, which the view gives.
    assert(a.in_place == b.in_place);
    assert(class_view(a).contains(op_mark()) == (a.class_op != (!a.negated && a.in_place == InPlace::Never)));
    assert(class_view(b).contains(op_mark()) == (b.class_op != (!b.negated && b.in_place == InPlace::Never)));
}

/// `a` and `b` are the same VM class by value: the bitmap, the ranges and
/// property tests by view, the negation, the test in place and the class
/// opcode flag.
pub open spec fn same_class(a: Class, b: Class) -> bool {
    &&& a.bits == b.bits
    &&& a.ranges@ == b.ranges@
    &&& a.props@ == b.props@
    &&& a.negated == b.negated
    &&& a.in_place == b.in_place
    &&& a.class_op == b.class_op
}

/// Bit `c` of a class bitmap: bit `c & 7` of byte `c >> 3`, for `c`
/// below 256 (`Class::has_bit`).
pub open spec fn bit_set(bits: [u8; 32], c: u32) -> bool {
    c < 256 && bits[(c >> 3) as int] & (1u8 << (c & 7)) != 0
}

/// A class set of characters below 256 only, ranges in order, with no
/// property test: [`compile`](super::compile) makes it a bitmap alone.
pub open spec fn low_set(set: &ClassSet) -> bool {
    cg_pcre2_syntax::subset::low_set(set)
}

/// `c` is the VM class of the [`low_set`] `set`: its bitmap holds exactly
/// the set's ranges, with no ranges above it, no property tests, and the
/// set's negation.
#[verifier::opaque]
pub open spec fn low_class(c: Class, set: &ClassSet) -> bool {
    &&& c.ranges@.len() == 0
    &&& c.props@.len() == 0
    &&& c.negated == set.negated
    &&& forall|ch: u32| ch < 256 ==> (#[trigger] bit_set(c.bits, ch) <==> covers(set.ranges@, ch as int))
}

/// A [`low_class`] stays one with its in-place test and class opcode
/// flag changed.
pub proof fn lemma_low_class_never(c: Class, d: Class, set: &ClassSet)
    requires
        low_class(c, set),
        d == (Class { in_place: d.in_place, class_op: d.class_op, ..c }),
    ensures
        low_class(d, set),
{
    reveal(low_class);
}

/// The two characters of a two-character class item
/// ([`cg_pcre2_syntax::subset::pair_shape`]) under the default tables
/// (`analysis::study::case_pair`): case partners, which are no
/// `odd_case` letters, are the first and its flip, the first with no
/// caseless set and no Turkish `I`; any other two are no case pair, the
/// first's flip not the second, or the first itself.
pub proof fn lemma_pair_flip(c: u32, d2: u32, t: Seq<u8>)
    requires
        t == crate::tables::default_block(),
        cg_pcre2_syntax::subset::cls_char(c),
        cg_pcre2_syntax::subset::cls_char(d2),
        cg_pcre2_syntax::subset::case_partners(c, d2) ==> !cg_pcre2_syntax::subset::odd_case(c),
    ensures
        c <= 127,
        t[crate::tables::FCC_OFFSET + c] as u32 == cg_pcre2_syntax::subset::ascii_flip(c),
        !cg_pcre2_syntax::subset::case_partners(c, d2) ==> (d2 != t[crate::tables::FCC_OFFSET + c] as u32 || c
            == t[crate::tables::FCC_OFFSET + c] as u32),
        cg_pcre2_syntax::subset::case_partners(c, d2) ==> {
            &&& cg_pcre2_unicode::case::spec_caseless_set(c) is None
            &&& c != 0x69 && c != 0x49
            &&& d2 == t[crate::tables::FCC_OFFSET + c] as u32
            &&& c != t[crate::tables::FCC_OFFSET + c] as u32
        },
{
    let j = crate::tables::FCC_OFFSET + c;
    assert(t[j] == crate::tables::c_flip(c as int) as u8);
    cg_pcre2_unicode::case::lemma_ascii_case(c);
}

/// `c` is in one of the first `k` ranges of `s`.
pub open spec fn covers_upto(s: Seq<(u32, u32)>, k: int, c: int) -> bool {
    exists|i: int| 0 <= i < k && #[trigger] in_range(s[i], c)
}

/// One more range covers what it covers besides.
pub proof fn lemma_covers_upto_step(s: Seq<(u32, u32)>, k: int, c: int)
    requires
        0 <= k < s.len(),
    ensures
        covers_upto(s, k + 1, c) <==> covers_upto(s, k, c) || in_range(s[k], c),
{
    if covers_upto(s, k + 1, c) && !in_range(s[k], c) {
        let i = choose|i: int| 0 <= i < k + 1 && #[trigger] in_range(s[i], c);
        assert(i < k);
    }
    if in_range(s[k], c) {
        assert(0 <= k < k + 1 && in_range(s[k], c));
    }
}

/// All of a list's ranges cover what it covers.
pub proof fn lemma_covers_upto_all(s: Seq<(u32, u32)>, c: int)
    ensures
        covers_upto(s, s.len() as int, c) <==> covers(s, c),
{
}

/// A byte with bits `from..=7 - sh` set besides (`0xff << from` and
/// `0xff >> sh`): bit `j` is set exactly when it was, or `j` is in that
/// range.
pub proof fn lemma_mask_bit(x: u8, from: u32, sh: u32, j: u32)
    requires
        sh < 8,
        from + sh <= 7,
        j < 8,
    ensures
        ((x | ((0xffu8 << from) & (0xffu8 >> sh))) & (1u8 << j) != 0u8) == ((x & (1u8 << j)) != 0u8 || (from <= j
            && j + sh <= 7)),
{
    assert(((x | ((0xffu8 << from) & (0xffu8 >> sh))) & (1u8 << j) != 0u8) == ((x & (1u8 << j)) != 0u8 || (from <= j
        && j + sh <= 7u32))) by (bit_vector)
        requires
            sh < 8u32,
            from + sh <= 7u32,
            j < 8u32;
}

/// Two class bitmaps with the same bits are the same.
pub proof fn lemma_bits_eq(a: [u8; 32], b: [u8; 32])
    requires
        forall|c: u32| c < 256 ==> (#[trigger] bit_set(a, c) <==> bit_set(b, c)),
    ensures
        a == b,
{
    broadcast use vstd::array::group_array_axioms;
    assert forall|i: int| 0 <= i < 32 implies a[i] == b[i] by {
        let x = a[i];
        let y = b[i];
        let ii = i as u32;
        assert forall|j: u32| j < 8 implies ((x & (1u8 << j)) != 0u8 <==> (y & (1u8 << j)) != 0u8) by {
            let c = (ii << 3u32) | j;
            assert(c >> 3u32 == ii && c & 7u32 == j && c < 256u32) by (bit_vector)
                requires
                    c == (ii << 3u32) | j,
                    ii < 32u32,
                    j < 8u32;
            assert(bit_set(a, c) <==> bit_set(b, c));
        }
        let t = |j: u32| ((x & (1u8 << j)) != 0u8 <==> (y & (1u8 << j)) != 0u8);
        assert(t(0) && t(1) && t(2) && t(3) && t(4) && t(5) && t(6) && t(7));
        assert(x == y) by (bit_vector)
            requires
                (x & (1u8 << 0u32)) != 0u8 <==> (y & (1u8 << 0u32)) != 0u8,
                (x & (1u8 << 1u32)) != 0u8 <==> (y & (1u8 << 1u32)) != 0u8,
                (x & (1u8 << 2u32)) != 0u8 <==> (y & (1u8 << 2u32)) != 0u8,
                (x & (1u8 << 3u32)) != 0u8 <==> (y & (1u8 << 3u32)) != 0u8,
                (x & (1u8 << 4u32)) != 0u8 <==> (y & (1u8 << 4u32)) != 0u8,
                (x & (1u8 << 5u32)) != 0u8 <==> (y & (1u8 << 5u32)) != 0u8,
                (x & (1u8 << 6u32)) != 0u8 <==> (y & (1u8 << 6u32)) != 0u8,
                (x & (1u8 << 7u32)) != 0u8 <==> (y & (1u8 << 7u32)) != 0u8;
    }
    assert(a =~= b);
}

/// The values of a literal's code units.
pub open spec fn unit_values<U: CodeUnit>(units: Seq<U>) -> Seq<u32> {
    units.map_values(|u: U| u.spec_value())
}

/// `p` has no registers and no side tables but its literals, classes
/// and names.
pub open spec fn bare<U>(p: &Program<U>) -> bool {
    &&& p.regs == 0
    &&& p.lists@.len() == 0
    &&& p.sets@.len() == 0
    &&& p.verb_names@.len() == 0
    &&& p.callouts@.len() == 0
}

/// The `\R` convention for a `PCRE2_BSR_*` value, as the compilers read it.
pub open spec fn bsr_of(bsr: u32) -> Bsr {
    if bsr == 2 {
        Bsr::AnyCrLf
    } else {
        Bsr::Unicode
    }
}

/// `p`'s settings, which `compile` copies from the IR.
pub open spec fn settings_from<U>(p: &Program<U>, ir: &Ir) -> bool {
    &&& p.captures == ir.captures
    &&& p.names@.len() == ir.names.spec_entries().len()
    &&& p.utf == (ir.options.compile & UTF != 0)
    &&& p.ucp == (ir.options.compile & UCP != 0)
    &&& p.newline as u32 == ir.newline
    &&& p.bsr == bsr_of(ir.bsr)
    &&& p.compile_options == ir.options.compile
    &&& p.extra_options == ir.options.extra
}

/// Node `node` of `ir` is a `Concat` whose items from `start` to `end`
/// are ASCII literal characters: a `LiteralRun` task of a
/// sequence.
pub open spec fn lit_task(ir: &Ir, node: NodeId, start: usize, end: usize) -> bool {
    &&& node.spec_index() < ir.nodes@.len()
    &&& ir.nodes@[node.spec_index() as int].kind matches NodeKind::Concat(items)
    &&& start < end <= items@.len()
    &&& forall|k: int| start <= k < end ==> (#[trigger] items@[k]).spec_index() < ir.nodes@.len()
        && ir_ascii(&ir.nodes@[items@[k].spec_index() as int].kind)
        && cg_pcre2_syntax::subset::cased_lit(&ir.nodes@[items@[k].spec_index() as int])
}

/// The characters of the `Concat` node `node`'s items from `start` to
/// `end`.
pub open spec fn task_chars(ir: &Ir, node: NodeId, start: usize, end: usize) -> Seq<u32> {
    match &ir.nodes@[node.spec_index() as int].kind {
        NodeKind::Concat(items) => kind_chars(
            Seq::new(items@.len(), |j: int| cg_pcre2_syntax::subset::node_tok(ir, items@[j].spec_index() as int)),
            start as int,
            end as int,
        ),
        _ => Seq::empty(),
    }
}

/// Every field of `q` but its code, literal table and class table is
/// `p`'s.
pub open spec fn same_but_tables<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& q.captures == p.captures
    &&& q.regs == p.regs
    &&& q.names@ == p.names@
    &&& q.lists@ == p.lists@
    &&& q.sets@ == p.sets@
    &&& q.verb_names@ == p.verb_names@
    &&& q.callouts@ == p.callouts@
    &&& q.utf == p.utf
    &&& q.ucp == p.ucp
    &&& q.newline == p.newline
    &&& q.bsr == p.bsr
    &&& q.compile_options == p.compile_options
    &&& q.extra_options == p.extra_options
    &&& q.tables@ == p.tables@
}

/// Every field of `q` but its code and literal table is `p`'s.
pub open spec fn same_but_code<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& q.captures == p.captures
    &&& q.regs == p.regs
    &&& q.names@ == p.names@
    &&& q.classes@ == p.classes@
    &&& q.lists@ == p.lists@
    &&& q.sets@ == p.sets@
    &&& q.verb_names@ == p.verb_names@
    &&& q.callouts@ == p.callouts@
    &&& q.utf == p.utf
    &&& q.ucp == p.ucp
    &&& q.newline == p.newline
    &&& q.bsr == p.bsr
    &&& q.compile_options == p.compile_options
    &&& q.extra_options == p.extra_options
    &&& q.tables@ == p.tables@
}

/// Every field of `q` but its group names is `p`'s.
pub open spec fn same_but_names<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& q.insts@ == p.insts@
    &&& q.literals@ == p.literals@
    &&& q.captures == p.captures
    &&& q.regs == p.regs
    &&& q.classes@ == p.classes@
    &&& q.lists@ == p.lists@
    &&& q.sets@ == p.sets@
    &&& q.verb_names@ == p.verb_names@
    &&& q.callouts@ == p.callouts@
    &&& q.utf == p.utf
    &&& q.ucp == p.ucp
    &&& q.newline == p.newline
    &&& q.bsr == p.bsr
    &&& q.compile_options == p.compile_options
    &&& q.extra_options == p.extra_options
    &&& q.tables@ == p.tables@
}

/// `r` failed, if it did, only for want of memory.
pub open spec fn heap_err<T>(r: Result<T, CompileError>) -> bool {
    r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
}

/// `p` and `q` are the same program: every field, the code, each literal
/// by value and each class field by field ([`same_class`]). (A `Vec`'s
/// capacity is not part of a program.)
pub open spec fn same_program<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& same_but_tables(p, q)
    &&& p.classes@.len() == q.classes@.len()
    &&& forall|i: int| 0 <= i < p.classes@.len() ==> same_class(#[trigger] p.classes@[i], q.classes@[i])
    &&& p.insts@ == q.insts@
    &&& p.literals@.len() == q.literals@.len()
    &&& forall|i: int| 0 <= i < p.literals@.len() ==> (#[trigger] p.literals@[i])@ == q.literals@[i]@
}

} // verus!

verus! {

/// A piece of a sequence as a [`Tok`]: an item ([`tok_item`]), or an
/// item repeated by `*`, `+` or `?`.
pub open spec fn tok_piece(t: Tok) -> bool {
    ||| tok_item(t)
    ||| (t matches Tok::Rep(b, min, max, _) && tok_item(*b) && cg_pcre2_syntax::subset::rep_counts(min, max))
}

/// Every piece of `ts` is a piece of a sequence ([`tok_piece`]).
pub open spec fn all_pieces(ts: Seq<Tok>) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> tok_piece(#[trigger] ts[k])
}

/// An instruction of a sequence's code: an item's, a `Literal` or `Class`
/// of the tables in range, or a `RepeatOne` of `*`, `+` or `?`.
pub open spec fn piece_inst(inst: Inst, nl: int, l: int, nc: int, c: int) -> bool {
    ||| (inst matches Inst::Char(ch) && ch < 0x80)
    ||| (inst matches Inst::CharCaseless(ch, o) && ch < 0x80 && o < 0x80)
    ||| inst is Any
    ||| inst is AnyNotNewline
    ||| (inst matches Inst::Literal(j) && nl <= j < nl + l)
    ||| (inst matches Inst::Class(j) && nc <= j < nc + c)
    ||| (inst matches Inst::RepeatOne { min, max, .. } && (min == 0 || min == 1) && (max == 1 || max == u32::MAX))
}

/// The code of the pieces from `i` on: at most two instructions a piece,
/// each a [`piece_inst`], a `RepeatOne` followed by an item's.
pub proof fn lemma_pseq_code(ts: Seq<Tok>, i: int, nl: int, nc: int)
    requires
        0 <= i <= ts.len(),
        0 <= nl,
        0 <= nc,
        nl + ts.len() - i <= u32::MAX,
        nc + ts.len() - i <= u32::MAX,
        all_pieces(ts),
    ensures
        seq_code(ts, i, nl, nc).len() <= 2 * (ts.len() - i),
        seq_lits(ts, i).len() <= ts.len() - i,
        seq_classes(ts, i).len() <= ts.len() - i,
        forall|t: int| 0 <= t < seq_lits(ts, i).len() ==> (#[trigger] seq_lits(ts, i)[t]).len() >= 2,
        forall|pc: int| 0 <= pc < seq_code(ts, i, nl, nc).len() ==> piece_inst(
            #[trigger] seq_code(ts, i, nl, nc)[pc],
            nl,
            seq_lits(ts, i).len() as int,
            nc,
            seq_classes(ts, i).len() as int,
        ),
        forall|pc: int| 0 <= pc < seq_code(ts, i, nl, nc).len() && (#[trigger] seq_code(ts, i, nl, nc)[pc]) is RepeatOne
            ==> pc + 1 < seq_code(ts, i, nl, nc).len() && (seq_code(ts, i, nl, nc)[pc + 1] is Char || seq_code(ts, i, nl, nc)[pc + 1] is CharCaseless || seq_code(ts, i, nl, nc)[pc
            + 1] is Any || seq_code(ts, i, nl, nc)[pc + 1] is AnyNotNewline || seq_code(ts, i, nl, nc)[pc + 1] is Class),
    decreases ts.len() - i,
{
    if i < ts.len() {
        lemma_seg_next(ts, i);
        let n = seg_next(ts, i);
        let code = seq_code(ts, i, nl, nc);
        let lits = seq_lits(ts, i);
        let cls = seq_classes(ts, i);
        assert(tok_piece(ts[i]));
        if long_at(ts, i) {
            lemma_pseq_code(ts, n, nl + 1, nc);
            let rest = seq_code(ts, n, nl + 1, nc);
            assert(lits =~= seq![kind_chars(ts, i, n)] + seq_lits(ts, n));
            assert forall|t: int| 0 <= t < lits.len() implies (#[trigger] lits[t]).len() >= 2 by {
                if t > 0 {
                    assert(lits[t] == seq_lits(ts, n)[t - 1]);
                }
            }
            assert forall|pc: int| 0 <= pc < code.len() implies piece_inst(#[trigger] code[pc], nl, lits.len() as int, nc, cls.len() as int) by {
                if pc > 0 {
                    assert(code[pc] == rest[pc - 1]);
                }
            }
            assert forall|pc: int| 0 <= pc < code.len() && (#[trigger] code[pc]) is RepeatOne implies pc + 1 < code.len() && (code[pc + 1] is CharCaseless || code[pc
                + 1] is Char || code[pc + 1] is Any || code[pc + 1] is AnyNotNewline || code[pc + 1] is Class) by {
                assert(code[pc] == rest[pc - 1]);
                assert(code[pc + 1] == rest[pc]);
            }
        } else {
            let d = tok_classes(ts[i]).len() as int;
            lemma_pseq_code(ts, n, nl, nc + d);
            let head = tok_code(ts[i], nc);
            let rest = seq_code(ts, n, nl, nc + d);
            assert(code == head + rest);
            assert(lits == seq_lits(ts, n));
            assert(cls == tok_classes(ts[i]) + seq_classes(ts, n));
            assert forall|pc: int| 0 <= pc < code.len() implies piece_inst(#[trigger] code[pc], nl, lits.len() as int, nc, cls.len() as int) by {
                if pc >= head.len() {
                    assert(code[pc] == rest[pc - head.len()]);
                }
            }
            assert forall|pc: int| 0 <= pc < code.len() && (#[trigger] code[pc]) is RepeatOne implies pc + 1 < code.len() && (code[pc + 1] is CharCaseless || code[pc
                + 1] is Char || code[pc + 1] is Any || code[pc + 1] is AnyNotNewline || code[pc + 1] is Class) by {
                if pc >= head.len() {
                    assert(code[pc] == rest[pc - head.len()]);
                    assert(code[pc + 1] == rest[pc + 1 - head.len()]);
                }
            }
        }
    }
}

} // verus!
