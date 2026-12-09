//! The direct emit's subset as specifications: the patterns it takes, and
//! the AST and IR that the parser and the lowering make of them. cg-pcre2's
//! direct emit (`cg_pcre2::direct`) compiles a pattern straight to the VM
//! program; its proof (verus/theorems/DE1.md) shows that program is the
//! one `compile(lower(parse(p)))` makes. These are the shapes that proof
//! carries between the stages.
//!
//! The subset grows a construct at a time, each with its proof. It is
//! now a sequence of pieces, each an item repeated by `*`, `+` or `?` of
//! any greed or not; an item is a literal character (printable ASCII
//! that is no metacharacter), `.`, or a class of printable ASCII
//! characters (`cls_char`) and ranges of them, positive or negated (`[ab]`, `[a-z0-9]`, `[^abc]`;
//! not one character alone; a positive two case partners, `[aA]`, tested
//! in place, but for `K`, `S` and `I`), under options that keep it one.
//! Under `CASELESS` (outside UCP, with the default tables) a letter
//! matches its other case too, and the pattern has no class. The
//! sequence may follow the option setting `(?i)`, which sets `CASELESS`
//! for it.

#[cfg(verus_keep_ghost)]
use crate::ast;
#[cfg(verus_keep_ghost)]
use crate::ir;
#[cfg(verus_keep_ghost)]
use crate::parse::opt;
#[cfg(verus_keep_ghost)]
use crate::units::CodeUnit;
use alloc::boxed::Box;
use vstd::prelude::*;

verus! {

/// `b` is a literal character outside a class with no options set: a
/// printable ASCII character (or DEL) that is no metacharacter. `{`, `}`
/// and `]` are literals to the parser, but the direct emit declines them.
pub open spec fn plain(b: u8) -> bool {
    &&& 0x20 <= b <= 0x7f
    &&& b != 0x5c  // \
    &&& b != 0x5e  // ^
    &&& b != 0x24  // $
    &&& b != 0x2e  // .
    &&& b != 0x5b  // [
    &&& b != 0x5d  // ]
    &&& b != 0x7c  // |
    &&& b != 0x28  // (
    &&& b != 0x29  // )
    &&& b != 0x3f  // ?
    &&& b != 0x2a  // *
    &&& b != 0x2b  // +
    &&& b != 0x7b  // {
    &&& b != 0x7d  // }
}

/// The code unit value `v` is an item of a sequence: a [`plain`]
/// character, or `.`.
pub open spec fn seq_unit(v: u32) -> bool {
    v <= 0x7f && (plain(v as u8) || v == 0x2e)
}

/// The IR node `.` lowers to under the compile options `compile`: any
/// character under `DOTALL`, else any but a newline.
pub open spec fn dot_kind(compile: u32) -> ir::NodeKind {
    if compile & opt::DOTALL != 0 {
        ir::NodeKind::AnyChar
    } else {
        ir::NodeKind::AnyNotNewline
    }
}

/// `v` is an ASCII letter.
pub open spec fn letter(v: u32) -> bool {
    (0x41 <= v <= 0x5a) || (0x61 <= v <= 0x7a)
}

/// `v` with its case flipped by the default tables (`fcc`): an ASCII
/// letter's other case, any other character itself.
pub open spec fn ascii_flip(v: u32) -> u32 {
    if 0x61 <= v <= 0x7a {
        (v - 0x20) as u32
    } else if 0x41 <= v <= 0x5a {
        (v + 0x20) as u32
    } else {
        v
    }
}

/// The [`Tok`] of a literal character `v` under the compile options
/// `compile`: a character written caselessly is a caseless one, of it and
/// its other case, even with no other case (`(?i)1`, upstream's
/// `OP_CHARI`); any other character is itself.
pub open spec fn char_tok(v: u32, compile: u32) -> Tok {
    if compile & opt::CASELESS != 0 {
        Tok::CharI(v, ascii_flip(v))
    } else {
        Tok::Char(v)
    }
}

/// The [`Tok`] of an item `t` written under the compile options
/// `compile`: a character written caselessly is a caseless one, even
/// with no other case (`(?i)1` and `(?i)1*`, which upstream compiles to
/// `OP_CHARI`); any other item as itself.
pub open spec fn rep_tok(t: Tok, compile: u32) -> Tok {
    match t {
        Tok::Char(c) => if compile & opt::CASELESS != 0 {
            Tok::CharI(c, c)
        } else {
            t
        },
        _ => t,
    }
}

/// `k` is the IR node a literal character `c` lowers to under the compile
/// options `compile`, with the default tables: a letter written
/// caselessly a caseless literal of it and its flip, any other character
/// a literal.
pub open spec fn lit_lowered(k: ir::NodeKind, c: u32, compile: u32) -> bool {
    if compile & opt::CASELESS != 0 && letter(c) {
        k matches ir::NodeKind::CaselessLiteral(cc) && cc.c == c && cc.others@ == seq![ascii_flip(c)]
    } else {
        k == ir::NodeKind::Literal(c)
    }
}

/// What a literal lowers to is an item of its token.
pub proof fn lemma_lit_lowered(k: ir::NodeKind, c: u32, compile: u32)
    requires
        lit_lowered(k, c, compile),
        c < 0x80,
    ensures
        ir_item(&k),
        rep_tok(tok_of(k), compile) == char_tok(c, compile),
        !(k is Class),
{
}

/// The lowering's tables leave a caseless literal its default other
/// case and `\d` its default digits: none are the caller's, or no node of
/// `a` is written caselessly or is a type escape.
pub open spec fn case_tables(a: &ast::Ast, tables: Option<&[u8]>) -> bool {
    tables is None || forall|k: int| 0 <= k < a.nodes@.len() ==> (#[trigger] a.nodes@[k]).options.compile & opt::CASELESS == 0
        && !(a.nodes@[k].kind is CharType)
}

/// The class of two characters `a` and `b`, in that order, is a case
/// pair's ([`pair_set`]) just when they are case partners
/// that are no [`odd_case`] letters; its characters are then the
/// pair's.
pub proof fn lemma_pair_two(items: Seq<ast::ClassItem>, a: u32, b: u32)
    requires
        items == seq![ast::ClassItem::Literal(a), ast::ClassItem::Literal(b)],
        cls_char(a),
        cls_char(b),
    ensures
        pair_set(class_view_of(items, false)) == (case_partners(a, b)
            && !odd_case(a)),
        case_partners(a, b) ==> class_view_of(items, false) == pair_of(a),
{
    let v = class_view_of(items, false);
    assert forall|c: u32| #[trigger] v.contains(c) == (c == a || c == b) by {
        lemma_class_has_step(items, 0, c as int);
        lemma_class_has_step(items, 1, c as int);
    }
    if case_partners(a, b) {
        assert(v =~= pair_of(a));
        if !odd_case(a) {
            assert(letter(a) && !odd_case(a) && pair_of(a) == v);
        }
    }
    if pair_set(v) {
        let x = choose|x: u32| letter(x) && !odd_case(x) && #[trigger] pair_of(x) == v;
        let fx = ascii_flip(x);
        assert(pair_of(x).contains(x) && pair_of(x).contains(fx));
        assert(v.contains(a) && v.contains(b));
        assert(pair_of(x).contains(a) && pair_of(x).contains(b));
        assert(x != fx);
        assert(case_partners(a, b) && !odd_case(a));
    }
}

/// A negated class of a sequence's items holds 256, so it is no case
/// pair's.
pub proof fn lemma_pair_negated(items: Seq<ast::ClassItem>)
    requires
        forall|k: int| 0 <= k < items.len() ==> good_item(#[trigger] items[k]),
    ensures
        !pair_set(class_view_of(items, true)),
{
    let v = class_view_of(items, true);
    assert(v.contains(256u32)) by {
        if class_has(items, items.len() as int, 256) {
            let j = choose|j: int| 0 <= j < items.len() && #[trigger] item_has(items[j], 256);
            assert(good_item(items[j]));
        }
    }
    if pair_set(v) {
        let x = choose|x: u32| letter(x) && !odd_case(x) && #[trigger] pair_of(x) == v;
        assert(!pair_of(x).contains(256u32));
    }
}

/// No code unit of `p` opens a class (`[`).
pub open spec fn no_class<U: CodeUnit>(p: Seq<U>) -> bool {
    forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).spec_value() != 0x5b
}

/// No `\d` ([`dig_at`]) starts anywhere in `p`.
pub open spec fn no_dig<U: CodeUnit>(p: Seq<U>) -> bool {
    forall|i: int| !#[trigger] dig_at(p, i)
}

/// A pattern written caselessly (`compile`) has no class item and no
/// `\d`: a class folds its characters' cases, which the subset leaves to
/// the IR path. Under UCP it has no `\d` either, which is a property test
/// there.
pub open spec fn case_ok<U: CodeUnit>(p: Seq<U>, compile: u32) -> bool {
    &&& compile & opt::CASELESS != 0 ==> no_class(p)
    &&& compile & opt::CASELESS != 0 || compile & opt::UCP != 0 ==> no_dig(p)
}

/// A range of a class item starts at `i`: a class character
/// ([`cls_char`]), `-`, and a greater class character, as `a-z`. (The
/// parser makes `a-a` the character `a` and refuses `z-a`.)
pub open spec fn cls_range<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 2 < p.len()
    &&& cls_char(p[i].spec_value())
    &&& p[i + 1].spec_value() == 0x2d
    &&& cls_char(p[i + 2].spec_value())
    &&& p[i].spec_value() < p[i + 2].spec_value()
}

/// How many code units the atom of a class item at `i` takes: three for
/// a range ([`cls_range`]), one for a character.
pub open spec fn atom_len<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    if cls_range(p, i) {
        3
    } else {
        1
    }
}

/// The class item ([`ast::ClassItem`]) the atom at `i` is.
pub open spec fn atom_item<U: CodeUnit>(p: Seq<U>, i: int) -> ast::ClassItem {
    if cls_range(p, i) {
        ast::ClassItem::Range { first: p[i].spec_value(), last: p[i + 2].spec_value() }
    } else {
        ast::ClassItem::Literal(p[i].spec_value())
    }
}

/// How many code units the atoms of a class item from `i` on take: each
/// starts with a class character ([`cls_char`]).
pub open spec fn cls_run<U: CodeUnit>(p: Seq<U>, i: int) -> int
    decreases p.len() - i,
{
    if 0 <= i < p.len() && cls_char(p[i].spec_value()) {
        atom_len(p, i) + cls_run(p, i + atom_len(p, i))
    } else {
        0
    }
}

/// The class items the atoms from `i` on are, in order.
pub open spec fn cls_items<U: CodeUnit>(p: Seq<U>, i: int) -> Seq<ast::ClassItem>
    decreases p.len() - i,
{
    if 0 <= i < p.len() && cls_char(p[i].spec_value()) {
        seq![atom_item(p, i)] + cls_items(p, i + atom_len(p, i))
    } else {
        Seq::empty()
    }
}

/// The class item at `i` is negated: `[^`.
pub open spec fn cls_neg<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    0 <= i + 1 < p.len() && p[i + 1].spec_value() == 0x5e
}

/// Where the atoms of the class item at `i` start: after its `[`, and
/// its `^` if it is negated ([`cls_neg`]).
pub open spec fn cls_from<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    if cls_neg(p, i) {
        i + 2
    } else {
        i + 1
    }
}

/// A class item of a sequence starts at `i`: `[`, `^` or not
/// ([`cls_neg`]), atoms ([`cls_run`]) of two or more code units, then
/// `]`. The atoms are class characters ([`cls_char`]) and ranges of them
/// ([`cls_range`]); a positive class of two characters alone only if
/// they are no case partners ([`case_partners`]); a negated one of two
/// characters or more ([`two_chars`]: `[^aa]` is left to the IR path,
/// whose class it is, where `[^a]` is upstream's `OP_NOT`).
pub open spec fn cls_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    let f = cls_from(p, i);
    &&& 0 <= i
    &&& f + cls_run(p, f) < p.len()
    &&& p[i].spec_value() == 0x5b
    &&& cls_run(p, f) >= 2
    &&& cls_neg(p, i) ==> two_chars(cls_items(p, f))
    &&& !cls_neg(p, i) && cls_run(p, f) == 2 && case_partners(p[f].spec_value(), p[f + 1].spec_value()) ==> !odd_case(
        p[f].spec_value(),
    )
    &&& !cls_neg(p, i) && cls_run(p, f) > 2 ==> !pair_set(cls_members(p, i))
    &&& p[f + cls_run(p, f)].spec_value() == 0x5d
}

/// The code unit value `v` is a character a `\` makes itself: printable
/// ASCII or DEL that is no letter or digit.
pub open spec fn esc_unit(v: u32) -> bool {
    &&& 0x20 <= v <= 0x7f
    &&& !letter(v)
    &&& !(0x30 <= v <= 0x39)
}

/// `v` is a hex digit.
pub open spec fn hex_unit(v: u32) -> bool {
    (0x30 <= v <= 0x39) || (0x41 <= v <= 0x46) || (0x61 <= v <= 0x66)
}

/// The value of the hex digit `v` ([`hex_unit`]).
pub open spec fn hex_of(v: u32) -> u32 {
    if v <= 0x39 {
        (v - 0x30) as u32
    } else if v <= 0x46 {
        (v - 0x41 + 10) as u32
    } else {
        (v - 0x61 + 10) as u32
    }
}

/// A hex escape starts at `i`: `\x` and two hex digits, the character
/// of their value an [`esc_unit`] (as Suricata writes `\x3b` for `;`).
pub open spec fn hex_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 3 < p.len()
    &&& p[i].spec_value() == 0x5c
    &&& p[i + 1].spec_value() == 0x78
    &&& hex_digits(p[i + 2].spec_value(), p[i + 3].spec_value())
}

/// `a` and `b` are hex digits whose value is an [`esc_unit`]. Opaque: only
/// the escape parser and the direct emit's reader read the digits.
#[verifier::opaque]
pub open spec fn hex_digits(a: u32, b: u32) -> bool {
    &&& hex_unit(a)
    &&& hex_unit(b)
    &&& esc_unit((hex_of(a) * 16 + hex_of(b)) as u32)
}

/// An escaped character starts at `i`: `\` and then an [`esc_unit`],
/// which is that character, or a hex escape of one ([`hex_at`]).
pub open spec fn esc_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    ||| {
        &&& 0 <= i
        &&& i + 1 < p.len()
        &&& p[i].spec_value() == 0x5c
        &&& esc_unit(p[i + 1].spec_value())
    }
    ||| hex_at(p, i)
}

/// The character the escaped character at `i` ([`esc_at`]) is.
pub open spec fn esc_val<U: CodeUnit>(p: Seq<U>, i: int) -> u32 {
    if hex_at(p, i) {
        (hex_of(p[i + 2].spec_value()) * 16 + hex_of(p[i + 3].spec_value())) as u32
    } else {
        p[i + 1].spec_value()
    }
}

/// The escaped character at `i` is an [`esc_unit`].
pub proof fn lemma_esc_val<U: CodeUnit>(p: Seq<U>, i: int)
    requires
        esc_at(p, i),
    ensures
        esc_unit(esc_val(p, i)),
        p[i].spec_value() == 0x5c,
        i + esc_len(p, i) <= p.len(),
        esc_unit(p[i + 1].spec_value()) || p[i + 1].spec_value() == 0x78,
        hex_at(p, i) <==> p[i + 1].spec_value() == 0x78,
{
    reveal(hex_digits);
}

/// How many code units the escaped character at `i` takes.
pub open spec fn esc_len<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    if hex_at(p, i) {
        4
    } else {
        2
    }
}

/// The type escape `\d` starts at `i`.
pub open spec fn dig_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 1 < p.len()
    &&& p[i].spec_value() == 0x5c
    &&& p[i + 1].spec_value() == 0x64
}

/// The mark `\d`'s token holds besides its characters: no character a
/// positive class of characters below 256 holds. It stands for what the
/// characters alone do not say: upstream's `OP_DIGIT`, which the compiler
/// makes a class tested in place in a repeat's minimum, where `[0-9]` is
/// one never tested in place.
pub open spec fn type_mark() -> u32 {
    0xffff_ffff
}

/// The ASCII digits.
pub open spec fn dig_chars() -> ISet<u32> {
    ISet::new(|c: u32| 0x30 <= c <= 0x39)
}

/// What `\d`'s token holds: the digits and [`type_mark`].
pub open spec fn dig_set() -> ISet<u32> {
    ISet::new(|c: u32| (0x30 <= c <= 0x39) || c == type_mark())
}

/// A negated class of one class character ([`cls_char`]) starts at `i`:
/// `[^c]`, upstream's `OP_NOT`.
pub open spec fn not_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 3 < p.len()
    &&& p[i].spec_value() == 0x5b
    &&& p[i + 1].spec_value() == 0x5e
    &&& cls_char(p[i + 2].spec_value())
    &&& p[i + 3].spec_value() == 0x5d
}

/// A class item starts at `i`: one of a sequence ([`cls_at`]) or `[^c]`
/// ([`not_at`]). The class parser reads both.
pub open spec fn kls_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    cls_at(p, i) || not_at(p, i)
}

/// `[^c]` is no class item of a sequence: its atoms are one code unit.
pub proof fn lemma_not_at<U: CodeUnit>(p: Seq<U>, i: int)
    requires
        not_at(p, i),
    ensures
        !cls_at(p, i),
        cls_neg(p, i),
        cls_from(p, i) == i + 2,
        cls_run(p, i + 2) == 1,
        cls_items(p, i + 2) == seq![ast::ClassItem::Literal(p[i + 2].spec_value())],
{
    reveal(cls_meta);
    lemma_cls_run(p, i + 2);
    lemma_cls_run(p, i + 3);
    assert(!cls_char(p[i + 3].spec_value()));
    assert(atom_len(p, i + 2) == 1);
    assert(cls_run(p, i + 3) == 0);
}

/// What the class parser reads of a class item of either form
/// ([`kls_at`]): `[`, `^` or not, atoms of one code unit or more, `]`,
/// its length and node as [`tok_len`] and [`item_node`] say.
pub proof fn lemma_kls_at<U: CodeUnit>(p: Seq<U>, i: int)
    requires
        kls_at(p, i),
    ensures
        0 <= i,
        p[i].spec_value() == 0x5b,
        cls_run(p, cls_from(p, i)) >= 1,
        cls_from(p, i) + cls_run(p, cls_from(p, i)) < p.len(),
        p[cls_from(p, i) + cls_run(p, cls_from(p, i))].spec_value() == 0x5d,
        tok_len(p, i) == cls_from(p, i) + cls_run(p, cls_from(p, i)) + 1 - i,
        cls_items(p, cls_from(p, i)).len() >= 1,
{
    lemma_cls_run(p, cls_from(p, i));
    if not_at(p, i) {
        lemma_not_at(p, i);
    }
}

/// The mark `[^c]`'s token lacks besides `c`: every other class of
/// characters below 256 holds it if it holds 256 (a negated one). It
/// stands for what the characters alone do not say: upstream's `OP_NOT`,
/// which the study gives no start bits, where `[^cc]` is a class.
pub open spec fn not_mark() -> u32 {
    0xffff_fffe
}

/// What `[^c]`'s token holds: every character but `c` and [`not_mark`].
pub open spec fn not_set(c: u32) -> ISet<u32> {
    ISet::new(|x: u32| x != c && x != not_mark())
}

/// A token's set is `[^c]`'s: it holds 256 but not [`not_mark`].
pub open spec fn not_tset(s: ISet<u32>) -> bool {
    s.contains(256u32) && !s.contains(not_mark())
}

/// An item of a pattern of alternatives and groups starts at `i`: an
/// item of a sequence ([`item_at`]), an escaped character ([`esc_at`]),
/// `\d` ([`dig_at`]) or `[^c]` ([`not_at`]).
pub open spec fn gitem_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    item_at(p, i) || esc_at(p, i) || dig_at(p, i) || not_at(p, i)
}

/// How many code units the item at `i` takes.
pub open spec fn tok_len<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    if cls_at(p, i) {
        cls_from(p, i) + cls_run(p, cls_from(p, i)) + 1 - i
    } else if not_at(p, i) {
        4
    } else if esc_at(p, i) {
        esc_len(p, i)
    } else if dig_at(p, i) {
        2
    } else {
        1
    }
}

/// How many code units from `i` on are [`plain`] characters.
pub open spec fn cmt_run<U: CodeUnit>(p: Seq<U>, i: int) -> nat
    decreases p.len() - i,
{
    if 0 <= i < p.len() && p[i].spec_value() <= 0x7f && plain(p[i].spec_value() as u8) {
        1 + cmt_run(p, i + 1)
    } else {
        0
    }
}

/// A comment starts at `i`: `(?#`, [`plain`] characters ([`cmt_run`]),
/// and the `)` that ends it. It is no element.
pub open spec fn cmt_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 3 + cmt_run(p, i + 3) < p.len()
    &&& p[i].spec_value() == 0x28
    &&& p[i + 1].spec_value() == 0x3f
    &&& p[i + 2].spec_value() == 0x23
    &&& p[i + 3 + cmt_run(p, i + 3)].spec_value() == 0x29
}

/// Where the comment at `i` ([`cmt_at`]) ends: just after its `)`.
pub open spec fn cmt_end<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    i + 3 + cmt_run(p, i + 3) + 1
}

/// The [`plain`] characters from `i` on are `cmt_run` long, each a
/// `plain` one and none a `)`, and the unit after them, if any, is no
/// `plain` one.
pub proof fn lemma_cmt_run<U: CodeUnit>(p: Seq<U>, i: int)
    requires
        0 <= i,
    ensures
        0 <= cmt_run(p, i),
        i + cmt_run(p, i) <= p.len() || cmt_run(p, i) == 0,
        forall|k: int| i <= k < i + cmt_run(p, i) ==> (#[trigger] p[k].spec_value()) <= 0x7f && plain(p[k].spec_value() as u8),
        i + cmt_run(p, i) < p.len() ==> !(p[i + cmt_run(p, i)].spec_value() <= 0x7f && plain(
            p[i + cmt_run(p, i)].spec_value() as u8,
        )),
    decreases p.len() - i,
{
    if 0 <= i < p.len() && p[i].spec_value() <= 0x7f && plain(p[i].spec_value() as u8) {
        lemma_cmt_run(p, i + 1);
    }
}

/// An item of a sequence starts at `i`: a [`plain`] character, `.`, or a
/// class item ([`cls_at`]).
pub open spec fn item_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    0 <= i < p.len() && (seq_unit(p[i].spec_value()) || cls_at(p, i))
}

/// The code units of `p` from `i` on are a sequence of items.
pub open spec fn seq_from<U: CodeUnit>(p: Seq<U>, i: int) -> bool
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        item_at(p, i) && seq_from(p, i + tok_len(p, i))
    } else {
        i == p.len()
    }
}

/// `p` is a sequence of items ([`seq_from`] its start).
pub open spec fn seq_pattern<U: CodeUnit>(p: Seq<U>) -> bool {
    seq_from(p, 0)
}

/// The characters of the class item at `i`: its atoms'.
pub open spec fn cls_members<U: CodeUnit>(p: Seq<U>, i: int) -> ISet<u32> {
    class_view_of(cls_items(p, cls_from(p, i)), cls_neg(p, i))
}

/// The [`Tok`] of the item at `i` under the compile options `compile`.
pub open spec fn pat_tok<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> Tok {
    if cls_at(p, i) {
        Tok::Class(cls_members(p, i))
    } else if not_at(p, i) {
        Tok::Class(not_set(p[i + 2].spec_value()))
    } else if esc_at(p, i) {
        char_tok(esc_val(p, i), compile)
    } else if dig_at(p, i) {
        Tok::Class(dig_set())
    } else if p[i].spec_value() == 0x2e {
        tok_of(dot_kind(compile))
    } else {
        char_tok(p[i].spec_value(), compile)
    }
}

/// The [`Tok`]s of the items of `p` from `i` on, in order.
pub open spec fn pat_toks<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> Seq<Tok>
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        seq![pat_tok(p, i, compile)] + pat_toks(p, i + tok_len(p, i), compile)
    } else {
        Seq::empty()
    }
}

/// The atoms from `i` are `cls_run` long: they start with a class
/// character, and end at the pattern's end or at a unit that is not one.
/// Their items ([`cls_items`]) are characters and ordered ranges of class
/// characters ([`good_item`]); one or two code units are that many
/// characters.
pub proof fn lemma_cls_run<U: CodeUnit>(p: Seq<U>, i: int)
    requires
        0 <= i,
    ensures
        0 <= cls_run(p, i),
        i + cls_run(p, i) <= p.len() || cls_run(p, i) == 0,
        cls_run(p, i) > 0 <==> (i < p.len() && cls_char(p[i].spec_value())),
        i + cls_run(p, i) < p.len() ==> !cls_char(p[i + cls_run(p, i)].spec_value()),
        cls_items(p, i).len() <= cls_run(p, i),
        cls_items(p, i).len() == 0 <==> cls_run(p, i) == 0,
        forall|k: int| 0 <= k < cls_items(p, i).len() ==> good_item(#[trigger] cls_items(p, i)[k]),
        cls_run(p, i) == 1 ==> cls_items(p, i) == seq![ast::ClassItem::Literal(p[i].spec_value())],
        cls_run(p, i) == 2 ==> cls_items(p, i) == seq![
            ast::ClassItem::Literal(p[i].spec_value()),
            ast::ClassItem::Literal(p[i + 1].spec_value()),
        ],
        cls_items(p, i).len() == 1 && cls_items(p, i)[0] is Literal ==> cls_run(p, i) == 1,
        cls_items(p, i).len() == 2 && cls_items(p, i)[0] is Literal && cls_items(p, i)[1] is Literal ==> cls_run(p, i) == 2,
    decreases p.len() - i,
{
    if 0 <= i < p.len() && cls_char(p[i].spec_value()) {
        let n = i + atom_len(p, i);
        lemma_cls_run(p, n);
        let rest = cls_items(p, n);
        assert(cls_items(p, i) == seq![atom_item(p, i)] + rest);
        assert forall|k: int| 0 <= k < cls_items(p, i).len() implies good_item(#[trigger] cls_items(p, i)[k]) by {
            if k > 0 {
                assert(cls_items(p, i)[k] == rest[k - 1]);
            }
        }
        if cls_run(p, n) == 1 {
            assert(rest == seq![ast::ClassItem::Literal(p[n].spec_value())]);
        }
        if cls_run(p, n) == 0 {
            assert(rest =~= Seq::<ast::ClassItem>::empty());
        }
        if cls_items(p, i).len() == 2 && cls_items(p, i)[1] is Literal {
            assert(rest.len() == 1 && rest[0] == cls_items(p, i)[1]);
        }
    }
}

/// A class item that is a class character ([`cls_char`]), or a range of
/// two with the first below the last.
pub open spec fn good_item(it: ast::ClassItem) -> bool {
    ||| (it matches ast::ClassItem::Literal(ch) && cls_char(ch))
    ||| (it matches ast::ClassItem::Range { first, last } && cls_char(first) && cls_char(last) && first < last)
}

/// The items of `p` from `i` on are no more than its code units.
pub proof fn lemma_pat_toks_len<U: CodeUnit>(p: Seq<U>, i: int, compile: u32)
    requires
        0 <= i,
    ensures
        pat_toks(p, i, compile).len() <= if i < p.len() { p.len() - i } else { 0 },
    decreases p.len() - i,
{
    if i < p.len() {
        lemma_cls_run(p, cls_from(p, i));
        lemma_pat_toks_len(p, i + tok_len(p, i), compile);
    }
}

/// The AST node the parser makes of an item of a sequence, the code unit
/// value `v`.
pub open spec fn unit_ast_kind(v: u32) -> ast::NodeKind {
    if v == 0x2e {
        ast::NodeKind::Dot
    } else {
        ast::NodeKind::Literal(v)
    }
}

/// The AST node kind the parser makes of the item at `i` of `p`: its
/// character's ([`unit_ast_kind`]), for an escaped character
/// ([`esc_at`]) the `Literal` of it, for `\d` its type, or for a class
/// item a class of its atoms' items ([`cls_items`]), in order, negated as
/// it is.
pub open spec fn item_node<U: CodeUnit>(kind: ast::NodeKind, p: Seq<U>, i: int) -> bool {
    if kls_at(p, i) {
        kind matches ast::NodeKind::Class(c) && c.negated == cls_neg(p, i) && c.items@ == cls_items(p, cls_from(p, i))
    } else if esc_at(p, i) {
        kind == ast::NodeKind::Literal(esc_val(p, i))
    } else if dig_at(p, i) {
        kind == ast::NodeKind::CharType(ast::CharType::Digit)
    } else {
        kind == unit_ast_kind(p[i].spec_value())
    }
}

/// What an item of a sequence is to the program it compiles to: a
/// character, `.` either way, or a class of characters below 256 (its
/// members). `Other` stands for every node no item is.
// Specification only: a class's members are a ghost set, which has no
// `Debug`.
#[allow(missing_debug_implementations)]
pub enum Tok {
    Char(u32),
    /// A character matched caselessly: it, or the other one.
    CharI(u32, u32),
    Any,
    AnyNl,
    Class(ISet<u32>),
    /// A repeated item: the item, its least and most counts (`None` for
    /// no most) and its greed.
    Rep(Box<Tok>, u32, Option<u32>, crate::ast::Greed),
    Other,
}

/// A class set of characters below 256 only, ranges in order, with no
/// property test: the compiler makes it a bitmap alone.
pub open spec fn low_set(set: &ir::ClassSet) -> bool {
    &&& set.props@.len() == 0
    &&& forall|k: int| 0 <= k < set.ranges@.len() ==> (#[trigger] set.ranges@[k]).0 <= set.ranges@[k].1 < 256
}

/// The characters a class set holds: those its ranges cover, or for a
/// negated set those they do not.
pub open spec fn set_chars(set: &ir::ClassSet) -> ISet<u32> {
    ISet::new(|c: u32| ir::covers(set.ranges@, c as int) != set.negated)
}

/// The [`Tok`] of an IR node.
pub open spec fn tok_of(kind: ir::NodeKind) -> Tok {
    match kind {
        ir::NodeKind::Literal(c) => Tok::Char(c),
        ir::NodeKind::CaselessLiteral(cc) => if cc.others@.len() == 1 {
            Tok::CharI(cc.c, cc.others@[0])
        } else {
            Tok::Other
        },
        ir::NodeKind::AnyChar => Tok::Any,
        ir::NodeKind::AnyNotNewline => Tok::AnyNl,
        ir::NodeKind::Class(set) => Tok::Class(set_chars(&*set)),
        _ => Tok::Other,
    }
}

/// The character of a [`Tok::Char`].
pub open spec fn tok_char(t: Tok) -> u32 {
    match t {
        Tok::Char(c) => c,
        _ => 0,
    }
}

/// A class set of ranges below 256 with no property test, positive or
/// negated: a class item of a sequence.
pub open spec fn ir_class(kind: &ir::NodeKind) -> bool {
    kind matches ir::NodeKind::Class(set) && low_set(&*set)
}

/// The literal character node `kind` is, below 0x80.
pub open spec fn ir_ascii(kind: &ir::NodeKind) -> bool {
    kind matches ir::NodeKind::Literal(c) && c < 0x80
}

/// The character of a literal node.
pub open spec fn ir_char(kind: &ir::NodeKind) -> u32 {
    match kind {
        ir::NodeKind::Literal(c) => *c,
        _ => 0,
    }
}

/// A caseless literal of an ASCII character with one other case, also
/// ASCII: a letter written caselessly.
pub open spec fn ir_caseless(kind: &ir::NodeKind) -> bool {
    kind matches ir::NodeKind::CaselessLiteral(cc) && cc.c < 0x80 && cc.others@.len() == 1 && cc.others@[0] < 0x80
}

/// An IR item of a sequence: an ASCII literal character, caseless or
/// not ([`ir_caseless`]), `.` either way, or a class item
/// ([`ir_class`]).
pub open spec fn ir_item(kind: &ir::NodeKind) -> bool {
    ir_ascii(kind) || ir_caseless(kind) || *kind is AnyChar || *kind is AnyNotNewline || ir_class(kind)
}

/// Each of `items` names an item node of `ir` ([`ir_item`]).
pub open spec fn ir_items(ir: &ir::Ir, items: Seq<ir::NodeId>) -> bool {
    forall|k: int|
        #![trigger items[k]]
        0 <= k < items.len() ==> {
            &&& items[k].spec_index() < ir.nodes@.len()
            &&& ir_item(&ir.nodes@[items[k].spec_index() as int].kind)
        }
}

/// The kinds of the nodes `items` names.
pub open spec fn ir_items_kinds(ir: &ir::Ir, items: Seq<ir::NodeId>) -> Seq<ir::NodeKind> {
    Seq::new(items.len(), |k: int| ir.nodes@[items[k].spec_index() as int].kind)
}

/// The IR is a sequence of items: its root is nothing (`Empty`), one item,
/// or a `Concat` of two or more items, and every node below the root is an
/// item ([`ir_item`]).
pub open spec fn ir_is_seq(ir: &ir::Ir) -> bool {
    let r = ir.root.spec_index() as int;
    &&& 0 <= r < ir.nodes@.len()
    &&& forall|k: int| 0 <= k < r ==> ir_item(&(#[trigger] ir.nodes@[k]).kind)
    &&& match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => true,
        ir::NodeKind::Concat(items) => items@.len() >= 2 && ir_items(ir, items@),
        k => ir_item(k),
    }
}

/// The items of the sequence [`ir_is_seq`] describes, as node kinds.
pub open spec fn ir_seq_kinds(ir: &ir::Ir) -> Seq<ir::NodeKind> {
    let r = ir.root.spec_index() as int;
    match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => Seq::empty(),
        ir::NodeKind::Concat(items) => ir_items_kinds(ir, items@),
        k => seq![*k],
    }
}

/// The [`Tok`]s of the nodes `items` names.
pub open spec fn ir_items_toks(ir: &ir::Ir, items: Seq<ir::NodeId>) -> Seq<Tok> {
    Seq::new(items.len(), |k: int| item_tok(ir.nodes@[items[k].spec_index() as int]))
}

/// The items of the sequence [`ir_is_seq`] describes, as [`Tok`]s.
pub open spec fn ir_seq_toks(ir: &ir::Ir) -> Seq<Tok> {
    let r = ir.root.spec_index() as int;
    match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => Seq::empty(),
        ir::NodeKind::Concat(items) => ir_items_toks(ir, items@),
        _ => seq![item_tok(ir.nodes@[r])],
    }
}

/// The pattern-level facts of a sequence's IR: no groups, names, limits
/// or flags; its class shapes as [`shapes_ok`] says.
pub open spec fn ir_seq_facts(ir: &ir::Ir) -> bool {
    &&& ir.captures == 0
    &&& ir.names.spec_entries().len() == 0
    &&& ir.limits.heap is None && ir.limits.match_limit is None && ir.limits.depth is None
    &&& !ir.facts.has_lookbehind && !ir.facts.has_cr_or_lf && ir.facts.max_backref == 0
    &&& !ir.facts.has_code_unit && !ir.facts.has_recursion
    &&& !ir.facts.not_empty && !ir.facts.not_empty_at_start && !ir.facts.has_then && !ir.facts.no_jit
    &&& pair_shapes(ir.class_shapes@)
    &&& shapes_ok(ir.nodes@, ir.class_shapes@)
}

/// `a` and `b` are ASCII case partners: an upper-case letter and its
/// lower case, either way round. Upstream compiles a class of two such
/// to the first matched caselessly when it has no caseless set
/// (`compile_branch()`), which cg-pcre2 compiles to a class tested in place;
/// the direct emit leaves the pairs of [`odd_case`] letters, which may
/// have more, to the IR path.
pub open spec fn case_partners(a: u32, b: u32) -> bool {
    ||| (0x41 <= a <= 0x5a && b == a + 0x20)
    ||| (0x61 <= a <= 0x7a && a == b + 0x20)
}

/// `a` is an ASCII letter whose other case is not its flip alone in
/// every mode: `K` and `k`, `S` and `s`, which have a Unicode caseless set
/// (with U+212A and U+017F), and `I` and `i`, which Turkish casing pairs
/// otherwise.
pub open spec fn odd_case(a: u32) -> bool {
    a == 0x4b || a == 0x6b || a == 0x53 || a == 0x73 || a == 0x49 || a == 0x69
}

/// The characters of the case pair of the letter `a`: it and its flip.
pub open spec fn pair_of(a: u32) -> ISet<u32> {
    ISet::new(|x: u32| x == a || x == ascii_flip(a))
}

/// The characters `s` are an ASCII letter with no caseless set and its
/// other case: a class of exactly them, written as the two, is tested in
/// place.
pub open spec fn pair_set(s: ISet<u32>) -> bool {
    exists|a: u32| letter(a) && !odd_case(a) && #[trigger] pair_of(a) == s
}

/// A shape of two case partners that are no [`odd_case`] letters: the class is
/// tested in place.
pub open spec fn partner_shape(s: ir::ClassShape) -> bool {
    s matches ir::ClassShape::Literals { first: a, second: Some(b) } && case_partners(a, b)
}

/// A recorded shape is a case pair's only on a class node of that pair's
/// characters, `\d`'s only on a `\d` node ([`ir_dig`]), and `[^c]`'s
/// only on a `[^c]` node ([`ir_not`]).
pub open spec fn shape_node(nodes: Seq<ir::Node>, e: (ir::NodeId, ir::ClassShape)) -> bool {
    &&& partner_shape(e.1) ==> (nodes[e.0.spec_index() as int].kind matches ir::NodeKind::Class(set) && set_chars(&*set)
        == pair_of(e.1->Literals_first))
    &&& e.1 == ir::ClassShape::Type(ast::CharType::Digit) ==> ir_dig(&nodes[e.0.spec_index() as int])
    &&& not_shape(e.1) ==> ir_not(&nodes[e.0.spec_index() as int])
}

/// The shape `[^c]` records (`ClassShape::Literals` of one class
/// character, [`cls_char`]): upstream's `OP_NOT`.
pub open spec fn not_shape(s: ir::ClassShape) -> bool {
    s matches ir::ClassShape::Literals { first: a, second: None } && cls_char(a)
}

/// The IR node `\d` lowers to outside UTF and UCP with the default tables:
/// a class of the ASCII digits ([`dig_ranges`]), two code units long
/// (auto-possessification reads it as a type), without `CASELESS`.
pub open spec fn ir_dig(node: &ir::Node) -> bool {
    &&& node.kind is Class
    &&& ir_dig_rest(node)
}

/// [`ir_dig`] but for the node's kind being a class. Opaque: most proofs
/// need only the kind, and [`lemma_ir_dig`] gives the rest.
#[verifier::opaque]
pub open spec fn ir_dig_rest(node: &ir::Node) -> bool {
    &&& node.kind matches ir::NodeKind::Class(set) && dig_ranges(&*set)
    &&& node.span.end >= node.span.start && node.span.end - node.span.start == 2
    &&& node.options.compile & opt::CASELESS == 0
}

/// The class set the lowering makes of `\d` outside UTF and UCP with the
/// default tables: the one range `0-9`, positive, with no property test.
pub open spec fn dig_ranges(set: &ir::ClassSet) -> bool {
    &&& set.ranges@ == seq![(0x30u32, 0x39u32)]
    &&& set.props@.len() == 0
    &&& !set.negated
}

/// `\d`'s set is an ASCII set of the digits.
pub proof fn lemma_dig_ranges(set: &ir::ClassSet)
    requires
        dig_ranges(set),
    ensures
        ascii_set(set),
        low_set(set),
        set_chars(set) == dig_chars(),
{
    broadcast use vstd::iset::lemma_iset_new;

    assert(set.ranges@[0] == (0x30u32, 0x39u32));
    assert forall|c: u32| #[trigger] set_chars(set).contains(c) == dig_chars().contains(c) by {
        if 0x30 <= c <= 0x39 {
            assert(ir::in_range(set.ranges@[0], c as int));
        }
    }
    assert(set_chars(set) =~= dig_chars());
}

/// What [`ir_dig`] says: `\d`'s node is a class of `\d`'s set, two code
/// units long, without `CASELESS`; so no node of a sequence's items is
/// one, nor any node that is no class.
pub proof fn lemma_ir_dig(node: &ir::Node)
    ensures
        ir_dig(node) <==> {
            &&& node.kind matches ir::NodeKind::Class(set) && dig_ranges(&*set)
            &&& node.span.end >= node.span.start && node.span.end - node.span.start == 2
            &&& node.options.compile & opt::CASELESS == 0
        },
        ir_sitem(node) ==> !ir_dig(node),
        !(node.kind is Class) ==> !ir_dig(node),
{
    reveal(ir_dig_rest);
}

/// An IR item of a pattern of alternatives and groups: one of a sequence
/// ([`ir_sitem`]) or `\d`'s ([`ir_dig`]). (`[^c]`'s, [`ir_not`], is one
/// of a sequence's, [`lemma_ir_not`].)
pub open spec fn ir_gitem(node: &ir::Node) -> bool {
    ir_sitem(node) || ir_dig(node)
}

/// The class set the lowering makes of `[^c]`: the one range `c-c` of a
/// class character ([`cls_char`]), negated, with no property test.
pub open spec fn not_ranges(set: &ir::ClassSet) -> bool {
    &&& set.ranges@.len() == 1
    &&& set.ranges@[0].0 == set.ranges@[0].1
    &&& cls_char(set.ranges@[0].0)
    &&& set.props@.len() == 0
    &&& set.negated
}

/// The IR node `[^c]` lowers to ([`not_at`]): a class of [`not_ranges`],
/// not two code units long (no type escape), without `CASELESS`. No class item of a sequence lowers to one: a
/// negated one holds two characters or more ([`cls_good`]).
pub open spec fn ir_not(node: &ir::Node) -> bool {
    &&& node.kind is Class
    &&& ir_not_rest(node)
}

/// [`ir_not`] but for the node's kind being a class. Opaque: most proofs
/// need only the kind, and [`lemma_ir_not`] gives the rest.
#[verifier::opaque]
pub open spec fn ir_not_rest(node: &ir::Node) -> bool {
    &&& node.kind matches ir::NodeKind::Class(set) && not_ranges(&*set)
    &&& !(node.span.end >= node.span.start && node.span.end - node.span.start == 2)
    &&& node.options.compile & opt::CASELESS == 0
}

/// The character `[^c]`'s node lacks: its range's.
pub open spec fn not_char(node: &ir::Node) -> u32 {
    match node.kind {
        ir::NodeKind::Class(set) => set.ranges@[0].0,
        _ => 0,
    }
}

/// A negated ASCII set ([`ascii_set`]) that holds every character but
/// the class character `c` is `[^c]`'s ([`not_ranges`]).
pub proof fn lemma_not_ranges(set: &ir::ClassSet, c: u32)
    requires
        ascii_set(set),
        set.negated,
        cls_char(c),
        forall|x: u32| #[trigger] set_chars(set).contains(x) == (x != c),
    ensures
        not_ranges(set),
        set.ranges@[0].0 == c,
{
    broadcast use vstd::iset::lemma_iset_new;

    let r = set.ranges@;
    assert forall|k: int| 0 <= k < r.len() implies (#[trigger] r[k]).0 == c && r[k].1 == c by {
        assert(ir::in_range(r[k], r[k].0 as int));
        assert(ir::in_range(r[k], r[k].1 as int));
        assert(!set_chars(set).contains(r[k].0));
        assert(!set_chars(set).contains(r[k].1));
    }
    if r.len() >= 2 {
        assert(r[0].1 + 1 < r[1].0);
    }
}

/// What [`ir_not`] says: `[^c]`'s node is a class of [`not_ranges`], not
/// two code units long, without `CASELESS`; an item of a sequence's
/// ([`ir_sitem`]), no `\d`, and below 256 it holds what its token does.
pub proof fn lemma_ir_not(node: &ir::Node)
    ensures
        ir_not(node) <==> {
            &&& node.kind matches ir::NodeKind::Class(set) && not_ranges(&*set)
            &&& !(node.span.end >= node.span.start && node.span.end - node.span.start == 2)
            &&& node.options.compile & opt::CASELESS == 0
        },
        ir_not(node) ==> ir_sitem(node) && !ir_dig(node),
        ir_not(node) ==> (node.kind matches ir::NodeKind::Class(set) && low_set(&*set) && forall|x: u32|
            x < 256 ==> #[trigger] set_chars(&*set).contains(x) == not_set(not_char(node)).contains(x)),
        !(node.kind is Class) ==> !ir_not(node),
{
    broadcast use vstd::iset::lemma_iset_new;

    reveal(ir_not_rest);
    lemma_ir_dig(node);
    if ir_not(node) {
        if let ir::NodeKind::Class(set) = node.kind {
            lemma_cls_char(set.ranges@[0].0);
            assert(ir::wf(set.ranges@));
            assert(ascii_set(&*set));
            assert forall|x: u32| x < 256 implies #[trigger] set_chars(&*set).contains(x) == not_set(not_char(node)).contains(x) by {
                if ir::covers(set.ranges@, x as int) {
                    let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], x as int);
                    assert(k == 0);
                } else {
                    assert(!ir::in_range(set.ranges@[0], x as int));
                }
            }
        }
    }
}

/// An IR anchor of a pattern of alternatives and groups ([`ast_anc`]
/// lowered): `^` or `$` outside `MULTILINE`.
pub open spec fn ir_anc(node: &ir::Node) -> bool {
    node.kind matches ir::NodeKind::Assertion(a) && (a is Circ || a is Dollar)
}

/// The [`Tok`] of an IR item node: its kind's ([`tok_of`]), a literal
/// written caselessly a caseless one ([`rep_tok`]).
pub open spec fn item_tok(node: ir::Node) -> Tok {
    rep_tok(tok_of(node.kind), node.options.compile)
}

/// An item node's token is one item, no repeat.
pub proof fn lemma_item_tok_one(node: ir::Node)
    requires
        ir_item(&node.kind),
    ensures
        !(item_tok(node) is Rep),
{
}

/// `node` is a literal character written with case: the item a run of
/// literal characters holds ([`item_tok`] a [`Tok::Char`]).
pub open spec fn cased_lit(node: &ir::Node) -> bool {
    node.kind is Literal && node.options.compile & opt::CASELESS == 0
}

/// The [`Tok`] of an IR item node of a pattern of alternatives and
/// groups: `\d`'s [`dig_set`], any other's own ([`item_tok`]). Opaque:
/// the proofs over a pattern's elements compare tokens without reading
/// them, and [`lemma_ntok`] gives its three cases.
#[verifier::opaque]
pub open spec fn ntok(node: ir::Node) -> Tok {
    if ir_dig(&node) {
        Tok::Class(dig_set())
    } else if ir_not(&node) {
        Tok::Class(not_set(not_char(&node)))
    } else {
        item_tok(node)
    }
}

/// An IR whose class shapes are all two-character classes' has no `\d`
/// node (`\d`'s needs its own shape), so its nodes' tokens are their own
/// ([`node_tok`]).
pub proof fn lemma_seq_no_dig(ir: &ir::Ir, k: int)
    requires
        pair_shapes(ir.class_shapes@),
        shapes_ok(ir.nodes@, ir.class_shapes@),
        0 <= k < ir.nodes@.len(),
    ensures
        !ir_dig(&ir.nodes@[k]),
        !ir_not(&ir.nodes@[k]),
        no_not(ir.nodes@),
        ntok(ir.nodes@[k]) == item_tok(ir.nodes@[k]),
        ir.nodes@[k].kind matches ir::NodeKind::Repeat(r) && r.child.spec_index() < ir.nodes@.len() ==> inode_tok(ir.nodes@, k)
            == node_tok(ir, k),
        !(ir.nodes@[k].kind is Repeat) ==> inode_tok(ir.nodes@, k) == node_tok(ir, k),
{
    let n = ir.nodes@;
    let s = ir.class_shapes@;
    assert forall|j: int| 0 <= j < n.len() implies !ir_dig(#[trigger] &n[j]) by {
        if ir_dig(&n[j]) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0.spec_index() == j && s[i].1 == ir::ClassShape::Type(
                ast::CharType::Digit,
            );
            assert(pair_shape(s[i].1));
        }
    }
    assert forall|j: int| 0 <= j < n.len() implies !ir_not(#[trigger] &n[j]) by {
        if ir_not(&n[j]) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0.spec_index() == j && not_shape(s[i].1);
            assert(pair_shape(s[i].1));
        }
    }
    lemma_ntok(n[k]);
    if let ir::NodeKind::Repeat(r) = n[k].kind {
        if r.child.spec_index() < n.len() {
            lemma_ntok(n[r.child.spec_index() as int]);
        }
    }
}

/// No node of `nodes` is `[^c]`'s ([`ir_not`]), as in a sequence's IR
/// ([`lemma_seq_no_dig`]).
pub open spec fn no_not(nodes: Seq<ir::Node>) -> bool {
    forall|k: int| 0 <= k < nodes.len() ==> !ir_not(#[trigger] &nodes[k])
}

/// An IR whose class shapes are all two-character classes' has no `[^c]`
/// node ([`no_not`]): `[^c]`'s needs its own shape.
pub proof fn lemma_seq_no_not(ir: &ir::Ir)
    requires
        pair_shapes(ir.class_shapes@),
        shapes_ok(ir.nodes@, ir.class_shapes@),
    ensures
        no_not(ir.nodes@),
{
    let n = ir.nodes@;
    let s = ir.class_shapes@;
    assert forall|j: int| 0 <= j < n.len() implies !ir_not(#[trigger] &n[j]) by {
        if ir_not(&n[j]) {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0.spec_index() == j && not_shape(s[i].1);
            assert(pair_shape(s[i].1));
        }
    }
}

/// A node of a sequence with repeats, an item or a repeat of one, reads
/// as its own token: it is no `\d`, nor `[^c]`.
pub proof fn lemma_rseq_inode_tok(ir: &ir::Ir, k: int)
    requires
        0 <= k < ir.nodes@.len(),
        ir_sitem(&ir.nodes@[k]) || ir_rep_at(ir, k),
        no_not(ir.nodes@),
    ensures
        inode_tok(ir.nodes@, k) == node_tok(ir, k),
{
    lemma_ir_dig(&ir.nodes@[k]);
    lemma_ntok(ir.nodes@[k]);
    if ir_rep_at(ir, k) {
        lemma_ir_dig(&ir.nodes@[k - 1]);
        lemma_ntok(ir.nodes@[k - 1]);
    }
}

/// [`ntok`]'s three cases.
pub proof fn lemma_ntok(node: ir::Node)
    ensures
        ir_dig(&node) ==> ntok(node) == Tok::Class(dig_set()),
        ir_not(&node) ==> ntok(node) == Tok::Class(not_set(not_char(&node))),
        !ir_dig(&node) && !ir_not(&node) ==> ntok(node) == item_tok(node),
{
    reveal(ntok);
    lemma_ir_not(&node);
}

/// No class set of characters below 256 holds [`dig_set`]'s characters:
/// a positive one holds no [`type_mark`], a negated one holds 256.
pub proof fn lemma_low_not_dig(set: &ir::ClassSet)
    requires
        low_set(set),
    ensures
        set_chars(set) != dig_set(),
        !set_chars(set).contains(type_mark()) || set_chars(set).contains(256u32),
{
    broadcast use vstd::iset::lemma_iset_new;

    if ir::covers(set.ranges@, 256) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], 256);
        assert(set.ranges@[k].1 < 256);
    }
    if ir::covers(set.ranges@, type_mark() as int) {
        let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], type_mark() as int);
        assert(set.ranges@[k].1 < 256);
    }
    assert(!dig_set().contains(256u32));
    assert(dig_set().contains(type_mark()));
    if set.negated {
        assert(set_chars(set).contains(256u32));
    } else {
        assert(!set_chars(set).contains(type_mark()));
    }
}

/// A class shape of a pattern of alternatives and groups: a
/// two-character class's ([`pair_shape`]), `\d`'s or `[^c]`'s
/// ([`not_shape`]).
pub open spec fn gshape(s: ir::ClassShape) -> bool {
    pair_shape(s) || s == ir::ClassShape::Type(ast::CharType::Digit) || not_shape(s)
}

/// Every class shape recorded is a [`gshape`].
pub open spec fn gshapes(shapes: Seq<(ir::NodeId, ir::ClassShape)>) -> bool {
    forall|k: int| 0 <= k < shapes.len() ==> gshape(#[trigger] shapes[k].1)
}

/// A sequence's shapes are a pattern of alternatives and groups' too.
pub proof fn lemma_gshapes(shapes: Seq<(ir::NodeId, ir::ClassShape)>)
    requires
        pair_shapes(shapes),
    ensures
        gshapes(shapes),
{
    assert forall|k: int| 0 <= k < shapes.len() implies gshape(#[trigger] shapes[k].1) by {
        assert(pair_shape(shapes[k].1));
    }
}

/// Node `n` is a class of a case pair's characters ([`pair_set`]).
pub open spec fn pair_node(n: ir::Node) -> bool {
    n.kind matches ir::NodeKind::Class(set) && pair_set(set_chars(&*set))
}

/// The class shapes recorded for the nodes `nodes` of a sequence, or of a
/// pattern of alternatives and groups: in node order, at most one a node,
/// each a two-character class's, `\d`'s or `[^c]`'s ([`gshape`]), a
/// case pair's only on a class node of that pair, `\d`'s only on a `\d`
/// node and `[^c]`'s only on a `[^c]` node ([`shape_node`]), every class
/// node of a pair's characters with a case pair's, every `\d` node with
/// `\d`'s and every `[^c]` node with `[^c]`'s.
pub open spec fn shapes_ok(nodes: Seq<ir::Node>, shapes: Seq<(ir::NodeId, ir::ClassShape)>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < shapes.len() ==> (#[trigger] shapes[i]).0.spec_index() < (#[trigger] shapes[j]).0.spec_index()
    &&& forall|i: int| 0 <= i < shapes.len() ==> (#[trigger] shapes[i]).0.spec_index() < nodes.len() && gshape(shapes[i].1)
        && shape_node(nodes, shapes[i])
    &&& forall|k: int| 0 <= k < nodes.len() && #[trigger] pair_node(nodes[k]) ==> exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && partner_shape(shapes[i].1)
    &&& forall|k: int| 0 <= k < nodes.len() && #[trigger] ir_dig(&nodes[k]) ==> exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && shapes[i].1 == ir::ClassShape::Type(
            ast::CharType::Digit,
        )
    &&& forall|k: int| 0 <= k < nodes.len() && #[trigger] ir_not(&nodes[k]) ==> exists|i: int|
        0 <= i < shapes.len() && (#[trigger] shapes[i]).0.spec_index() == k && not_shape(shapes[i].1)
}

/// The character of a literal class item.
pub open spec fn item_char(it: ast::ClassItem) -> u32 {
    match it {
        ast::ClassItem::Literal(ch) => ch,
        _ => 0,
    }
}

/// The shape a class item of two characters records
/// (`ClassShape::Literals`): two class characters, case partners only if
/// no [`odd_case`] letters (a class the compiler tests in place).
pub open spec fn pair_shape(s: ir::ClassShape) -> bool {
    s matches ir::ClassShape::Literals { first: a, second: Some(b) } && cls_char(a) && cls_char(b) && (case_partners(a, b)
        ==> !odd_case(a))
}

/// Every class shape recorded is a [`pair_shape`].
pub open spec fn pair_shapes(shapes: Seq<(ir::NodeId, ir::ClassShape)>) -> bool {
    forall|k: int| 0 <= k < shapes.len() ==> pair_shape(#[trigger] shapes[k].1)
}

/// `v` is a character a class item of a sequence holds: printable ASCII
/// but the space, which extended-more mode skips, and the
/// [`cls_meta`] characters.
pub open spec fn cls_char(v: u32) -> bool {
    0x21 <= v <= 0x7e && !cls_meta(v)
}

/// The characters a class item of a sequence does not hold: `\`, `[`,
/// `]`, `-` and `^`, which the class parser reads apart, and `:`, `.`
/// and `=`, which after a pattern's `[` start a POSIX class upstream
/// refuses outside a class. Opaque: only the class parser and the
/// direct emit's class scan read it.
#[verifier::opaque]
pub open spec fn cls_meta(v: u32) -> bool {
    v == 0x5c || v == 0x5b || v == 0x5d || v == 0x2d || v == 0x5e || v == 0x3a || v == 0x2e || v == 0x3d
}

/// What [`cls_char`] excludes, for a reader that needs it.
pub proof fn lemma_cls_char(v: u32)
    ensures
        cls_char(v) ==> {
            &&& 0x21 <= v <= 0x7e
            &&& v != 0x5c && v != 0x5b && v != 0x5d && v != 0x2d && v != 0x5e && v != 0x3a && v != 0x2e && v != 0x3d
        },
{
    reveal(cls_meta);
}

/// The literal class item `it` is the character `c`, or the range `it`
/// holds it.
pub open spec fn item_has(it: ast::ClassItem, c: int) -> bool {
    match it {
        ast::ClassItem::Literal(ch) => ch as int == c,
        ast::ClassItem::Range { first, last } => first as int <= c <= last as int,
        _ => false,
    }
}

/// `c` is a character of one of the first `n` items of a class, its
/// literals and ranges.
pub open spec fn class_has(items: Seq<ast::ClassItem>, n: int, c: int) -> bool {
    exists|j: int| 0 <= j < n && #[trigger] item_has(items[j], c)
}

/// One more item: its characters, if it is a literal or a range, join
/// the first `n` items' characters.
pub proof fn lemma_class_has_step(items: Seq<ast::ClassItem>, n: int, c: int)
    requires
        0 <= n < items.len(),
    ensures
        class_has(items, n + 1, c) == (class_has(items, n, c) || item_has(items[n], c)),
{
    if class_has(items, n + 1, c) {
        let j = choose|j: int| 0 <= j < n + 1 && #[trigger] item_has(items[j], c);
        if j < n {
            assert(class_has(items, n, c));
        }
    }
    if class_has(items, n, c) {
        let j = choose|j: int| 0 <= j < n && #[trigger] item_has(items[j], c);
        assert(0 <= j < n + 1);
    }
    if item_has(items[n], c) {
        assert(0 <= n < n + 1 && item_has(items[n], c));
    }
}

/// The items of a class hold two characters or more.
pub open spec fn two_chars(items: Seq<ast::ClassItem>) -> bool {
    exists|x: int, y: int| x != y && class_has(items, items.len() as int, x) && class_has(items, items.len() as int, y)
}

/// The characters of a class's literal and range items.
pub open spec fn class_members(items: Seq<ast::ClassItem>) -> ISet<u32> {
    ISet::new(|c: u32| class_has(items, items.len() as int, c as int))
}

/// The characters a class of `items` holds, `negated` or not: its
/// items' ([`class_members`]), or every other.
pub open spec fn class_view_of(items: Seq<ast::ClassItem>, negated: bool) -> ISet<u32> {
    ISet::new(|c: u32| class_has(items, items.len() as int, c as int) != negated)
}

/// The items of a class item of a sequence, `negated` or not: class
/// characters and ranges of them ([`good_item`]), not one character
/// alone, two characters alone in a positive class only if they are no
/// case partners, and two characters or more in a negated one
/// ([`two_chars`]).
pub open spec fn cls_good(items: Seq<ast::ClassItem>, negated: bool) -> bool {
    &&& items.len() >= 1
    &&& negated ==> two_chars(items)
    &&& forall|k: int| 0 <= k < items.len() ==> good_item(#[trigger] items[k])
    &&& !(items.len() == 1 && items[0] is Literal)
    &&& !negated && items.len() == 2 && items[0] is Literal && items[1] is Literal && case_partners(
        item_char(items[0]),
        item_char(items[1]),
    ) ==> !odd_case(item_char(items[0]))
    &&& !negated && !(items.len() == 2 && items[0] is Literal && items[1] is Literal) ==> !pair_set(
        class_view_of(items, negated),
    )
}

/// An AST class item of a sequence: a class of class characters
/// ([`cls_char`]) and ranges of them, positive or negated ([`cls_good`]), parsed outside
/// UTF.
pub open spec fn ast_class(node: &ast::Node) -> bool {
    &&& node.kind matches ast::NodeKind::Class(c) && cls_good(c.items@, c.negated)
    &&& node.options.compile & opt::UTF == 0
}

/// An AST item of a sequence: a literal character from 0x20 to 0x7f,
/// `.`, or a class item ([`ast_class`]) parsed with no `CASELESS`; one
/// parsed with `CASELESS` is outside UTF and UCP.
pub open spec fn ast_item(node: &ast::Node) -> bool {
    &&& (node.kind matches ast::NodeKind::Literal(c) && 0x20 <= c < 0x80) || node.kind is Dot || ast_class(node)
    &&& node.kind is Class ==> node.options.compile & opt::CASELESS == 0
    &&& node.options.compile & opt::CASELESS != 0 ==> node.options.compile & opt::UTF == 0 && node.options.compile & opt::UCP
        == 0
}

/// An AST item ([`ast_item`]) that, if it is a class, is not two code
/// units long: the IR node it lowers to keeps its span, and
/// auto-possessification reads a class two units long as a type escape
/// such as `\d` ([`ir_sitem`]).
pub open spec fn ast_sitem(node: &ast::Node) -> bool {
    &&& ast_item(node)
    &&& node.kind is Class ==> !(node.span.end >= node.span.start && node.span.end - node.span.start == 2)
}

/// `\d` as the parser makes it of a pattern of alternatives and groups:
/// its type, two code units long, outside UTF and UCP and without
/// `CASELESS`.
pub open spec fn ast_dig(node: &ast::Node) -> bool {
    &&& node.kind == ast::NodeKind::CharType(ast::CharType::Digit)
    &&& ast_dig_rest(node)
}

/// [`ast_dig`] but for the node's kind. Opaque: most proofs need only
/// the kind, and [`lemma_ast_dig`] gives the rest.
#[verifier::opaque]
pub open spec fn ast_dig_rest(node: &ast::Node) -> bool {
    &&& node.span.end >= node.span.start && node.span.end - node.span.start == 2
    &&& node.options.compile & opt::UTF == 0
    &&& node.options.compile & opt::UCP == 0
    &&& node.options.compile & opt::CASELESS == 0
}

/// What [`ast_dig`] says; no item of a sequence is `\d`, nor any node
/// that is no type escape.
pub proof fn lemma_ast_dig(node: &ast::Node)
    ensures
        ast_dig(node) <==> {
            &&& node.kind == ast::NodeKind::CharType(ast::CharType::Digit)
            &&& node.span.end >= node.span.start && node.span.end - node.span.start == 2
            &&& node.options.compile & opt::UTF == 0
            &&& node.options.compile & opt::UCP == 0
            &&& node.options.compile & opt::CASELESS == 0
        },
        ast_sitem(node) ==> !ast_dig(node),
        !(node.kind is CharType) ==> !ast_dig(node),
{
    reveal(ast_dig_rest);
}

/// A class of one literal item, negated: `[^c]`'s kind.
pub open spec fn not_class(c: ast::Class) -> bool {
    c.negated && c.items@.len() == 1 && c.items@[0] is Literal
}

/// `[^c]` as the parser makes it of a pattern of alternatives and groups
/// ([`not_at`]): a negated class of one class character ([`cls_char`]),
/// four code units long, outside UTF and without `CASELESS`.
pub open spec fn ast_not(node: &ast::Node) -> bool {
    &&& node.kind matches ast::NodeKind::Class(c) && not_class(c)
    &&& ast_not_rest(node)
}

/// [`ast_not`] but for the node's kind. Opaque: most proofs need only
/// the kind, and [`lemma_ast_not`] gives the rest.
#[verifier::opaque]
pub open spec fn ast_not_rest(node: &ast::Node) -> bool {
    &&& node.kind matches ast::NodeKind::Class(c) && cls_char(item_char(c.items@[0]))
    &&& node.span.end >= node.span.start && node.span.end - node.span.start == 4
    &&& node.options.compile & opt::UTF == 0
    &&& node.options.compile & opt::CASELESS == 0
}

/// What [`ast_not`] says; no item of a sequence is `[^c]`, nor `\d`, nor
/// any node that is no class.
pub proof fn lemma_ast_not(node: &ast::Node)
    ensures
        ast_not(node) <==> {
            &&& node.kind matches ast::NodeKind::Class(c) && not_class(c) && cls_char(item_char(c.items@[0]))
            &&& node.span.end >= node.span.start && node.span.end - node.span.start == 4
            &&& node.options.compile & opt::UTF == 0
            &&& node.options.compile & opt::CASELESS == 0
        },
        ast_sitem(node) ==> !ast_not(node),
        !(node.kind is Class) ==> !ast_not(node),
        ast_not(node) ==> !ast_dig(node),
{
    reveal(ast_not_rest);
}

/// An AST item of a pattern of alternatives and groups: one of a
/// sequence ([`ast_sitem`]), `\d` ([`ast_dig`]) or `[^c]` ([`ast_not`]).
pub open spec fn ast_gitem(node: &ast::Node) -> bool {
    ast_sitem(node) || ast_dig(node) || ast_not(node)
}

/// An AST anchor of a pattern of alternatives and groups: `^` or `$`,
/// outside `MULTILINE`.
pub open spec fn ast_anc(node: &ast::Node) -> bool {
    &&& node.kind matches ast::NodeKind::Assertion(a) && (a is StartLine || a is EndLine)
    &&& node.options.compile & opt::MULTILINE == 0
}

/// The IR anchor an AST anchor ([`ast_anc`]) lowers to: `^` the start of
/// the subject, `$` its end, or before a newline that ends it but under
/// `DOLLAR_ENDONLY`.
pub open spec fn ast_anc_of(node: ast::Node) -> ir::Anchor {
    if node.kind == ast::NodeKind::Assertion(ast::Assertion::StartLine) {
        ir::Anchor::Circ
    } else {
        ir::Anchor::Dollar { endonly: node.options.compile & opt::DOLLAR_ENDONLY != 0 }
    }
}

/// The [`Tok`] of the IR node an AST item lowers to: a literal by its
/// node's options ([`char_tok`]), `.` by its node's options, a class as
/// its characters, `[^c]` as [`not_set`], `\d` as [`dig_set`].
pub open spec fn ast_item_tok(node: &ast::Node) -> Tok {
    match node.kind {
        ast::NodeKind::Literal(c) => char_tok(c, node.options.compile),
        ast::NodeKind::Dot => tok_of(dot_kind(node.options.compile)),
        ast::NodeKind::Class(c) => if not_class(c) {
            Tok::Class(not_set(item_char(c.items@[0])))
        } else {
            Tok::Class(class_view_of(c.items@, c.negated))
        },
        ast::NodeKind::CharType(ast::CharType::Digit) => Tok::Class(dig_set()),
        _ => Tok::Other,
    }
}

/// The AST is a sequence of items, as the parser makes it: one `Empty`
/// node; one item; or the items in pattern order and then, last, the root
/// `Concat` of all of them. No start-of-pattern items.
pub open spec fn ast_is_seq(a: &ast::Ast) -> bool {
    let r = a.root.spec_index() as int;
    &&& a.nodes@.len() >= 1
    &&& r == a.nodes@.len() - 1
    &&& a.start_items@.len() == 0
    &&& forall|k: int| 0 <= k < r ==> ast_sitem(#[trigger] &a.nodes@[k])
    &&& match &a.nodes@[r].kind {
        ast::NodeKind::Empty => r == 0,
        ast::NodeKind::Concat(items) => {
            &&& r >= 2
            &&& items@.len() == r
            &&& forall|k: int| 0 <= k < r ==> (#[trigger] items@[k]).spec_index() == k
        },
        _ => r == 0 && ast_sitem(&a.nodes@[r]),
    }
}

/// The items of the sequence [`ast_is_seq`] describes, as the [`Tok`]s of
/// the IR nodes they lower to.
pub open spec fn ast_seq_toks(a: &ast::Ast) -> Seq<Tok> {
    let r = a.root.spec_index() as int;
    match &a.nodes@[r].kind {
        ast::NodeKind::Empty => Seq::empty(),
        ast::NodeKind::Concat(_) => Seq::new(r as nat, |k: int| ast_item_tok(&a.nodes@[k])),
        _ => seq![ast_item_tok(&a.nodes@[r])],
    }
}

/// Compile options under which a sequence of items parses item by item:
/// none of UTF, extended mode, automatic callouts, literal mode, the
/// alternative extended class syntax, or `MATCH_LINE`/`MATCH_WORD`; and
/// caseless matching only outside UCP, where a caseless character's other
/// case is the tables' alone.
pub open spec fn seq_options(options: u32, extra: u32) -> bool {
    &&& options & opt::UTF == 0
    &&& options & opt::MATCH_INVALID_UTF == 0
    &&& options & opt::EXTENDED == 0
    &&& options & opt::EXTENDED_MORE == 0
    &&& options & opt::AUTO_CALLOUT == 0
    &&& options & opt::LITERAL == 0
    &&& options & opt::CASELESS != 0 ==> options & opt::UCP == 0
    &&& options & opt::ALT_EXTENDED_CLASS == 0
    &&& extra & crate::parse::xopt::MATCH_LINE == 0
    &&& extra & crate::parse::xopt::MATCH_WORD == 0
}

/// The settings under which a sequence's parse refuses nothing but for
/// want of memory: the option words hold only public bits, `NEVER_UCP`
/// does not meet `UCP`, no Turkish casing (which needs UTF in the 8-bit
/// library), and a known newline convention.
pub open spec fn seq_checks(options: u32, extra: u32, newline: u32) -> bool {
    &&& options & !opt::PUBLIC == 0
    &&& extra & !crate::parse::xopt::PUBLIC == 0
    &&& !(options & opt::UCP != 0 && options & opt::NEVER_UCP != 0)
    &&& extra & crate::parse::xopt::TURKISH_CASING == 0
    &&& 1 <= newline <= 6
}

/// `r` is no error, or a heap failure (`ERROR_HEAP_FAILED`).
pub open spec fn heap_only<T>(r: Result<T, crate::parse::ParseError>) -> bool {
    r matches Err(e) ==> e.code == crate::codes::ERROR_HEAP_FAILED
}

} // verus!

verus! {

// ---- Sequences of items and repeated items ----

/// The counts of a repeat of a sequence: `*`, `+` or `?`.
pub open spec fn rep_counts(min: u32, max: Option<u32>) -> bool {
    ||| ((min == 0 || min == 1) && max is None)
    ||| (min == 0 && max == Some(1u32))
}

/// A class set of a sequence's items: no property test, its ranges in
/// order (`ir::wf`), at least one of them, all below 0x80.
pub open spec fn ascii_set(set: &ir::ClassSet) -> bool {
    &&& set.props@.len() == 0
    &&& ir::wf(set.ranges@)
    &&& set.ranges@.len() > 0
    &&& forall|k: int| 0 <= k < set.ranges@.len() ==> (#[trigger] set.ranges@[k]).1 < 0x80
}

/// An IR node that is an item of a sequence with repeats: an ASCII
/// literal character, caseless or not, `.` either way, or a class of an
/// [`ascii_set`]
/// written as more than two code units (a class two units long is a
/// type escape such as `\d`, which auto-possessification reads as a
/// type).
pub open spec fn ir_sitem(node: &ir::Node) -> bool {
    ||| ir_ascii(&node.kind)
    ||| ir_caseless(&node.kind)
    ||| node.kind is AnyChar
    ||| node.kind is AnyNotNewline
    ||| (node.kind matches ir::NodeKind::Class(set) && ascii_set(&*set) && !(node.span.end >= node.span.start
        && node.span.end - node.span.start == 2))
}

/// Node `k` of `ir` is a repeat of an item of a sequence: a `Repeat`, by
/// `*`, `+` or `?` of any greed ([`rep_counts`]), of the node just
/// before it, an item ([`ir_sitem`]).
pub open spec fn ir_rep_at(ir: &ir::Ir, k: int) -> bool {
    &&& 0 < k < ir.nodes@.len()
    &&& ir.nodes@[k].kind matches ir::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && rep_counts(r.min, r.max)
    &&& ir_sitem(&ir.nodes@[k - 1])
}

/// Node `k` of `ir` is a piece of a sequence: an item, or a repeat of
/// one.
pub open spec fn ir_piece_at(ir: &ir::Ir, k: int) -> bool {
    ||| (0 <= k < ir.nodes@.len() && ir_sitem(&ir.nodes@[k]))
    ||| ir_rep_at(ir, k)
}

/// The pieces of a `Concat` of a sequence: each a piece below the root
/// `r`, in index order, a repeat's item between it and the piece before.
pub open spec fn ir_pieces(ir: &ir::Ir, items: Seq<ir::NodeId>, r: int) -> bool {
    forall|j: int|
        #![trigger items[j]]
        0 <= j < items.len() ==> {
            &&& items[j].spec_index() < r
            &&& ir_piece_at(ir, items[j].spec_index() as int)
            &&& j > 0 ==> items[j - 1].spec_index() < items[j].spec_index()
            &&& j > 0 && ir_rep_at(ir, items[j].spec_index() as int) ==> items[j - 1].spec_index() + 1 < items[j].spec_index()
        }
}

/// The IR is a sequence of pieces, items and repeated items: its root is
/// nothing (`Empty`), one piece, or a `Concat` of two or more
/// ([`ir_pieces`]), and every node below the root is an item or a repeat
/// of one.
pub open spec fn ir_is_rseq(ir: &ir::Ir) -> bool {
    let r = ir.root.spec_index() as int;
    &&& 0 <= r < ir.nodes@.len()
    &&& forall|k: int| 0 <= k < r ==> ir_sitem(#[trigger] &ir.nodes@[k]) || ir_rep_at(ir, k)
    &&& match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => true,
        ir::NodeKind::Concat(items) => items@.len() >= 2 && ir_pieces(ir, items@, r),
        _ => ir_piece_at(ir, r),
    }
}

/// The [`Tok`] of node `k` of `ir`: a repeat's of its item, its counts and
/// greed; any other node's own ([`item_tok`]).
pub open spec fn node_tok(ir: &ir::Ir, k: int) -> Tok {
    match ir.nodes@[k].kind {
        ir::NodeKind::Repeat(r) => Tok::Rep(Box::new(item_tok(ir.nodes@[r.child.spec_index() as int])), r.min, r.max, r.greed),
        _ => item_tok(ir.nodes@[k]),
    }
}

/// The pieces of the sequence [`ir_is_rseq`] describes, as [`Tok`]s.
pub open spec fn ir_rseq_toks(ir: &ir::Ir) -> Seq<Tok> {
    let r = ir.root.spec_index() as int;
    match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => Seq::empty(),
        ir::NodeKind::Concat(items) => Seq::new(items@.len(), |j: int| node_tok(ir, items@[j].spec_index() as int)),
        _ => seq![node_tok(ir, r)],
    }
}

// ---- Auto-possessification of a sequence ----

/// The characters below 256 an item takes part in a match with, for
/// auto-possessification: a character itself, a class its members. Only
/// these two compare (`.` shares a character with every item).
pub open spec fn tok_has(t: Tok, c: u32) -> bool {
    match t {
        Tok::Char(x) => x == c,
        Tok::CharI(x, y) => x == c || y == c,
        Tok::Class(s) => s.contains(c),
        _ => false,
    }
}

/// A token that is a character, caseless or not, or a class: the items
/// [`apart`] compares character by character.
pub open spec fn tok_set(t: Tok) -> bool {
    t is Char || t is CharI || t is Class
}

/// Two items no character below 256 can take part in a match with both,
/// each a character, caseless or not, or a class: upstream's
/// `compare_opcodes()` on the subset.
pub open spec fn apart(a: Tok, b: Tok) -> bool {
    &&& tok_set(a)
    &&& tok_set(b)
    &&& forall|c: u32| c < 256 ==> !(#[trigger] tok_has(a, c) && tok_has(b, c))
}

/// A repeat's item ([`rep_tok`]) holds the characters its item does, and
/// compares as it does.
pub proof fn lemma_rep_tok(t: Tok, compile: u32)
    ensures
        tok_set(rep_tok(t, compile)) == tok_set(t),
        forall|x: u32| #[trigger] tok_has(rep_tok(t, compile), x) == tok_has(t, x),
        forall|a: Tok| #[trigger] apart(a, rep_tok(t, compile)) == apart(a, t),
        (rep_tok(t, compile) is Any) == (t is Any),
        (rep_tok(t, compile) is AnyNl) == (t is AnyNl),
{
    let b = rep_tok(t, compile);
    assert forall|a: Tok| #[trigger] apart(a, b) == apart(a, t) by {
        if apart(a, b) {
            assert forall|x: u32| x < 256 implies !(#[trigger] tok_has(a, x) && tok_has(t, x)) by {
                assert(!(tok_has(a, x) && tok_has(b, x)));
            }
        }
        if apart(a, t) {
            assert forall|x: u32| x < 256 implies !(#[trigger] tok_has(a, x) && tok_has(b, x)) by {
                assert(!(tok_has(a, x) && tok_has(t, x)));
            }
        }
    }
}

/// What follows a repeat of `base`, from piece `i` of `ts` on, lets it be
/// possessive: the end of the pattern for a greedy repeat; an item apart
/// from `base`; or a repeated item apart from it, and when that may
/// repeat no time, what follows it.
pub open spec fn walk_from(ts: Seq<Tok>, base: Tok, greedy: bool, i: int) -> bool
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() {
        match ts[i] {
            Tok::Rep(b, min, _, _) => apart(base, *b) && (min > 0 || walk_from(ts, base, greedy, i + 1)),
            t => apart(base, t),
        }
    } else {
        greedy
    }
}

/// Auto-possessification makes piece `t` of `ts` possessive: a repeat
/// that is not possessive already, not of a fixed count, whose
/// following pieces let it be ([`walk_from`]).
pub open spec fn chosen_at(ts: Seq<Tok>, t: int) -> bool {
    ts[t] matches Tok::Rep(b, min, max, g) && g != ast::Greed::Possessive && max != Some(min) && max != Some(0u32)
        && walk_from(ts, *b, g == ast::Greed::Greedy, t + 1)
}

/// `t` with its greed made possessive, if it is a repeat.
pub open spec fn possessive(t: Tok) -> Tok {
    match t {
        Tok::Rep(b, min, max, _) => Tok::Rep(b, min, max, ast::Greed::Possessive),
        _ => t,
    }
}

/// The pieces `ts` after auto-possessification, when it is `on`: each
/// chosen repeat possessive ([`chosen_at`]).
pub open spec fn possessed(ts: Seq<Tok>, on: bool) -> Seq<Tok> {
    Seq::new(ts.len(), |t: int| if on && chosen_at(ts, t) { possessive(ts[t]) } else { ts[t] })
}

/// The most pieces a sequence with a repeat may have for
/// auto-possessification to decide every repeat: upstream gives the
/// pass 1000 calls, and a sequence's repeat takes one.
pub const POSSESS_MAX: usize = 1000;

} // verus!

verus! {

// ---- The compiler's view of a sequence with repeats ----

/// Node `k` of `ir`, if written caselessly, is no class, and the pattern
/// is outside UCP: a repeated character is then a `CharCaseless`
/// (`caseless_repeat_item`).
pub open spec fn case_node(ir: &ir::Ir, k: int) -> bool {
    ir.nodes@[k].options.compile & opt::CASELESS != 0 ==> !(ir.nodes@[k].kind is Class) && ir.options.compile & opt::UCP == 0
}

/// Node `k` of `ir` repeats an item ([`ir_item`]) below it by `*`, `+`
/// or `?`, of any greed, a caseless one as [`case_node`] says.
pub open spec fn ir_rep_item(ir: &ir::Ir, k: int) -> bool {
    &&& 0 <= k < ir.nodes@.len()
    &&& ir.nodes@[k].kind matches ir::NodeKind::Repeat(r) && r.child.spec_index() < k && ir_item(
        &ir.nodes@[r.child.spec_index() as int].kind,
    ) && rep_counts(r.min, r.max) && case_node(ir, r.child.spec_index() as int)
}

/// Node `k` of `ir` is a piece the compiler takes: an item, or a repeat
/// of one ([`ir_rep_item`]).
pub open spec fn ir_pitem(ir: &ir::Ir, k: int) -> bool {
    (0 <= k < ir.nodes@.len() && ir_item(&ir.nodes@[k].kind)) || ir_rep_item(ir, k)
}

/// Each of `items` names a piece of `ir` ([`ir_pitem`]).
pub open spec fn ir_pitems(ir: &ir::Ir, items: Seq<ir::NodeId>) -> bool {
    forall|k: int| #![trigger items[k]] 0 <= k < items.len() ==> ir_pitem(ir, items[k].spec_index() as int)
}

/// The IR is a sequence of pieces as the compiler reads it: its root is
/// nothing, one piece, or a `Concat` of two or more ([`ir_pitems`]).
pub open spec fn ir_is_pseq(ir: &ir::Ir) -> bool {
    let r = ir.root.spec_index() as int;
    &&& 0 <= r < ir.nodes@.len()
    &&& forall|k: int| 0 <= k < r ==> #[trigger] ir_pitem(ir, k)
    &&& match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => true,
        ir::NodeKind::Concat(items) => items@.len() >= 2 && ir_pitems(ir, items@),
        _ => ir_pitem(ir, r),
    }
}

/// A sequence of items is a sequence of pieces, of the same tokens.
pub proof fn lemma_seq_pseq(ir: &ir::Ir)
    requires
        ir_is_seq(ir),
    ensures
        ir_is_pseq(ir),
        ir_rseq_toks(ir) == ir_seq_toks(ir),
{
    let r = ir.root.spec_index() as int;
    assert forall|k: int| 0 <= k < r implies #[trigger] ir_pitem(ir, k) by {
        assert(ir_item(&ir.nodes@[k].kind));
    }
    if let ir::NodeKind::Concat(items) = &ir.nodes@[r].kind {
        assert forall|k: int| 0 <= k < items@.len() implies ir_pitem(ir, (#[trigger] items@[k]).spec_index() as int) by {
            assert(items@[k].spec_index() < ir.nodes@.len());
        }
        assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir));
    } else if !(ir.nodes@[r].kind is Empty) {
        assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir));
    } else {
        assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir));
    }
}

/// A class of a sequence with repeats is a class item ([`ir_class`]).
pub proof fn lemma_sitem_item(node: &ir::Node)
    requires
        ir_sitem(node),
    ensures
        ir_item(&node.kind),
{
    if let ir::NodeKind::Class(set) = &node.kind {
        assert forall|k: int| 0 <= k < set.ranges@.len() implies (#[trigger] set.ranges@[k]).0 <= set.ranges@[k].1 < 256 by {}
    }
}

/// An item node of a pattern of alternatives and groups is an item node
/// the compiler takes, its token a character just for a literal written
/// with case.
pub proof fn lemma_gitem_item(node: &ir::Node)
    requires
        ir_gitem(node),
    ensures
        ir_item(&node.kind),
        (ntok(*node) is Char) == cased_lit(node),
        !(ntok(*node) is Rep),
{
    lemma_ir_dig(node);
    lemma_ntok(*node);
    if ir_dig(node) {
        if let ir::NodeKind::Class(set) = &node.kind {
            lemma_dig_ranges(&**set);
        }
    } else {
        lemma_sitem_item(node);
    }
}

/// A sequence with repeats ([`ir_is_rseq`]) is a sequence of pieces.
pub proof fn lemma_rseq_pseq(ir: &ir::Ir)
    requires
        ir_is_rseq(ir),
        forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] case_node(ir, k),
    ensures
        ir_is_pseq(ir),
{
    let r = ir.root.spec_index() as int;
    assert forall|k: int| ir_piece_at(ir, k) implies ir_pitem(ir, k) by {
        if 0 <= k < ir.nodes@.len() && ir_sitem(&ir.nodes@[k]) {
            lemma_sitem_item(&ir.nodes@[k]);
        } else {
            lemma_sitem_item(&ir.nodes@[k - 1]);
            assert(case_node(ir, k - 1));
        }
    }
    assert forall|k: int| 0 <= k < r implies #[trigger] ir_pitem(ir, k) by {
        assert(ir_sitem(&ir.nodes@[k]) || ir_rep_at(ir, k));
        assert(ir_piece_at(ir, k));
    }
    if let ir::NodeKind::Concat(items) = &ir.nodes@[r].kind {
        assert forall|k: int| 0 <= k < items@.len() implies ir_pitem(ir, (#[trigger] items@[k]).spec_index() as int) by {
            assert(ir_piece_at(ir, items@[k].spec_index() as int));
        }
    }
}

} // verus!

verus! {

// ---- The AST of a sequence with repeats ----

/// The greed of a repeat written with greed `g`, under the compile
/// options `compile`: `UNGREEDY` swaps greedy and lazy.
pub open spec fn rep_greed(g: ast::Greed, compile: u32) -> ast::Greed {
    if compile & opt::UNGREEDY != 0 {
        match g {
            ast::Greed::Greedy => ast::Greed::Lazy,
            ast::Greed::Lazy => ast::Greed::Greedy,
            ast::Greed::Possessive => ast::Greed::Possessive,
        }
    } else {
        g
    }
}

/// Node `k` of `nodes` repeats the item just before it ([`ast_sitem`])
/// by `*`, `+` or `?`, of any greed.
pub open spec fn nodes_rep_at(nodes: Seq<ast::Node>, k: int) -> bool {
    &&& 0 < k < nodes.len()
    &&& nodes[k].kind matches ast::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && rep_counts(r.min, r.max)
    &&& ast_sitem(&nodes[k - 1])
}

/// [`nodes_rep_at`] of a pattern of alternatives and groups: the item an
/// [`ast_gitem`].
pub open spec fn gnodes_rep_at(nodes: Seq<ast::Node>, k: int) -> bool {
    &&& 0 < k < nodes.len()
    &&& nodes[k].kind matches ast::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && rep_counts(r.min, r.max)
    &&& ast_gitem(&nodes[k - 1])
}

/// Node `k` of `a` repeats the item just before it ([`nodes_rep_at`]).
pub open spec fn ast_rep_at(a: &ast::Ast, k: int) -> bool {
    nodes_rep_at(a.nodes@, k)
}

/// Where piece `j` of a root's `items` starts: at the first node, or
/// just after the piece before it.
pub open spec fn piece_start(items: Seq<ast::NodeId>, j: int) -> int {
    if j <= 0 {
        0
    } else {
        items[j - 1].spec_index() as int + 1
    }
}

/// Piece `j` of a root's `items` is the node of `nodes` it names alone, an
/// item, or that node's item and then it, a repeat.
pub open spec fn nodes_piece(nodes: Seq<ast::Node>, items: Seq<ast::NodeId>, j: int) -> bool {
    let s = piece_start(items, j);
    let e = items[j].spec_index() as int;
    ||| (e == s && e < nodes.len() && ast_sitem(&nodes[e]))
    ||| (e == s + 1 && nodes_rep_at(nodes, e))
}

/// Piece `j` of a root's `items` is a piece of `a` ([`nodes_piece`]).
pub open spec fn ast_piece(a: &ast::Ast, items: Seq<ast::NodeId>, j: int) -> bool {
    nodes_piece(a.nodes@, items, j)
}

/// How many nodes the AST has before its pieces: one for a `(?i)`
/// ([`opt_pre`]), the option setting at node 0; else none.
pub open spec fn ast_pre(a: &ast::Ast) -> int {
    if a.nodes@.len() > 0 && a.nodes@[0].kind is SetOptions {
        1
    } else {
        0
    }
}

/// The AST is a sequence of pieces, items and repeated items, as the
/// parser makes it, after a `(?i)` if the pattern has one, node 0
/// ([`ast_pre`]): the option setting alone, or one `Empty` node; one
/// piece, an item, or an item and then its repeat; or the pieces' nodes
/// in pattern order and then, last, the root `Concat` of the option
/// setting, if any, and the pieces, each named by its last node. No
/// start-of-pattern items.
pub open spec fn ast_is_rseq(a: &ast::Ast) -> bool {
    let r = a.root.spec_index() as int;
    let s = ast_pre(a);
    &&& a.nodes@.len() >= 1
    &&& r == a.nodes@.len() - 1
    &&& a.start_items@.len() == 0
    &&& forall|k: int| s <= k < r ==> ast_sitem(#[trigger] &a.nodes@[k]) || ast_rep_at(a, k)
    &&& match &a.nodes@[r].kind {
        ast::NodeKind::Empty => r == 0,
        ast::NodeKind::SetOptions(_) => r == 0,
        ast::NodeKind::Concat(items) => {
            &&& items@.len() >= 2
            &&& piece_start(items@, items@.len() as int) == r
            &&& s == 1 ==> items@[0].spec_index() == 0
            &&& forall|j: int| s <= j < items@.len() ==> #[trigger] ast_piece(a, items@, j)
        },
        _ => (r == 0 && ast_sitem(&a.nodes@[0])) || (r == 1 && ast_rep_at(a, 1)),
    }
}

/// The [`Tok`] of the IR node AST node `k` lowers to: a repeat's of its
/// item, its counts and its greed with `UNGREEDY` applied; any other
/// node's as an item ([`ast_item_tok`]).
pub open spec fn ast_node_tok(a: &ast::Ast, k: int) -> Tok {
    nodes_tok(a.nodes@, k)
}

/// [`ast_node_tok`] of node `k` of `nodes`.
pub open spec fn nodes_tok(nodes: Seq<ast::Node>, k: int) -> Tok {
    match nodes[k].kind {
        ast::NodeKind::Repeat(r) => Tok::Rep(
            Box::new(rep_tok(ast_item_tok(&nodes[r.child.spec_index() as int]), nodes[r.child.spec_index() as int].options.compile)),
            r.min,
            r.max,
            rep_greed(r.greed, nodes[k].options.compile),
        ),
        _ => ast_item_tok(&nodes[k]),
    }
}

/// The pieces of the sequence [`ast_is_rseq`] describes, as the
/// [`Tok`]s of the IR nodes they lower to.
pub open spec fn ast_rseq_toks(a: &ast::Ast) -> Seq<Tok> {
    let r = a.root.spec_index() as int;
    let s = ast_pre(a);
    match &a.nodes@[r].kind {
        ast::NodeKind::Empty => Seq::empty(),
        ast::NodeKind::SetOptions(_) => Seq::empty(),
        ast::NodeKind::Concat(items) => Seq::new(
            (items@.len() - s) as nat,
            |j: int| ast_node_tok(a, items@[j + s].spec_index() as int),
        ),
        _ => seq![ast_node_tok(a, r)],
    }
}

/// A sequence of items is a sequence of pieces, of the same tokens.
pub proof fn lemma_ast_seq_rseq(a: &ast::Ast)
    requires
        ast_is_seq(a),
    ensures
        ast_is_rseq(a),
        ast_pre(a) == 0,
        ast_rseq_toks(a) == ast_seq_toks(a),
        forall|k: int| 0 <= k < a.nodes@.len() ==> !(#[trigger] a.nodes@[k].kind is Repeat),
{
    let r = a.root.spec_index() as int;
    if r > 0 {
        assert(ast_sitem(&a.nodes@[0]));
    }
    assert(ast_pre(a) == 0);
    if let ast::NodeKind::Concat(items) = &a.nodes@[r].kind {
        assert forall|j: int| 0 <= j < items@.len() implies #[trigger] ast_piece(a, items@, j) by {
            if j > 0 {
                assert(items@[j - 1].spec_index() == j - 1);
            }
            assert(items@[j].spec_index() == j);
        }
        assert(items@[items@.len() - 1].spec_index() == r - 1);
        assert(ast_rseq_toks(a) =~= ast_seq_toks(a)) by {
            assert forall|j: int| 0 <= j < items@.len() implies items@[j].spec_index() == j by {}
        }
    } else {
        assert(ast_rseq_toks(a) =~= ast_seq_toks(a));
    }
}

/// A sequence of pieces with no repeat node is a sequence of items
/// ([`ir_is_seq`]), of the same tokens.
pub proof fn lemma_rseq_seq(ir: &ir::Ir)
    requires
        ir_is_rseq(ir),
        forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Repeat),
    ensures
        ir_is_seq(ir),
        ir_rseq_toks(ir) == ir_seq_toks(ir),
{
    let r = ir.root.spec_index() as int;
    assert forall|k: int| 0 <= k < r implies ir_item(&(#[trigger] ir.nodes@[k]).kind) by {
        assert(!(ir.nodes@[k].kind is Repeat));
        lemma_sitem_item(&ir.nodes@[k]);
    }
    match &ir.nodes@[r].kind {
        ir::NodeKind::Empty => {
            assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir));
        },
        ir::NodeKind::Concat(items) => {
            assert forall|k: int| 0 <= k < items@.len() implies {
                &&& (#[trigger] items@[k]).spec_index() < ir.nodes@.len()
                &&& ir_item(&ir.nodes@[items@[k].spec_index() as int].kind)
            } by {
                let i = items@[k].spec_index() as int;
                assert(ir_piece_at(ir, i));
                assert(!(ir.nodes@[i].kind is Repeat));
                lemma_sitem_item(&ir.nodes@[i]);
            }
            assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir)) by {
                assert forall|j: int| 0 <= j < items@.len() implies !(#[trigger] ir.nodes@[items@[j].spec_index() as int].kind is Repeat) by {
                    assert(ir_piece_at(ir, items@[j].spec_index() as int));
                }
            }
        },
        _ => {
            assert(!(ir.nodes@[r].kind is Repeat));
            lemma_sitem_item(&ir.nodes@[r]);
            assert(ir_rseq_toks(ir) =~= ir_seq_toks(ir));
        },
    }
}

/// Each piece of `items` ends after the one before it, the option
/// setting before them, if any.
proof fn lemma_items_inc(a: &ast::Ast, items: Seq<ast::NodeId>, i: int, j: int)
    requires
        0 <= i < j < items.len(),
        ast_pre(a) <= 1,
        forall|t: int| ast_pre(a) <= t < items.len() ==> #[trigger] ast_piece(a, items, t),
    ensures
        items[i].spec_index() < items[j].spec_index(),
    decreases j - i,
{
    assert(ast_piece(a, items, j));
    if i + 1 < j {
        lemma_items_inc(a, items, i, j - 1);
    }
}

/// The items of a sequence's root `Concat` are its option setting, if
/// any, node 0, and its pieces' last nodes, in order, below the root; the
/// node after each is no repeat.
#[verifier::spinoff_prover]
pub proof fn lemma_rseq_items(a: &ast::Ast)
    requires
        ast_is_rseq(a),
        a.nodes@[a.root.spec_index() as int].kind is Concat,
    ensures
        ({
            let r = a.root.spec_index() as int;
            let items = a.nodes@[r].kind->Concat_0@;
            &&& forall|j: int| 0 <= j < items.len() ==> piece_start(items, j) <= (#[trigger] items[j]).spec_index() < r
            &&& forall|i: int, j: int| 0 <= i < j < items.len() ==> (#[trigger] items[i]).spec_index() < (#[trigger] items[j]).spec_index()
            &&& forall|j: int| 0 <= j < items.len() ==> !(a.nodes@[(#[trigger] items[j]).spec_index() as int + 1].kind is Repeat)
        }),
{
    lemma_rseq_items_inc(a);
    lemma_rseq_items_below(a);
    lemma_rseq_items_next(a);
}

/// [`lemma_rseq_items`]'s order: each item's index is below the next's.
/// Each of its three facts is a lemma of its own, so that this one's
/// pairs are not in the others' contexts.
#[verifier::spinoff_prover]
proof fn lemma_rseq_items_inc(a: &ast::Ast)
    requires
        ast_is_rseq(a),
        a.nodes@[a.root.spec_index() as int].kind is Concat,
    ensures
        ({
            let items = a.nodes@[a.root.spec_index() as int].kind->Concat_0@;
            forall|i: int, j: int| 0 <= i < j < items.len() ==> (#[trigger] items[i]).spec_index() < (#[trigger] items[j]).spec_index()
        }),
{
    let items = a.nodes@[a.root.spec_index() as int].kind->Concat_0@;
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies (#[trigger] items[i]).spec_index() < (#[trigger] items[j]).spec_index() by {
        lemma_items_inc(a, items, i, j);
    }
}

/// [`lemma_rseq_items`]'s bounds: each item lies from its piece's start
/// to below the root.
#[verifier::spinoff_prover]
proof fn lemma_rseq_items_below(a: &ast::Ast)
    requires
        ast_is_rseq(a),
        a.nodes@[a.root.spec_index() as int].kind is Concat,
    ensures
        ({
            let r = a.root.spec_index() as int;
            let items = a.nodes@[r].kind->Concat_0@;
            forall|j: int| 0 <= j < items.len() ==> piece_start(items, j) <= (#[trigger] items[j]).spec_index() < r
        }),
{
    let r = a.root.spec_index() as int;
    let s = ast_pre(a);
    let items = a.nodes@[r].kind->Concat_0@;
    let m = items.len() as int;
    assert forall|j: int| 0 <= j < items.len() implies piece_start(items, j) <= (#[trigger] items[j]).spec_index() < r by {
        if j >= s {
            assert(ast_piece(a, items, j));
        }
        if j < m - 1 {
            lemma_items_inc(a, items, j, m - 1);
        }
        assert(ast_piece(a, items, m - 1));
    }
}

/// [`lemma_rseq_items`]'s last fact: the node after each item is no
/// repeat.
#[verifier::spinoff_prover]
proof fn lemma_rseq_items_next(a: &ast::Ast)
    requires
        ast_is_rseq(a),
        a.nodes@[a.root.spec_index() as int].kind is Concat,
    ensures
        ({
            let items = a.nodes@[a.root.spec_index() as int].kind->Concat_0@;
            forall|j: int| 0 <= j < items.len() ==> !(a.nodes@[(#[trigger] items[j]).spec_index() as int + 1].kind is Repeat)
        }),
{
    // The pieces' starts alone, not what a class item is.
    hide(cls_good);
    let r = a.root.spec_index() as int;
    let items = a.nodes@[r].kind->Concat_0@;
    let m = items.len() as int;
    lemma_rseq_items_below(a);
    assert forall|j: int| 0 <= j < items.len() implies !(a.nodes@[(#[trigger] items[j]).spec_index() as int + 1].kind is Repeat) by {
        let k = items[j].spec_index() as int + 1;
        if j + 1 < m {
            assert(ast_piece(a, items, j + 1));
            assert(piece_start(items, j + 1) == k);
        } else {
            assert(k == r);
        }
    }
}

/// A sequence's AST has no group.
pub proof fn lemma_rseq_no_group(a: &ast::Ast)
    requires
        ast_is_rseq(a),
    ensures
        forall|k: int| 0 <= k < a.nodes@.len() ==> !(#[trigger] a.nodes@[k].kind is Group),
        forall|k: int| 0 <= k < a.nodes@.len() ==> !(#[trigger] a.nodes@[k].kind is Alternation),
{
    let r = a.root.spec_index() as int;
    assert forall|k: int| 0 <= k < a.nodes@.len() implies !(#[trigger] a.nodes@[k].kind is Group) && !(a.nodes@[k].kind is Alternation) by {
        if ast_pre(a) <= k < r {
            assert(ast_sitem(&a.nodes@[k]) || ast_rep_at(a, k));
        } else if r == 1 && !(a.nodes@[r].kind is Concat) && !(a.nodes@[r].kind is Empty) {
            assert(ast_rep_at(a, 1));
        }
    }
}

/// The AST node that IR node `k` of a sequence's lowering is made from:
/// node `k` past the option setting, if any ([`ast_pre`]); or, for the
/// `Empty` node of a pattern that is an option setting alone, the root.
pub open spec fn ir_src(a: &ast::Ast, k: int) -> int {
    if k + ast_pre(a) < a.nodes@.len() {
        k + ast_pre(a)
    } else {
        a.nodes@.len() - 1
    }
}

/// What lowering makes of a sequence of pieces `a` ([`ast_is_rseq`]):
/// a sequence of pieces of the same tokens, with no groups, names,
/// limits or flags; the AST's options, for the pattern and node by node
/// (each IR node's from the AST node it is made from, [`ir_src`]); a
/// repeat node just where the AST has one; and the newline and `\R`
/// conventions given. The option setting lowers to no node.
pub open spec fn rseq_lowered(ir: &ir::Ir, a: &ast::Ast, newline: u32, bsr: u32) -> bool {
    &&& ir_is_rseq(ir)
    &&& ir_rseq_toks(ir) == ast_rseq_toks(a)
    &&& ir_seq_facts(ir)
    &&& ir.options == a.options
    &&& ir.newline == newline
    &&& ir.bsr == bsr
    &&& ir.nodes@.len() + ast_pre(a) <= a.nodes@.len() || ir.nodes@.len() == 1
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> (#[trigger] ir.nodes@[k]).options == a.nodes@[ir_src(a, k)].options
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> ((#[trigger] ir.nodes@[k]).kind is Repeat) == (a.nodes@[ir_src(a, k)].kind is Repeat)
    &&& forall|k: int| 0 <= k < ir.nodes@.len() && (#[trigger] ir.nodes@[k]).kind is Class ==> a.nodes@[ir_src(a, k)].kind is Class
}

/// The AST's option setting, if any, is the `(?i)` of `text`, the
/// pattern lowering reads: it has no `J` (`PCRE2_JCHANGED`).
pub open spec fn pre_text(a: &ast::Ast, text: Seq<u8>) -> bool {
    ast_pre(a) == 1 ==> i_setting(text, a.nodes@[0].span.start as int)
}

/// The option setting whose `(` is at `st` of `text` is `(?i)`: its
/// letters are `i` alone.
pub open spec fn i_setting(text: Seq<u8>, st: int) -> bool {
    &&& 0 <= st
    &&& st + 3 < text.len()
    &&& text[st + 2] == 0x69
    &&& text[st + 3] == 0x29
}

/// A sequence of items lowered as a sequence of pieces is a sequence of
/// items of the same tokens.
pub proof fn lemma_lowered_seq(ir: &ir::Ir, a: &ast::Ast, newline: u32, bsr: u32)
    requires
        ast_is_seq(a),
        rseq_lowered(ir, a, newline, bsr),
    ensures
        ir_is_seq(ir),
        ir_seq_toks(ir) == ast_seq_toks(a),
{
    lemma_ast_seq_rseq(a);
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies !(#[trigger] ir.nodes@[k].kind is Repeat) by {
        assert(!(a.nodes@[ir_src(a, k)].kind is Repeat));
    }
    lemma_rseq_seq(ir);
}

// ---- The patterns of a sequence with repeats ----

/// The code unit value `v` is a quantifier of a sequence: `*`, `+` or
/// `?`.
pub open spec fn quant_unit(v: u32) -> bool {
    v == 0x2a || v == 0x2b || v == 0x3f
}

/// The least count of the quantifier `v`: one for `+`, else none.
pub open spec fn quant_min(v: u32) -> u32 {
    if v == 0x2b {
        1
    } else {
        0
    }
}

/// The most count of the quantifier `v`: one for `?`, else no most.
pub open spec fn quant_max(v: u32) -> Option<u32> {
    if v == 0x3f {
        Some(1)
    } else {
        None
    }
}

/// The item at `i` of `p` is repeated: a quantifier follows it.
pub open spec fn quant_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    let q = i + tok_len(p, i);
    0 <= q < p.len() && quant_unit(p[q].spec_value())
}

/// The quantifier after the item at `i` has a greed suffix: `?` makes
/// it lazy, `+` possessive.
pub open spec fn suffix_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    let q = i + tok_len(p, i) + 1;
    &&& quant_at(p, i)
    &&& q < p.len()
    &&& (p[q].spec_value() == 0x3f || p[q].spec_value() == 0x2b)
}

/// The greed the piece at `i` is written with.
pub open spec fn pat_greed<U: CodeUnit>(p: Seq<U>, i: int) -> ast::Greed {
    if suffix_at(p, i) {
        if p[i + tok_len(p, i) + 1].spec_value() == 0x3f {
            ast::Greed::Lazy
        } else {
            ast::Greed::Possessive
        }
    } else {
        ast::Greed::Greedy
    }
}

/// How many code units the piece at `i` takes: its item's, then its
/// quantifier and suffix, if any.
pub open spec fn piece_len<U: CodeUnit>(p: Seq<U>, i: int) -> int {
    tok_len(p, i) + (if quant_at(p, i) {
        1int
    } else {
        0int
    }) + (if suffix_at(p, i) {
        1int
    } else {
        0int
    })
}

/// The code units of `p` from `i` on are a sequence of pieces: each an
/// item ([`item_at`]), repeated or not.
pub open spec fn rseq_from<U: CodeUnit>(p: Seq<U>, i: int) -> bool
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        item_at(p, i) && rseq_from(p, i + piece_len(p, i))
    } else {
        i == p.len()
    }
}

/// `p` opens with the option setting `(?i)`: its pieces match
/// caselessly.
pub open spec fn opt_pre<U: CodeUnit>(p: Seq<U>) -> bool {
    &&& p.len() >= 4
    &&& p[0].spec_value() == 0x28
    &&& p[1].spec_value() == 0x3f
    &&& p[2].spec_value() == 0x69
    &&& p[3].spec_value() == 0x29
}

/// Where the pieces of `p` start: after its `(?i)`, if it has one
/// ([`opt_pre`]).
pub open spec fn pre_len<U: CodeUnit>(p: Seq<U>) -> int {
    if opt_pre(p) {
        4
    } else {
        0
    }
}

/// The compile options the pieces of `p` are written under, the caller's
/// being `compile`: `CASELESS` added by a `(?i)` ([`opt_pre`]).
pub open spec fn pre_opts<U: CodeUnit>(p: Seq<U>, compile: u32) -> u32 {
    if opt_pre(p) {
        compile | opt::CASELESS
    } else {
        compile
    }
}

/// `p` is a sequence of pieces ([`rseq_from`]), after a `(?i)` if it
/// has one ([`pre_len`]).
pub open spec fn rseq_pattern<U: CodeUnit>(p: Seq<U>) -> bool {
    rseq_from(p, pre_len(p))
}

/// The [`Tok`]s of the pieces of `p` under the caller's compile options
/// `compile`: those its `(?i)`, if any, leaves them ([`pre_opts`]).
pub open spec fn pat_otoks<U: CodeUnit>(p: Seq<U>, compile: u32) -> Seq<Tok> {
    pat_rtoks(p, pre_len(p), pre_opts(p, compile))
}

/// The pieces of `p` are no more than its code units.
pub proof fn lemma_pat_otoks_len<U: CodeUnit>(p: Seq<U>, compile: u32)
    ensures
        pat_otoks(p, compile).len() <= p.len(),
{
    lemma_pat_rtoks_len(p, pre_len(p), pre_opts(p, compile));
}

/// A pattern whose first unit starts a piece has no `(?i)`.
pub proof fn lemma_no_pre<U: CodeUnit>(p: Seq<U>)
    requires
        rseq_from(p, 0) || seq_from(p, 0),
    ensures
        !opt_pre(p),
        pre_len(p) == 0,
        forall|c: u32| #[trigger] pre_opts(p, c) == c,
{
}

/// Options that keep a sequence one with `CASELESS` added keep it one
/// without.
pub proof fn lemma_pre_options<U: CodeUnit>(p: Seq<U>, compile: u32, extra: u32)
    requires
        seq_options(pre_opts(p, compile), extra),
    ensures
        seq_options(compile, extra),
        pre_opts(p, compile) & !opt::CASELESS == compile & !opt::CASELESS,
        pre_opts(p, compile) & opt::UCP == compile & opt::UCP,
        pre_opts(p, compile) & opt::CASELESS != 0 ==> compile & opt::UCP == 0,
{
    if opt_pre(p) {
        let o = compile;
        assert((o | 8) & 0x0002_0000 == o & 0x0002_0000) by (bit_vector);
        assert((o | 8) & 0x0008_0000 == 0 ==> o & 0x0008_0000 == 0) by (bit_vector);
        assert((o | 8) & 0x0400_0000 == 0 ==> o & 0x0400_0000 == 0) by (bit_vector);
        assert((o | 8) & 0x80 == 0 ==> o & 0x80 == 0) by (bit_vector);
        assert((o | 8) & 0x0100_0000 == 0 ==> o & 0x0100_0000 == 0) by (bit_vector);
        assert((o | 8) & 4 == 0 ==> o & 4 == 0) by (bit_vector);
        assert((o | 8) & 0x0200_0000 == 0 ==> o & 0x0200_0000 == 0) by (bit_vector);
        assert((o | 8) & 0x0002_0000 == 0 ==> o & 0x0002_0000 == 0) by (bit_vector);
        assert((o | 8) & 0x0800_0000 == 0 ==> o & 0x0800_0000 == 0) by (bit_vector);
        assert((o | 8) & 8 != 0) by (bit_vector);
        assert((o | 8) & !8u32 == o & !8u32) by (bit_vector);
    }
}

/// The [`Tok`] of the piece at `i` under the compile options `compile`:
/// a repeat of its item's, by its quantifier, with its greed, `UNGREEDY`
/// applied; or its item's.
pub open spec fn pat_rtok<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> Tok {
    if quant_at(p, i) {
        let v = p[i + tok_len(p, i)].spec_value();
        Tok::Rep(Box::new(rep_tok(pat_tok(p, i, compile), compile)), quant_min(v), quant_max(v), rep_greed(pat_greed(p, i), compile))
    } else {
        pat_tok(p, i, compile)
    }
}

/// The [`Tok`]s of the pieces of `p` from `i` on, in order.
pub open spec fn pat_rtoks<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> Seq<Tok>
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        seq![pat_rtok(p, i, compile)] + pat_rtoks(p, i + piece_len(p, i), compile)
    } else {
        Seq::empty()
    }
}

/// The pieces of `p` from `i` on are no more than its code units.
pub proof fn lemma_pat_rtoks_len<U: CodeUnit>(p: Seq<U>, i: int, compile: u32)
    requires
        0 <= i,
    ensures
        pat_rtoks(p, i, compile).len() <= if i < p.len() { p.len() - i } else { 0 },
    decreases p.len() - i,
{
    if i < p.len() {
        lemma_cls_run(p, cls_from(p, i));
        lemma_pat_rtoks_len(p, i + piece_len(p, i), compile);
    }
}

/// A sequence of items is a sequence of pieces, none repeated, of the
/// same tokens.
pub proof fn lemma_seq_rseq_pat<U: CodeUnit>(p: Seq<U>, i: int, compile: u32)
    requires
        0 <= i,
        seq_from(p, i),
    ensures
        rseq_from(p, i),
        pat_rtoks(p, i, compile) == pat_toks(p, i, compile),
        forall|j: int| 0 <= j < pat_toks(p, i, compile).len() ==> !(#[trigger] pat_toks(p, i, compile)[j] is Rep),
    decreases p.len() - i,
{
    if i < p.len() {
        let n = i + tok_len(p, i);
        lemma_cls_run(p, cls_from(p, i));
        assert(seq_from(p, n));
        assert(!quant_at(p, i)) by {
            if n < p.len() {
                assert(item_at(p, n));
                lemma_cls_run(p, cls_from(p, n));
            }
        }
        lemma_seq_rseq_pat(p, n, compile);
        let ts = pat_toks(p, i, compile);
        assert(ts == seq![pat_tok(p, i, compile)] + pat_toks(p, n, compile));
        assert forall|j: int| 0 <= j < ts.len() implies !(#[trigger] ts[j] is Rep) by {
            if j > 0 {
                assert(ts[j] == pat_toks(p, n, compile)[j - 1]);
            }
        }
    }
}

/// The items of a sequence of pieces none of which is repeated are its
/// nodes in order: it is a sequence of items ([`ast_is_seq`]), of the
/// same tokens.
pub proof fn lemma_rseq_ast_seq(a: &ast::Ast)
    requires
        ast_is_rseq(a),
        ast_pre(a) == 0,
        forall|j: int| 0 <= j < ast_rseq_toks(a).len() ==> !(#[trigger] ast_rseq_toks(a)[j] is Rep),
    ensures
        ast_is_seq(a),
        ast_seq_toks(a) == ast_rseq_toks(a),
{
    let r = a.root.spec_index() as int;
    let ts = ast_rseq_toks(a);
    match &a.nodes@[r].kind {
        ast::NodeKind::Concat(citems) => {
            let items = citems@;
            assert forall|j: int| 0 <= j < items.len() implies items[j].spec_index() == piece_start(items, j) by {
                assert(ast_piece(a, items, j));
                assert(!(ts[j] is Rep));
            }
            lemma_items_index(a, items, items.len() as int);
            assert forall|k: int| 0 <= k < r implies ast_sitem(#[trigger] &a.nodes@[k]) by {
                assert(items[k].spec_index() == k);
                assert(ast_piece(a, items, k));
            }
            assert(ast_seq_toks(a) =~= ast_rseq_toks(a)) by {
                assert forall|k: int| 0 <= k < r implies #[trigger] items[k].spec_index() == k && !(a.nodes@[k].kind is Repeat) by {
                    assert(ast_piece(a, items, k));
                }
            }
        },
        ast::NodeKind::Empty => {
            assert(ast_seq_toks(a) =~= ast_rseq_toks(a));
        },
        _ => {
            assert(!(ts[0] is Rep));
            assert(ast_seq_toks(a) =~= ast_rseq_toks(a));
        },
    }
}

/// Pieces that each start where they end name the nodes in order.
proof fn lemma_items_index(a: &ast::Ast, items: Seq<ast::NodeId>, t: int)
    requires
        0 <= t <= items.len(),
        forall|j: int| 0 <= j < items.len() ==> items[j].spec_index() == piece_start(items, j),
    ensures
        forall|j: int| 0 <= j < t ==> (#[trigger] items[j]).spec_index() == j,
    decreases t,
{
    if t > 0 {
        lemma_items_index(a, items, t - 1);
        assert(items[t - 1].spec_index() == piece_start(items, t - 1));
        if t > 1 {
            assert(items[t - 2].spec_index() == t - 2);
        }
    }
}

// ---- Pieces and repeats, for the direct emit's proof ----

/// One of `ts` is a repeat.
pub open spec fn toks_rep(ts: Seq<Tok>) -> bool {
    exists|j: int| 0 <= j < ts.len() && #[trigger] ts[j] is Rep
}

/// Auto-possessification changes repeats only: `possessed` keeps the
/// length, and each piece that is no repeat, and keeps each repeat one.
pub proof fn lemma_possessed_frame(ts: Seq<Tok>, on: bool)
    ensures
        possessed(ts, on).len() == ts.len(),
        forall|k: int| 0 <= k < ts.len() && !(ts[k] is Rep) ==> #[trigger] possessed(ts, on)[k] == ts[k],
        forall|k: int| 0 <= k < ts.len() ==> (#[trigger] possessed(ts, on)[k] is Rep) == (ts[k] is Rep),
        !toks_rep(ts) ==> possessed(ts, on) == ts,
{
    assert forall|k: int| 0 <= k < ts.len() && !(ts[k] is Rep) implies #[trigger] possessed(ts, on)[k] == ts[k] by {}
    if !toks_rep(ts) {
        assert forall|k: int| 0 <= k < ts.len() implies #[trigger] possessed(ts, on)[k] == ts[k] by {
            assert(!(ts[k] is Rep));
        }
        assert(possessed(ts, on) =~= ts);
    }
}

/// What follows a repeat of `.` never lets it be possessive but the end
/// of the pattern, for a greedy one.
pub proof fn lemma_walk_dot(ts: Seq<Tok>, base: Tok, greedy: bool, i: int)
    requires
        base is Any || base is AnyNl,
        0 <= i <= ts.len(),
    ensures
        walk_from(ts, base, greedy, i) == (i == ts.len() && greedy),
{
}

/// The nodes of a sequence of pieces are at most two a piece, the root,
/// and the option setting if any.
pub proof fn lemma_rseq_nodes(a: &ast::Ast)
    requires
        ast_is_rseq(a),
    ensures
        a.nodes@.len() <= 2 * ast_rseq_toks(a).len() + 1 + ast_pre(a),
        ast_pre(a) <= 1,
{
    let r = a.root.spec_index() as int;
    if let ast::NodeKind::Concat(citems) = &a.nodes@[r].kind {
        let items = citems@;
        lemma_piece_starts(a, items, items.len() as int);
    }
}

/// The first `t` pieces of `items`, the option setting among them if
/// any, take at most two nodes each but the option setting, one.
proof fn lemma_piece_starts(a: &ast::Ast, items: Seq<ast::NodeId>, t: int)
    requires
        0 <= t <= items.len(),
        ast_pre(a) == 1 ==> items.len() > 0 && items[0].spec_index() == 0,
        forall|j: int| ast_pre(a) <= j < items.len() ==> #[trigger] ast_piece(a, items, j),
    ensures
        t >= ast_pre(a) ==> piece_start(items, t) <= 2 * t - ast_pre(a),
    decreases t,
{
    if t > 0 {
        lemma_piece_starts(a, items, t - 1);
        if t - 1 >= ast_pre(a) {
            assert(ast_piece(a, items, t - 1));
        }
    }
}

/// Every node below piece `t`'s start is in one of the pieces before it.
proof fn lemma_piece_cover(a: &ast::Ast, items: Seq<ast::NodeId>, t: int, k: int)
    requires
        0 <= k < piece_start(items, t),
        t <= items.len(),
    ensures
        exists|j: int| 0 <= j < t && piece_start(items, j) <= k <= (#[trigger] items[j]).spec_index(),
    decreases t,
{
    if t > 0 {
        if k >= piece_start(items, t - 1) {
            assert(0 <= t - 1 < t && piece_start(items, t - 1) <= k <= items[t - 1].spec_index());
        } else {
            lemma_piece_cover(a, items, t - 1, k);
            let j = choose|j: int| 0 <= j < t - 1 && piece_start(items, j) <= k <= (#[trigger] items[j]).spec_index();
            assert(0 <= j < t && piece_start(items, j) <= k <= items[j].spec_index());
        }
    }
}

/// A sequence of pieces with a repeat node has a repeated piece.
pub proof fn lemma_ast_rep_tok(a: &ast::Ast, k: int)
    requires
        ast_is_rseq(a),
        0 <= k < a.nodes@.len(),
        a.nodes@[k].kind is Repeat,
    ensures
        toks_rep(ast_rseq_toks(a)),
{
    let r = a.root.spec_index() as int;
    let ts = ast_rseq_toks(a);
    let s = ast_pre(a);
    match &a.nodes@[r].kind {
        ast::NodeKind::Concat(citems) => {
            let items = citems@;
            assert(k < r);
            assert(k >= s);
            assert(ast_sitem(&a.nodes@[k]) || ast_rep_at(a, k));
            lemma_piece_cover(a, items, items.len() as int, k);
            let j = choose|j: int| 0 <= j < items.len() && piece_start(items, j) <= k <= (#[trigger] items[j]).spec_index();
            assert(j >= s);
            assert(ast_piece(a, items, j));
            assert(items[j].spec_index() == k);
            assert(ts[j - s] is Rep);
        },
        ast::NodeKind::Empty => {},
        ast::NodeKind::SetOptions(_) => {},
        _ => {
            if k < r {
                assert(ast_sitem(&a.nodes@[k]) || ast_rep_at(a, k));
            }
            assert(ts[0] is Rep);
        },
    }
}

} // verus!

verus! {

// ---- Alternatives and non-capturing groups ----

/// An element of a pattern of alternatives and groups, as the program
/// reads it: a piece ([`Tok`]), the `(` that opens a group (`true` for a
/// capturing one, `(...)`; `false` for `(?:`), an `|` between
/// alternatives, a group's `)` (`true` for the `)?` of an optional group,
/// `(?:...)?` or `(...)?`), or an anchor, `^` or `$` (its IR anchor,
/// [`anc_at`]).
// Specification only, as [`Tok`].
#[allow(missing_debug_implementations)]
pub enum GTok {
    P(Tok),
    Open(bool),
    Bar,
    Close(bool),
    A(crate::ir::Anchor),
}

/// A non-capturing group opens at `i`: `(?:`.
pub open spec fn open_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 2 < p.len()
    &&& p[i].spec_value() == 0x28
    &&& p[i + 1].spec_value() == 0x3f
    &&& p[i + 2].spec_value() == 0x3a
}

/// A capturing group opens at `i`: a `(` with neither `?` nor `*` after
/// it.
pub open spec fn cap_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    &&& 0 <= i
    &&& i + 1 < p.len()
    &&& p[i].spec_value() == 0x28
    &&& p[i + 1].spec_value() != 0x3f
    &&& p[i + 1].spec_value() != 0x2a
}

/// An `|` is at `i`.
pub open spec fn bar_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    0 <= i < p.len() && p[i].spec_value() == 0x7c
}

/// A `)` is at `i`.
pub open spec fn close_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    0 <= i < p.len() && p[i].spec_value() == 0x29
}

/// A `?` is at `i`: just after a group's `)`, it makes the group
/// optional.
pub open spec fn qmark_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    0 <= i < p.len() && p[i].spec_value() == 0x3f
}

/// Where the comments ([`cmt_at`]) from `i` on end: `i` itself when none
/// starts there.
pub open spec fn cskip<U: CodeUnit>(p: Seq<U>, i: int) -> int
    decreases p.len() - i,
{
    if 0 <= i < p.len() && cmt_at(p, i) {
        cskip(p, cmt_end(p, i))
    } else {
        i
    }
}

/// [`cskip`] is at or past where it starts.
pub proof fn lemma_cskip_ge<U: CodeUnit>(p: Seq<U>, i: int)
    ensures
        cskip(p, i) >= i,
    decreases p.len() - i,
{
    if 0 <= i < p.len() && cmt_at(p, i) {
        lemma_cskip_ge(p, cmt_end(p, i));
    }
}

/// An anchor is at `i`: `^` as the pattern's first code unit past the
/// comments it starts with ([`cskip`]), or `$` as its last.
pub open spec fn anc_at<U: CodeUnit>(p: Seq<U>, i: int) -> bool {
    ||| (i == cskip(p, 0) && 0 <= i < p.len() && p[i].spec_value() == 0x5e)
    ||| (0 <= i && i + 1 == p.len() && p[i].spec_value() == 0x24)
}

/// The IR anchor of the anchor at `i` ([`anc_at`]) under the compile
/// options `compile`, as [`ast_anc_of`] reads its node.
pub open spec fn pat_anc<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> ir::Anchor {
    if p[i].spec_value() == 0x5e {
        ir::Anchor::Circ
    } else {
        ir::Anchor::Dollar { endonly: compile & opt::DOLLAR_ENDONLY != 0 }
    }
}

/// The code units of `p` from `i` on end a pattern of alternatives and
/// groups, the groups `cs` being open at `i` (outermost first, `true` for
/// a capturing one) and `fresh` when `i` starts an alternative: pieces
/// ([`gitem_at`], repeated or not), `(?:`, `(`, `|` and `)`, every
/// alternative of one piece or more, every group closed, none nested more
/// than `lim` deep, each unrepeated or made optional by a `?`
/// ([`qmark_at`]); anchors
/// ([`anc_at`]), unrepeated; and comments ([`cmt_at`]), which are none of
/// these.
pub open spec fn gfrom<U: CodeUnit>(p: Seq<U>, i: int, cs: Seq<bool>, fresh: bool, lim: int) -> bool
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        if open_at(p, i) {
            cs.len() + 1 <= lim && gfrom(p, i + 3, cs.push(false), true, lim)
        } else if cap_at(p, i) {
            cs.len() + 1 <= lim && gfrom(p, i + 1, cs.push(true), true, lim)
        } else if bar_at(p, i) {
            !fresh && gfrom(p, i + 1, cs, true, lim)
        } else if close_at(p, i) {
            &&& !fresh
            &&& cs.len() > 0
            &&& if qmark_at(p, i + 1) {
                gfrom(p, i + 2, cs.drop_last(), false, lim)
            } else {
                gfrom(p, i + 1, cs.drop_last(), false, lim)
            }
        } else if cmt_at(p, i) {
            gfrom(p, cmt_end(p, i), cs, fresh, lim)
        } else if anc_at(p, i) {
            gfrom(p, i + 1, cs, false, lim)
        } else {
            gitem_at(p, i) && gfrom(p, i + piece_len(p, i), cs, false, lim)
        }
    } else {
        i == p.len() && cs.len() == 0 && !fresh
    }
}

/// `p` is a pattern of alternatives and groups ([`gfrom`] its start),
/// its groups nested at most `lim` deep.
pub open spec fn gpattern<U: CodeUnit>(p: Seq<U>, lim: int) -> bool {
    gfrom(p, 0, Seq::empty(), true, lim)
}

/// The elements of `p` from `i` on, in order, its pieces written under
/// the compile options `compile`.
pub open spec fn pat_gtoks<U: CodeUnit>(p: Seq<U>, i: int, compile: u32) -> Seq<GTok>
    decreases p.len() - i,
{
    if 0 <= i < p.len() {
        if open_at(p, i) {
            seq![GTok::Open(false)] + pat_gtoks(p, i + 3, compile)
        } else if cap_at(p, i) {
            seq![GTok::Open(true)] + pat_gtoks(p, i + 1, compile)
        } else if bar_at(p, i) {
            seq![GTok::Bar] + pat_gtoks(p, i + 1, compile)
        } else if close_at(p, i) {
            if qmark_at(p, i + 1) {
                seq![GTok::Close(true)] + pat_gtoks(p, i + 2, compile)
            } else {
                seq![GTok::Close(false)] + pat_gtoks(p, i + 1, compile)
            }
        } else if cmt_at(p, i) {
            pat_gtoks(p, cmt_end(p, i), compile)
        } else if anc_at(p, i) {
            seq![GTok::A(pat_anc(p, i, compile))] + pat_gtoks(p, i + 1, compile)
        } else {
            seq![GTok::P(pat_rtok(p, i, compile))] + pat_gtoks(p, i + piece_len(p, i), compile)
        }
    } else {
        Seq::empty()
    }
}

/// AST node `n` is a capturing group the lowering numbers: `(...)` with
/// no name, outside `NO_AUTO_CAPTURE`.
pub open spec fn acap(n: ast::Node) -> bool {
    &&& n.kind matches ast::NodeKind::Group(g) && g.kind matches ast::GroupKind::Capture { name } && name is None
    &&& n.options.compile & opt::NO_AUTO_CAPTURE == 0
}

/// How many of the elements `ts` open a capturing group.
pub open spec fn ncap(ts: Seq<GTok>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        ncap(ts.drop_last()) + if ts.last() == GTok::Open(true) {
            1nat
        } else {
            0nat
        }
    }
}

/// [`ncap`] of two runs of elements one after the other.
pub proof fn lemma_ncap_cat(a: Seq<GTok>, b: Seq<GTok>)
    ensures
        ncap(a + b) == ncap(a) + ncap(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_ncap_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// [`ncap`] of one more element.
pub proof fn lemma_ncap_push(ts: Seq<GTok>, x: GTok)
    ensures
        ncap(ts.push(x)) == ncap(ts) + if x == GTok::Open(true) {
            1nat
        } else {
            0nat
        },
{
    assert(ts.push(x).drop_last() =~= ts);
}

/// [`ncap`] of one element.
pub proof fn lemma_ncap_one(x: GTok)
    ensures
        ncap(seq![x]) == if x == GTok::Open(true) {
            1nat
        } else {
            0nat
        },
{
    assert(seq![x].drop_last() =~= Seq::<GTok>::empty());
    assert(seq![x].last() == x);
    reveal_with_fuel(ncap, 2);
}

/// The capturing groups of the AST subtree of node `k`, read as class
/// `c` ([`gt`]), in the order of their `(`: each group before the groups
/// of its body.
pub open spec fn gcaps(nodes: Seq<ast::Node>, k: int, c: int) -> Seq<int>
    decreases k, c, 0int,
{
    if 0 <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            gcapss(nodes, nodes[k].kind->Alternation_0@, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            gcapss(nodes, nodes[k].kind->Concat_0@, k, 0)
        } else if c >= 1 {
            gcaps(nodes, k, c - 1)
        } else if nodes[k].kind is Group {
            let ch = nodes[k].kind->Group_0.child.spec_index() as int;
            if ch < k {
                (if acap(nodes[k]) {
                    seq![k]
                } else {
                    Seq::empty()
                }) + gcaps(nodes, ch, 2)
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Repeat && agrp(nodes, k) {
            let ch = nodes[k].kind->Repeat_0.child.spec_index() as int;
            (if acap(nodes[ch]) {
                seq![ch]
            } else {
                Seq::empty()
            }) + gcaps(nodes, agch(nodes, k), 2)
        } else {
            Seq::empty()
        }
    } else {
        Seq::empty()
    }
}

/// AST node `k` repeats a group of a body below it: the repeat's child, a
/// `Group`, below `k`, and the group's child below that ([`agch`]).
pub open spec fn agrp(nodes: Seq<ast::Node>, k: int) -> bool {
    let ch = nodes[k].kind->Repeat_0.child.spec_index() as int;
    &&& ch < k
    &&& nodes[ch].kind is Group
    &&& nodes[ch].kind->Group_0.child.spec_index() < ch
}

/// The body of the group that AST node `k`, a repeat, repeats.
pub open spec fn agch(nodes: Seq<ast::Node>, k: int) -> int {
    nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind->Group_0.child.spec_index() as int
}

/// AST node `k` of `nodes` makes the group just before it optional,
/// `(?:...)?` or `(...)?`, greedy, outside `UNGREEDY`.
pub open spec fn gopt_at(nodes: Seq<ast::Node>, k: int) -> bool {
    &&& 0 < k < nodes.len()
    &&& nodes[k].kind matches ast::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && r.min == 0 && r.max == Some(1u32)
        && r.greed == ast::Greed::Greedy
    &&& nodes[k - 1].kind matches ast::NodeKind::Group(g) && (g.kind is NonCapture || acap(nodes[k - 1]))
    &&& nodes[k].options.compile & opt::UNGREEDY == 0
}

/// The capturing groups of the subtrees `ids` of class `c`, in order;
/// only those below `hi`.
pub open spec fn gcapss(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int) -> Seq<int>
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        let x = ids.last().spec_index() as int;
        gcapss(nodes, ids.drop_last(), hi, c) + if x < hi {
            gcaps(nodes, x, c)
        } else {
            Seq::empty()
        }
    }
}
/// The AST subtree of node `k` of `nodes`, read as class `c`, is one of a
/// pattern of alternatives and groups, its nodes `lo` to `k`, each after
/// the nodes below it: class 0 a piece (an item, a repeat of the item just
/// before it, a group of the body just before it, a non-capturing such
/// group made optional, [`gopt_at`], or an anchor, [`ast_anc`]), class 1
/// an alternative (a piece, or a `Concat` of two or more), class 2 a body
/// (an alternative, or an `Alternation` of two or more).
pub open spec fn gw(nodes: Seq<ast::Node>, k: int, lo: int, c: int) -> bool
    decreases k, c, 0int,
{
    if 0 <= lo <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            let bs = nodes[k].kind->Alternation_0;
            bs@.len() >= 2 && gws(nodes, bs@, lo, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            let items = nodes[k].kind->Concat_0;
            items@.len() >= 2 && gws(nodes, items@, lo, k, 0)
        } else if c >= 1 {
            gw(nodes, k, lo, c - 1)
        } else if nodes[k].kind is Group {
            let g = nodes[k].kind->Group_0;
            k >= 1 && (g.kind is NonCapture || acap(nodes[k])) && g.child.spec_index() == k - 1 && gw(nodes, k - 1, lo, 2)
        } else if nodes[k].kind is Repeat {
            if gopt_at(nodes, k) {
                gw(nodes, k - 1, lo, 0)
            } else {
                lo == k - 1 && gnodes_rep_at(nodes, k)
            }
        } else if nodes[k].kind is Assertion {
            lo == k && ast_anc(&nodes[k])
        } else {
            lo == k && ast_gitem(&nodes[k])
        }
    } else {
        false
    }
}

/// The nodes `ids` are subtrees of class `c` ([`gw`]), one after
/// another: the first from `lo`, each after the one before, the last
/// ending just before `hi`.
pub open spec fn gws(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int) -> bool
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        lo == hi
    } else {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        &&& x + 1 == hi
        &&& 0 <= lo <= s <= x
        &&& gw(nodes, x, s, c)
        &&& gws(nodes, ids.drop_last(), lo, s, c)
    }
}

/// Where the subtree after the nodes `ids` starts, the first of them
/// from `lo`: just after the last, or at `lo` for none.
pub open spec fn gmid(ids: Seq<ast::NodeId>, lo: int) -> int {
    if ids.len() == 0 {
        lo
    } else {
        ids.last().spec_index() as int + 1
    }
}

/// The elements of the AST subtree of node `k`, read as class `c`
/// ([`gw`]): a piece's token; an anchor's IR anchor ([`ast_anc_of`]); a
/// group's body between `Open` and `Close`, `Close(true)` for an optional
/// one; an alternative's pieces in order; a
/// body's alternatives, `Bar` between each two. It reads only the nodes up
/// to `k`.
pub open spec fn gt(nodes: Seq<ast::Node>, k: int, c: int) -> Seq<GTok>
    decreases k, c, 0int,
{
    if 0 <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            gts(nodes, nodes[k].kind->Alternation_0@, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            gts(nodes, nodes[k].kind->Concat_0@, k, 0)
        } else if c >= 1 {
            gt(nodes, k, c - 1)
        } else if nodes[k].kind is Group {
            let ch = nodes[k].kind->Group_0.child.spec_index() as int;
            if ch < k {
                seq![GTok::Open(acap(nodes[k]))] + gt(nodes, ch, 2) + seq![GTok::Close(false)]
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Repeat && nodes[k].kind->Repeat_0.child.spec_index() >= k {
            Seq::empty()
        } else if nodes[k].kind is Repeat && nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Group {
            if agrp(nodes, k) {
                seq![GTok::Open(acap(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int]))] + gt(nodes, agch(nodes, k), 2)
                    + seq![GTok::Close(true)]
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Assertion {
            seq![GTok::A(ast_anc_of(nodes[k]))]
        } else {
            seq![GTok::P(nodes_tok(nodes, k))]
        }
    } else {
        Seq::empty()
    }
}

/// The elements of the subtrees `ids` of class `c`, in order, `Bar`
/// between each two alternatives; only those below `hi`.
pub open spec fn gts(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int) -> Seq<GTok>
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        let x = ids.last().spec_index() as int;
        gts(nodes, ids.drop_last(), hi, c) + (if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        }) + (if x < hi {
            gt(nodes, x, c)
        } else {
            Seq::empty()
        })
    }
}

/// [`gts`] with no bound: the elements of the subtrees `ids` of class
/// `c`, in order, `Bar` between each two alternatives.
pub open spec fn lts(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, c: int) -> Seq<GTok>
    decreases ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        lts(nodes, ids.drop_last(), c) + (if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        }) + gt(nodes, ids.last().spec_index() as int, c)
    }
}

/// The AST is a pattern of alternatives and groups, as the parser makes
/// it: its root, the last node, a body ([`gw`]) of all its nodes; no
/// start-of-pattern items.
pub open spec fn ast_is_gseq(a: &ast::Ast) -> bool {
    let r = a.root.spec_index() as int;
    &&& r == a.nodes@.len() - 1
    &&& a.start_items@.len() == 0
    &&& gw(a.nodes@, r, 0, 2)
}

/// The elements of the pattern [`ast_is_gseq`] describes ([`gt`]).
pub open spec fn ast_gtoks(a: &ast::Ast) -> Seq<GTok> {
    gt(a.nodes@, a.root.spec_index() as int, 2)
}

/// [`gt`] and [`gts`] read only the nodes up to `k`, and below `hi`.
pub proof fn lemma_gt_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, k: int, c: int)
    requires
        0 <= k < nodes.len(),
        k < nodes2.len(),
        forall|e: int| 0 <= e <= k ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gt(nodes2, k, c) == gt(nodes, k, c),
    decreases k, c, 0int,
{
    if 0 <= c <= 2 {
        let kind = nodes[k].kind;
        assert(nodes2[k] == nodes[k]);
        if c == 2 && kind is Alternation {
            lemma_gts_frame(nodes, nodes2, kind->Alternation_0@, k, 1);
        } else if c >= 1 && kind is Concat {
            lemma_gts_frame(nodes, nodes2, kind->Concat_0@, k, 0);
        } else if c >= 1 {
            lemma_gt_frame(nodes, nodes2, k, c - 1);
        } else if kind is Group {
            let ch = kind->Group_0.child.spec_index() as int;
            if ch < k {
                lemma_gt_frame(nodes, nodes2, ch, 2);
            }
        } else if kind is Repeat && kind->Repeat_0.child.spec_index() < k {
            let ch = kind->Repeat_0.child.spec_index() as int;
            assert(nodes2[ch] == nodes[ch]);
            if nodes[ch].kind is Group && agrp(nodes, k) {
                lemma_gt_frame(nodes, nodes2, agch(nodes, k), 2);
            }
        }
    }
}

/// [`gts`] reads only the nodes below `hi`.
pub proof fn lemma_gts_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        0 <= hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gts(nodes2, ids, hi, c) == gts(nodes, ids, hi, c),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        lemma_gts_frame(nodes, nodes2, ids.drop_last(), hi, c);
        if x < hi {
            lemma_gt_frame(nodes, nodes2, x, c);
        }
    }
}

/// [`gw`] reads only the nodes up to `k`.
pub proof fn lemma_gw_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        0 <= k < nodes.len(),
        k < nodes2.len(),
        forall|e: int| 0 <= e <= k ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gw(nodes2, k, lo, c) == gw(nodes, k, lo, c),
    decreases k, c, 0int,
{
    if 0 <= lo <= k && 0 <= c <= 2 {
        let kind = nodes[k].kind;
        assert(nodes2[k] == nodes[k]);
        if c == 2 && kind is Alternation {
            lemma_gws_frame(nodes, nodes2, kind->Alternation_0@, lo, k, 1);
        } else if c >= 1 && kind is Concat {
            lemma_gws_frame(nodes, nodes2, kind->Concat_0@, lo, k, 0);
        } else if c >= 1 {
            lemma_gw_frame(nodes, nodes2, k, lo, c - 1);
        } else if kind is Group {
            if k >= 1 {
                lemma_gw_frame(nodes, nodes2, k - 1, lo, 2);
            }
        } else if kind is Repeat {
            if k >= 1 {
                assert(nodes2[k - 1] == nodes[k - 1]);
                lemma_gw_frame(nodes, nodes2, k - 1, lo, 0);
            }
        }
    }
}

/// [`gws`] reads only the nodes below `hi`.
pub proof fn lemma_gws_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gws(nodes2, ids, lo, hi, c) == gws(nodes, ids, lo, hi, c),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        if x + 1 == hi && 0 <= lo <= s <= x {
            lemma_gw_frame(nodes, nodes2, x, s, c);
            lemma_gws_frame(nodes, nodes2, ids.drop_last(), lo, s, c);
        }
    }
}

/// With every one of `ids` below `hi`, [`gts`] is [`lts`].
pub proof fn lemma_gts_lts(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
    ensures
        gts(nodes, ids, hi, c) == lts(nodes, ids, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < hi by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_gts_lts(nodes, ids.drop_last(), hi, c);
    }
}

/// [`lts`] reads only the nodes below `hi`, every one of `ids` below it.
pub proof fn lemma_lts_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
    ensures
        lts(nodes2, ids, c) == lts(nodes, ids, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < hi by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_lts_frame(nodes, nodes2, ids.drop_last(), hi, c);
        lemma_gt_frame(nodes, nodes2, ids.last().spec_index() as int, c);
    }
}

/// One more subtree: [`lts`] of `ids` and `x`.
pub proof fn lemma_lts_push(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, x: ast::NodeId, c: int)
    ensures
        lts(nodes, ids.push(x), c) == lts(nodes, ids, c) + (if c == 1 && ids.len() > 0 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        }) + gt(nodes, x.spec_index() as int, c),
{
    assert(ids.push(x).drop_last() =~= ids);
}

/// The subtree of a well formed node ([`gw`]) starts at or below it, and
/// a piece is no `Concat` or `Alternation`, an alternative no
/// `Alternation`; a piece, an alternative and a body of a node that is
/// neither are the same, of the same elements.
pub proof fn lemma_gw_class(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        0 <= lo <= k < nodes.len(),
        c == 0 ==> !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation),
        c == 1 ==> !(nodes[k].kind is Alternation),
        c >= 1 && !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation) ==> gw(nodes, k, lo, 0)
            && gt(nodes, k, c) == gt(nodes, k, 0),
        c == 2 && !(nodes[k].kind is Alternation) ==> gw(nodes, k, lo, 1) && gt(nodes, k, 2) == gt(nodes, k, 1),
{
    reveal_with_fuel(gw, 3);
    reveal_with_fuel(gt, 3);
    if c == 2 && !(nodes[k].kind is Alternation) {
        if !(nodes[k].kind is Concat) {
            assert(gw(nodes, k, lo, 1));
        }
    }
}

/// A piece is an alternative and a body, of the same elements.
pub proof fn lemma_piece_up(nodes: Seq<ast::Node>, k: int, lo: int)
    requires
        gw(nodes, k, lo, 0),
    ensures
        gw(nodes, k, lo, 1),
        gw(nodes, k, lo, 2),
        gt(nodes, k, 1) == gt(nodes, k, 0),
        gt(nodes, k, 2) == gt(nodes, k, 0),
{
    lemma_gw_class(nodes, k, lo, 0);
    reveal_with_fuel(gw, 3);
    reveal_with_fuel(gt, 3);
}

/// An alternative is a body, of the same elements.
pub proof fn lemma_alt_up(nodes: Seq<ast::Node>, k: int, lo: int)
    requires
        gw(nodes, k, lo, 1),
    ensures
        gw(nodes, k, lo, 2),
        gt(nodes, k, 2) == gt(nodes, k, 1),
{
    lemma_gw_class(nodes, k, lo, 1);
}

/// A chain ([`gws`]) of `a` and then `b` is a chain of `a` up to where
/// `b`'s starts ([`gmid`]) and a chain of `b` from there, and back.
pub proof fn lemma_gws_split(nodes: Seq<ast::Node>, a: Seq<ast::NodeId>, b: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    ensures
        gws(nodes, a + b, lo, hi, c) == (gws(nodes, a, lo, gmid(a, lo), c) && gws(nodes, b, gmid(a, lo), hi, c)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        if a.len() > 0 {
            assert(gws(nodes, a, lo, hi, c) ==> hi == gmid(a, lo));
        }
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let m = gmid(a, lo);
        lemma_gws_split(nodes, a, b.drop_last(), lo, gmid(b.drop_last(), m), c);
        if b.drop_last().len() == 0 {
            assert(a + b.drop_last() =~= a);
            assert(gmid((a + b).drop_last(), lo) == m);
        } else {
            assert(gmid((a + b).drop_last(), lo) == gmid(b.drop_last(), m));
        }
    }
}

/// The subtrees of a chain ([`gws`]) are its nodes, below `hi`, each
/// from where the ones before it end.
pub proof fn lemma_gws_each(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi
            && gw(nodes, ids[j].spec_index() as int, gmid(ids.subrange(0, j), lo), c),
        lo <= hi,
        ids.len() > 0 ==> lo < hi,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        let s = gmid(d, lo);
        lemma_gws_each(nodes, d, lo, s, c);
        assert forall|j: int| 0 <= j < ids.len() implies (#[trigger] ids[j]).spec_index() < hi
            && gw(nodes, ids[j].spec_index() as int, gmid(ids.subrange(0, j), lo), c) by {
            if j < d.len() {
                assert(ids[j] == d[j]);
                assert(ids.subrange(0, j) =~= d.subrange(0, j));
            } else {
                assert(ids.subrange(0, j) =~= d);
                assert(ids[j] == ids.last());
            }
        }
    }
}

/// A chain ends where it says: the next subtree starts at its end.
pub proof fn lemma_gws_end(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        gmid(ids, lo) == hi,
        lo <= hi,
        ids.len() > 0 ==> 0 <= lo,
{
    lemma_gws_each(nodes, ids, lo, hi, c);
    if ids.len() > 0 {
        lemma_gws_each(nodes, ids, lo, hi, c);
        lemma_gw_class(nodes, ids.last().spec_index() as int, gmid(ids.drop_last(), lo), c);
    }
}

/// A chain of class 1 of nodes that are no `Concat` is a chain of class
/// 0, of the same elements but the `Bar`s.
pub proof fn lemma_gws_pieces(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int)
    requires
        gws(nodes, ids, lo, hi, 1),
        forall|j: int| 0 <= j < ids.len() ==> !(nodes[(#[trigger] ids[j]).spec_index() as int].kind is Concat),
    ensures
        gws(nodes, ids, lo, hi, 0),
        forall|j: int| 0 <= j < ids.len() ==> gt(nodes, (#[trigger] ids[j]).spec_index() as int, 1) == gt(
            nodes,
            ids[j].spec_index() as int,
            0,
        ),
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        let x = ids.last().spec_index() as int;
        let s = gmid(d, lo);
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < d.len() implies !(nodes[(#[trigger] d[j]).spec_index() as int].kind is Concat) by {
            assert(d[j] == ids[j]);
        }
        lemma_gws_pieces(nodes, d, lo, s);
        lemma_gw_class(nodes, x, s, 1);
        assert forall|j: int| 0 <= j < ids.len() implies gt(nodes, (#[trigger] ids[j]).spec_index() as int, 1) == gt(
            nodes,
            ids[j].spec_index() as int,
            0,
        ) by {
            if j < d.len() {
                assert(ids[j] == d[j]);
            }
        }
    }
}

} // verus!

verus! {

/// One more subtree at the end of a chain of class 1: an item or anchor
/// node `x`, the next node.
pub proof fn lemma_gws_push_item(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, x: ast::NodeId, k: int)
    requires
        gws(nodes, ids, 0, k, 1),
        k == nodes.len(),
        nodes2.len() == k + 1,
        nodes2.drop_last() == nodes,
        ast_gitem(&nodes2.last()) || ast_anc(&nodes2.last()),
        x.spec_index() == k,
    ensures
        gws(nodes2, ids.push(x), 0, k + 1, 1),
        ast_gitem(&nodes2.last()) ==> gt(nodes2, k, 0) == seq![GTok::P(ast_item_tok(&nodes2.last()))],
        ast_anc(&nodes2.last()) ==> gt(nodes2, k, 0) == seq![GTok::A(ast_anc_of(nodes2.last()))],
{
    assert forall|e: int| 0 <= e < k implies #[trigger] nodes2[e] == nodes[e] by {
        assert(nodes2[e] == nodes2.drop_last()[e]);
    }
    assert(nodes2[k] == nodes2.last());
    lemma_ast_dig(&nodes2.last());
    lemma_gws_end(nodes, ids, 0, k, 1);
    lemma_gws_frame(nodes, nodes2, ids, 0, k, 1);
    reveal_with_fuel(gw, 2);
    assert(gw(nodes2, k, k, 1));
    assert(ids.push(x).drop_last() =~= ids);
}

} // verus!

verus! {

/// The subtrees of a chain ([`gws`]) are below its end.
pub proof fn lemma_gws_lt(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
{
    lemma_gws_each(nodes, ids, lo, hi, c);
}

} // verus!

verus! {

/// The last subtree of a chain of class 1, an item node `k - 1`, made
/// the item of a repeat, the next node `x`: the chain of the repeat in
/// its place.
pub proof fn lemma_gws_rep_last(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, x: ast::NodeId, k: int)
    requires
        gws(nodes, ids, 0, k, 1),
        k == nodes.len(),
        ids.len() > 0,
        ids.last().spec_index() == k - 1,
        ast_gitem(&nodes[k - 1]),
        nodes2.len() == k + 1,
        nodes2.drop_last() == nodes,
        gnodes_rep_at(nodes2, k),
        x.spec_index() == k,
    ensures
        gws(nodes2, ids.drop_last().push(x), 0, k + 1, 1),
        gt(nodes2, k, 0) == seq![GTok::P(nodes_tok(nodes2, k))],
        gt(nodes, k - 1, 0) == seq![GTok::P(ast_item_tok(&nodes[k - 1]))],
        gws(nodes, ids.drop_last(), 0, k - 1, 1),
{
    assert forall|e: int| 0 <= e < k implies #[trigger] nodes2[e] == nodes[e] by {
        assert(nodes2[e] == nodes2.drop_last()[e]);
    }
    assert(nodes2[k] == nodes2.last());
    let d = ids.drop_last();
    let s = gmid(d, 0);
    reveal_with_fuel(gw, 2);
    assert(gw(nodes, k - 1, s, 1));
    assert(s == k - 1);
    lemma_gws_frame(nodes, nodes2, d, 0, k - 1, 1);
    assert(gw(nodes2, k, k - 1, 1));
    assert(d.push(x).drop_last() =~= d);
}

/// The last subtree of a chain of class 1, a group `k - 1`, made optional
/// by the repeat `x`, the next node: the chain of the
/// repeat in its place, of the group's elements but its `)`,
/// `Close(true)`.
pub proof fn lemma_gws_opt_last(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, x: ast::NodeId, k: int)
    requires
        gws(nodes, ids, 0, k, 1),
        k == nodes.len(),
        ids.len() > 0,
        ids.last().spec_index() == k - 1,
        nodes2.len() == k + 1,
        nodes2.drop_last() == nodes,
        gopt_at(nodes2, k),
        x.spec_index() == k,
    ensures
        gws(nodes2, ids.drop_last().push(x), 0, k + 1, 1),
        gt(nodes, k - 1, 0).len() >= 1,
        gt(nodes2, k, 0) == gt(nodes, k - 1, 0).drop_last().push(GTok::Close(true)),
{
    assert forall|e: int| 0 <= e < k implies #[trigger] nodes2[e] == nodes[e] by {
        assert(nodes2[e] == nodes2.drop_last()[e]);
    }
    assert(nodes2[k] == nodes2.last());
    let d = ids.drop_last();
    let s = gmid(d, 0);
    assert(gw(nodes, k - 1, s, 1));
    lemma_gw_class(nodes, k - 1, s, 1);
    assert(gw(nodes, k - 1, s, 0));
    lemma_gw_frame(nodes, nodes2, k - 1, s, 0);
    let g = nodes[k - 1].kind->Group_0;
    assert(g.child.spec_index() == k - 2);
    assert(gw(nodes2, k, s, 0));
    reveal_with_fuel(gw, 2);
    assert(gw(nodes2, k, s, 1));
    lemma_gws_frame(nodes, nodes2, d, 0, s, 1);
    assert(d.push(x).drop_last() =~= d);
    lemma_gt_frame(nodes, nodes2, k - 2, 2);
    assert(agrp(nodes2, k) && agch(nodes2, k) == k - 2);
    let b = gt(nodes, k - 2, 2);
    let o = GTok::Open(acap(nodes[k - 1]));
    assert(gt(nodes, k - 1, 0) == seq![o] + b + seq![GTok::Close(false)]);
    assert(gt(nodes2, k, 0) == seq![o] + b + seq![GTok::Close(true)]);
    assert((seq![o] + b + seq![GTok::Close(false)]).drop_last() =~= seq![o] + b);
}

/// The last subtree of a chain of class 1, a repeat node `k - 1`, with
/// another greed: the same chain.
pub proof fn lemma_gws_greed(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, k: int)
    requires
        gws(nodes, ids, 0, k, 1),
        k == nodes.len(),
        ids.len() > 0,
        ids.last().spec_index() == k - 1,
        gnodes_rep_at(nodes, k - 1),
        nodes2.len() == k,
        forall|e: int| 0 <= e < k - 1 ==> #[trigger] nodes2[e] == nodes[e],
        nodes2[k - 1].kind matches ast::NodeKind::Repeat(r) && nodes[k - 1].kind matches ast::NodeKind::Repeat(r0) && r.child == r0.child
            && r.min == r0.min && r.max == r0.max,
    ensures
        gws(nodes2, ids, 0, k, 1),
        gt(nodes2, k - 1, 0) == seq![GTok::P(nodes_tok(nodes2, k - 1))],
        gt(nodes, k - 1, 0) == seq![GTok::P(nodes_tok(nodes, k - 1))],
        gws(nodes, ids.drop_last(), 0, k - 2, 1),
{
    let d = ids.drop_last();
    let s = gmid(d, 0);
    reveal_with_fuel(gw, 2);
    assert(gw(nodes, k - 1, s, 1));
    assert(s == k - 2);
    lemma_gws_frame(nodes, nodes2, d, 0, k - 2, 1);
    assert(nodes2[k - 2] == nodes[k - 2]);
    assert(gw(nodes2, k - 1, k - 2, 1));
}

} // verus!

verus! {

// ---- The IR of a pattern of alternatives and groups ----

/// Node `k` of `nodes` repeats the item just before it ([`ir_gitem`]) by
/// `*`, `+` or `?`, of any greed.
pub open spec fn inodes_rep_at(nodes: Seq<ir::Node>, k: int) -> bool {
    &&& 0 < k < nodes.len()
    &&& nodes[k].kind matches ir::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && rep_counts(r.min, r.max)
    &&& ir_gitem(&nodes[k - 1])
}

/// [`node_tok`] over the nodes alone, an item's [`ntok`].
pub open spec fn inode_tok(nodes: Seq<ir::Node>, k: int) -> Tok {
    match nodes[k].kind {
        ir::NodeKind::Repeat(r) => Tok::Rep(
            Box::new(rep_tok(ntok(nodes[r.child.spec_index() as int]), nodes[r.child.spec_index() as int].options.compile)),
            r.min,
            r.max,
            r.greed,
        ),
        _ => ntok(nodes[k]),
    }
}

/// [`gmid`] of IR ids.
pub open spec fn igmid(ids: Seq<ir::NodeId>, lo: int) -> int {
    if ids.len() == 0 {
        lo
    } else {
        ids.last().spec_index() as int + 1
    }
}

// ---- The IR of a pattern of alternatives and groups, capturing ones too ----

/// The child of an IR group, capturing or not; -1 for any other node.
pub open spec fn igch(kind: ir::NodeKind) -> int {
    match kind {
        ir::NodeKind::Group(ch) => ch.spec_index() as int,
        ir::NodeKind::Capture { child, .. } => child.spec_index() as int,
        _ => -1,
    }
}

/// The number of an IR capturing group; 0 for any other node.
pub open spec fn igroup(kind: ir::NodeKind) -> u32 {
    match kind {
        ir::NodeKind::Capture { group, .. } => group,
        _ => 0,
    }
}

/// IR node `k` of `nodes` makes the group just before it optional: a
/// greedy `?` of a `Group` or a `Capture` ([`gopt_at`] lowered).
pub open spec fn igopt_at(nodes: Seq<ir::Node>, k: int) -> bool {
    &&& 0 < k < nodes.len()
    &&& nodes[k].kind matches ir::NodeKind::Repeat(r) && r.child.spec_index() == k - 1 && r.min == 0 && r.max == Some(1u32)
        && r.greed == ast::Greed::Greedy
    &&& (nodes[k - 1].kind is Group || nodes[k - 1].kind is Capture)
}

/// IR node `k` repeats a group of a body below it: the repeat's child, a
/// `Group` or a `Capture`, below `k`, and the group's child below that
/// ([`igrch`]).
pub open spec fn igrp(nodes: Seq<ir::Node>, k: int) -> bool {
    let ch = nodes[k].kind->Repeat_0.child.spec_index() as int;
    &&& ch < k
    &&& (nodes[ch].kind is Group || nodes[ch].kind is Capture)
    &&& igch(nodes[ch].kind) < ch
}

/// The body of the group that IR node `k`, a repeat, repeats.
pub open spec fn igrch(nodes: Seq<ir::Node>, k: int) -> int {
    igch(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind)
}

/// The IR subtree of node `k` of `nodes`, read as class `c`, is one of a
/// pattern of alternatives and groups, capturing ones too, its nodes `lo`
/// to `k`, as [`gw`] says of an AST: class 0 a piece (an item, a repeat
/// of the item just before it, a group of either kind of the body just
/// before it, a non-capturing such group made optional, [`igopt_at`], or
/// an anchor, [`ir_anc`]), class 1 an alternative, class 2 a body.
pub open spec fn cigw(nodes: Seq<ir::Node>, k: int, lo: int, c: int) -> bool
    decreases k, c, 0int,
{
    if 0 <= lo <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            let bs = nodes[k].kind->Alternation_0;
            bs@.len() >= 2 && cigws(nodes, bs@, lo, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            let items = nodes[k].kind->Concat_0;
            items@.len() >= 2 && cigws(nodes, items@, lo, k, 0)
        } else if c >= 1 {
            cigw(nodes, k, lo, c - 1)
        } else if nodes[k].kind is Group || nodes[k].kind is Capture {
            k >= 1 && igch(nodes[k].kind) == k - 1 && cigw(nodes, k - 1, lo, 2)
        } else if nodes[k].kind is Repeat {
            if igopt_at(nodes, k) {
                cigw(nodes, k - 1, lo, 0)
            } else {
                lo == k - 1 && inodes_rep_at(nodes, k)
            }
        } else if nodes[k].kind is Assertion {
            lo == k && ir_anc(&nodes[k])
        } else {
            lo == k && ir_gitem(&nodes[k])
        }
    } else {
        false
    }
}

/// The IR nodes `ids` are subtrees of class `c` ([`cigw`]), one after
/// another, from `lo` to just before `hi`.
pub open spec fn cigws(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, lo: int, hi: int, c: int) -> bool
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        lo == hi
    } else {
        let x = ids.last().spec_index() as int;
        let s = igmid(ids.drop_last(), lo);
        &&& x + 1 == hi
        &&& 0 <= lo <= s <= x
        &&& cigw(nodes, x, s, c)
        &&& cigws(nodes, ids.drop_last(), lo, s, c)
    }
}

/// The elements of the IR subtree of node `k`, read as class `c`
/// ([`cigw`]), as [`gt`] reads an AST's: a capturing group's `(` is
/// `Open(true)`.
pub open spec fn cigt(nodes: Seq<ir::Node>, k: int, c: int) -> Seq<GTok>
    decreases k, c, 0int,
{
    if 0 <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            cigts(nodes, nodes[k].kind->Alternation_0@, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            cigts(nodes, nodes[k].kind->Concat_0@, k, 0)
        } else if c >= 1 {
            cigt(nodes, k, c - 1)
        } else if nodes[k].kind is Group || nodes[k].kind is Capture {
            let ch = igch(nodes[k].kind);
            if ch < k {
                seq![GTok::Open(nodes[k].kind is Capture)] + cigt(nodes, ch, 2) + seq![GTok::Close(false)]
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Repeat && nodes[k].kind->Repeat_0.child.spec_index() >= k {
            Seq::empty()
        } else if nodes[k].kind is Repeat && (nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Group
            || nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture) {
            if igrp(nodes, k) {
                seq![GTok::Open(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture)] + cigt(
                    nodes,
                    igrch(nodes, k),
                    2,
                ) + seq![GTok::Close(true)]
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Assertion {
            seq![GTok::A(nodes[k].kind->Assertion_0)]
        } else {
            seq![GTok::P(inode_tok(nodes, k))]
        }
    } else {
        Seq::empty()
    }
}

/// The elements of the IR subtrees `ids` of class `c` ([`cigt`]), in
/// order, `Bar` between each two alternatives; only those below `hi`.
pub open spec fn cigts(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, c: int) -> Seq<GTok>
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        let x = ids.last().spec_index() as int;
        cigts(nodes, ids.drop_last(), hi, c) + (if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        }) + (if x < hi {
            cigt(nodes, x, c)
        } else {
            Seq::empty()
        })
    }
}

/// The numbers of the capturing groups of the IR subtree of node `k`,
/// read as class `c` ([`cigt`]), in the order of their `(`.
pub open spec fn igcaps(nodes: Seq<ir::Node>, k: int, c: int) -> Seq<u32>
    decreases k, c, 0int,
{
    if 0 <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            igcapss(nodes, nodes[k].kind->Alternation_0@, k, 1)
        } else if c >= 1 && nodes[k].kind is Concat {
            igcapss(nodes, nodes[k].kind->Concat_0@, k, 0)
        } else if c >= 1 {
            igcaps(nodes, k, c - 1)
        } else if nodes[k].kind is Group || nodes[k].kind is Capture {
            let ch = igch(nodes[k].kind);
            if ch < k {
                (if nodes[k].kind is Capture {
                    seq![igroup(nodes[k].kind)]
                } else {
                    Seq::empty()
                }) + igcaps(nodes, ch, 2)
            } else {
                Seq::empty()
            }
        } else if nodes[k].kind is Repeat && igrp(nodes, k) {
            let ch = nodes[k].kind->Repeat_0.child.spec_index() as int;
            (if nodes[ch].kind is Capture {
                seq![igroup(nodes[ch].kind)]
            } else {
                Seq::empty()
            }) + igcaps(nodes, igrch(nodes, k), 2)
        } else {
            Seq::empty()
        }
    } else {
        Seq::empty()
    }
}

/// The numbers of the capturing groups of the IR subtrees `ids` of class
/// `c`, in order; only those below `hi`.
pub open spec fn igcapss(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, c: int) -> Seq<u32>
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        let x = ids.last().spec_index() as int;
        igcapss(nodes, ids.drop_last(), hi, c) + if x < hi {
            igcaps(nodes, x, c)
        } else {
            Seq::empty()
        }
    }
}

/// The IR is a pattern of alternatives and groups, capturing ones too
/// ([`cigw`]), its root the last node.
pub open spec fn ir_is_cgseq(ir: &ir::Ir) -> bool {
    let r = ir.root.spec_index() as int;
    &&& r == ir.nodes@.len() - 1
    &&& cigw(ir.nodes@, r, 0, 2)
}

/// The elements of the pattern [`ir_is_cgseq`] describes ([`cigt`]).
pub open spec fn ir_cgtoks(ir: &ir::Ir) -> Seq<GTok> {
    cigt(ir.nodes@, ir.root.spec_index() as int, 2)
}

/// Its capturing groups are numbered 1 to `ir.captures` in the order of
/// their `(`.
pub open spec fn ir_numbered(ir: &ir::Ir) -> bool {
    igcaps(ir.nodes@, ir.root.spec_index() as int, 2) == Seq::new(ir.captures as nat, |i: int| (i + 1) as u32)
}
/// IR node `k` of `n` is lowered from AST node `k` of `an`, with its span
/// and options: an item to an item node of its token (a class to a
/// sequence's class set, no `[^c]`'s; `[^c]` to its node, [`ir_not`]); a repeat to a repeat of node `k - 1` with its
/// counts and greed, `UNGREEDY` applied; a `Concat`, an `Alternation` or a
/// `Group` to one of the same nodes.
pub open spec fn glowered(an: Seq<ast::Node>, n: Seq<ir::Node>, k: int) -> bool {
    let a = an[k];
    let i = n[k];
    &&& i.span == a.span
    &&& i.options == a.options
    &&& match a.kind {
        ast::NodeKind::Repeat(rr) => i.kind == ir::NodeKind::Repeat(
            ir::Repeat {
                child: ir::NodeId::spec_new((k - 1) as usize),
                min: rr.min,
                max: rr.max,
                greed: rep_greed(rr.greed, a.options.compile),
            },
        ),
        ast::NodeKind::Concat(items) => i.kind matches ir::NodeKind::Concat(out) && out@.len() == items@.len() && forall|j: int|
            0 <= j < out@.len() ==> (#[trigger] out@[j]).spec_index() == items@[j].spec_index(),
        ast::NodeKind::Alternation(items) => i.kind matches ir::NodeKind::Alternation(out) && out@.len() == items@.len()
            && forall|j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j]).spec_index() == items@[j].spec_index(),
        ast::NodeKind::Group(g) => if acap(a) {
            i.kind matches ir::NodeKind::Capture { child, .. } && child.spec_index() == g.child.spec_index()
        } else {
            i.kind matches ir::NodeKind::Group(ch) && ch.spec_index() == g.child.spec_index()
        },
        ast::NodeKind::CharType(_) => ir_dig(&i),
        ast::NodeKind::Assertion(_) => ast_anc(&a) && i.kind == ir::NodeKind::Assertion(ast_anc_of(a)),
        ast::NodeKind::Class(c) => if not_class(c) {
            ir_not(&i) && not_char(&i) == item_char(c.items@[0])
        } else {
            ir_item(&i.kind) && item_tok(i) == ast_item_tok(&a) && (i.kind matches ir::NodeKind::Class(s) ==> ascii_set(&*s))
                && !ir_not(&i)
        },
        _ => ir_item(&i.kind) && item_tok(i) == ast_item_tok(&a) && (i.kind matches ir::NodeKind::Class(s) ==> ascii_set(&*s)),
    }
}

/// A class node of a class item of a sequence's characters (`items`,
/// `negated`, [`cls_good`]) is no `[^c]`'s: a positive one holds no 256,
/// a negated one lacks two characters or more.
pub proof fn lemma_good_no_not(items: Seq<ast::ClassItem>, negated: bool, node: &ir::Node)
    requires
        cls_good(items, negated),
        node.kind matches ir::NodeKind::Class(set) && set_chars(&*set) == class_view_of(items, negated),
    ensures
        !ir_not(node),
{
    broadcast use vstd::iset::lemma_iset_new;

    lemma_ir_not(node);
    if ir_not(node) {
        let set = node.kind->Class_0;
        let c = set.ranges@[0].0;
        assert(set_chars(&*set).contains(256u32)) by {
            if ir::covers(set.ranges@, 256) {
                let k = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], 256);
                lemma_cls_char(c);
            }
        }
        if !negated {
            assert(class_view_of(items, negated).contains(256u32));
            let j = choose|j: int| 0 <= j < items.len() && #[trigger] item_has(items[j], 256);
            assert(good_item(items[j]));
            lemma_cls_char(item_char(items[j]));
            if let ast::ClassItem::Range { first, last } = items[j] {
                lemma_cls_char(last);
            }
        } else {
            let (x, y) = choose|x: int, y: int| x != y && class_has(items, items.len() as int, x) && class_has(items, items.len() as int, y);
            lemma_class_has_good(items, x);
            lemma_class_has_good(items, y);
            assert(!class_view_of(items, negated).contains(x as u32));
            assert(!class_view_of(items, negated).contains(y as u32));
            assert(!set_chars(&*set).contains(x as u32) && !set_chars(&*set).contains(y as u32));
            assert(ir::covers(set.ranges@, x) && ir::covers(set.ranges@, y));
            let kx = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], x);
            let ky = choose|k: int| 0 <= k < set.ranges@.len() && #[trigger] ir::in_range(set.ranges@[k], y);
            assert(kx == 0 && ky == 0);
        }
    }
}

/// A character of a class item of a sequence's items is printable ASCII.
pub proof fn lemma_class_has_good(items: Seq<ast::ClassItem>, x: int)
    requires
        forall|k: int| 0 <= k < items.len() ==> good_item(#[trigger] items[k]),
        class_has(items, items.len() as int, x),
    ensures
        0x21 <= x <= 0x7e,
{
    let j = choose|j: int| 0 <= j < items.len() && #[trigger] item_has(items[j], x);
    assert(good_item(items[j]));
    match items[j] {
        ast::ClassItem::Literal(ch) => lemma_cls_char(ch),
        ast::ClassItem::Range { first, last } => {
            lemma_cls_char(first);
            lemma_cls_char(last);
        },
        _ => {},
    }
}

} // verus!

verus! {

/// An item node lowered from an AST item ([`glowered`]) is an item of a
/// sequence with repeats ([`ir_sitem`]), of the AST node's token.
pub proof fn lemma_glowered_item(an: Seq<ast::Node>, n: Seq<ir::Node>, k: int)
    requires
        0 <= k < an.len(),
        k < n.len(),
        ast_gitem(&an[k]),
        glowered(an, n, k),
    ensures
        ir_gitem(&n[k]),
        ast_sitem(&an[k]) ==> ir_sitem(&n[k]) && !ir_dig(&n[k]) && !ir_not(&n[k]),
        ast_dig(&an[k]) ==> ir_dig(&n[k]),
        ast_not(&an[k]) ==> ir_not(&n[k]),
        !(n[k].kind is Repeat) && !(n[k].kind is Group) && !(n[k].kind is Capture) && !(n[k].kind is Concat) && !(n[k].kind is Alternation),
        inode_tok(n, k) == nodes_tok(an, k),
        ntok(n[k]) == ast_item_tok(&an[k]),
        ast_sitem(&an[k]) ==> item_tok(n[k]) == ast_item_tok(&an[k]),
        n[k].options == an[k].options,
{
    let a = an[k];
    let i = n[k];
    lemma_ast_dig(&a);
    lemma_ast_not(&a);
    lemma_ir_dig(&i);
    lemma_ir_not(&i);
    lemma_ntok(i);
    if ast_sitem(&a) {
        if let ir::NodeKind::Class(s) = i.kind {
            assert(a.kind is Class);
        }
    }
}

/// The numbers the IR nodes `n` give the capturing groups `xs`, in order.
pub open spec fn gnum(n: Seq<ir::Node>, xs: Seq<int>) -> Seq<u32> {
    xs.map_values(|x: int| igroup(n[x].kind))
}

/// [`gnum`] of two runs one after the other.
pub proof fn lemma_gnum_cat(n: Seq<ir::Node>, a: Seq<int>, b: Seq<int>)
    ensures
        gnum(n, a + b) == gnum(n, a) + gnum(n, b),
{
    assert(gnum(n, a + b) =~= gnum(n, a) + gnum(n, b));
}

/// A subtree whose nodes are lowered one for one ([`glowered`]) is an IR
/// subtree of the same class ([`cigw`]), of the same elements, and its
/// capturing groups' numbers are those of the AST's capturing groups.
pub proof fn lemma_glowered(an: Seq<ast::Node>, n: Seq<ir::Node>, k: int, lo: int, c: int)
    requires
        gw(an, k, lo, c),
        k < n.len(),
        n.len() <= usize::MAX,
        forall|e: int| 0 <= e <= k ==> #[trigger] glowered(an, n, e),
    ensures
        cigw(n, k, lo, c),
        cigt(n, k, c) == gt(an, k, c),
        igcaps(n, k, c) == gnum(n, gcaps(an, k, c)),
    decreases k, c, 0int,
{
    let a = an[k];
    assert(glowered(an, n, k));
    lemma_ast_dig(&a);
    lemma_ir_dig(&n[k]);
    match a.kind {
        ast::NodeKind::Alternation(bs) => {
            let out = n[k].kind->Alternation_0;
            if c == 2 {
                lemma_glowered_chain(an, n, bs@, out@, lo, k, 1);
            } else {
                reveal_with_fuel(gw, 3);
                assert(false);
            }
        },
        ast::NodeKind::Concat(items) => {
            let out = n[k].kind->Concat_0;
            if c >= 1 {
                lemma_glowered_chain(an, n, items@, out@, lo, k, 0);
            } else {
                assert(false);
            }
        },
        ast::NodeKind::Group(g) => {
            if c >= 1 {
                lemma_glowered(an, n, k, lo, c - 1);
            } else {
                lemma_glowered(an, n, k - 1, lo, 2);
                let own: Seq<int> = if acap(a) {
                    seq![k]
                } else {
                    Seq::empty()
                };
                lemma_gnum_cat(n, own, gcaps(an, k - 1, 2));
                if acap(a) {
                    assert(gnum(n, own) =~= seq![igroup(n[k].kind)]);
                } else {
                    assert(gnum(n, own) =~= Seq::<u32>::empty());
                }
            }
        },
        ast::NodeKind::Repeat(rr) => {
            if c >= 1 {
                lemma_glowered(an, n, k, lo, c - 1);
            } else if gopt_at(an, k) {
                // An optional group: its body lowered, the group to a
                // `Group`, the repeat to a greedy `?` of it.
                reveal_with_fuel(gw, 2);
                assert(glowered(an, n, k - 1));
                lemma_glowered(an, n, k - 2, lo, 2);
                ir::NodeId::lemma_index(ir::NodeId::spec_new((k - 1) as usize), (k - 1) as usize);
                assert(rep_greed(rr.greed, a.options.compile) == ast::Greed::Greedy);
                assert(igopt_at(n, k));
                assert(cigw(n, k - 1, lo, 0));
                assert(igrp(n, k) && igrch(n, k) == k - 2);
                let own: Seq<int> = if acap(an[k - 1]) {
                    seq![k - 1]
                } else {
                    Seq::empty()
                };
                lemma_gnum_cat(n, own, gcaps(an, k - 2, 2));
                if acap(an[k - 1]) {
                    assert(gnum(n, own) =~= seq![igroup(n[k - 1].kind)]);
                } else {
                    assert(gnum(n, own) =~= Seq::<u32>::empty());
                }
            } else {
                assert(glowered(an, n, k - 1));
                lemma_glowered_item(an, n, k - 1);
                ir::NodeId::lemma_index(ir::NodeId::spec_new((k - 1) as usize), (k - 1) as usize);
                assert(gnum(n, gcaps(an, k, c)) =~= Seq::<u32>::empty());
            }
        },
        _ => {
            if c >= 1 {
                lemma_glowered(an, n, k, lo, c - 1);
            } else if a.kind is Assertion {
                assert(ir_anc(&n[k]));
                assert(gnum(n, gcaps(an, k, c)) =~= Seq::<u32>::empty());
            } else {
                lemma_glowered_item(an, n, k);
                assert(gnum(n, gcaps(an, k, c)) =~= Seq::<u32>::empty());
            }
        },
    }
}

/// A chain of subtrees lowered one for one is an IR chain of the same
/// ids, of the same elements and capturing groups' numbers.
pub proof fn lemma_glowered_chain(
    an: Seq<ast::Node>,
    n: Seq<ir::Node>,
    ids: Seq<ast::NodeId>,
    out: Seq<ir::NodeId>,
    lo: int,
    hi: int,
    c: int,
)
    requires
        gws(an, ids, lo, hi, c),
        out.len() == ids.len(),
        forall|j: int| 0 <= j < out.len() ==> (#[trigger] out[j]).spec_index() == ids[j].spec_index(),
        hi <= n.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] glowered(an, n, e),
        n.len() <= usize::MAX,
    ensures
        cigws(n, out, lo, hi, c),
        cigts(n, out, hi, c) == gts(an, ids, hi, c),
        igcapss(n, out, hi, c) == gnum(n, gcapss(an, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        assert(gnum(n, gcapss(an, ids, hi, c)) =~= Seq::<u32>::empty());
    } else {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        assert(out.last() == out[out.len() - 1]);
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < out.drop_last().len() implies (#[trigger] out.drop_last()[j]).spec_index()
            == ids.drop_last()[j].spec_index() by {
            assert(out.drop_last()[j] == out[j]);
            assert(ids.drop_last()[j] == ids[j]);
        }
        if ids.len() > 1 {
            assert(out.drop_last().last() == out[out.len() - 2]);
            assert(ids.drop_last().last() == ids[ids.len() - 2]);
        }
        assert(igmid(out.drop_last(), lo) == s);
        lemma_glowered(an, n, x, s, c);
        lemma_glowered_chain(an, n, ids.drop_last(), out.drop_last(), lo, s, c);
        lemma_gws_lt(an, ids.drop_last(), lo, s, c);
        assert forall|j: int| 0 <= j < out.drop_last().len() implies (#[trigger] out.drop_last()[j]).spec_index() < s by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_cigts_hi(n, out.drop_last(), s, hi, c);
        lemma_gts_hi(an, ids.drop_last(), s, hi, c);
        lemma_igcapss_hi(n, out.drop_last(), s, hi, c);
        lemma_gcapss_hi(an, ids.drop_last(), s, hi, c);
        lemma_gnum_cat(n, gcapss(an, ids.drop_last(), hi, c), gcaps(an, x, c));
    }
}

/// [`cigts`] reads only its ids below the bound: any bound above them all
/// gives the same.
pub proof fn lemma_cigts_hi(n: Seq<ir::Node>, ids: Seq<ir::NodeId>, h1: int, h2: int, c: int)
    requires
        h1 <= h2,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < h1,
    ensures
        cigts(n, ids, h1, c) == cigts(n, ids, h2, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < h1 by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_cigts_hi(n, ids.drop_last(), h1, h2, c);
    }
}

/// [`igcapss`] reads only its ids below the bound.
pub proof fn lemma_igcapss_hi(n: Seq<ir::Node>, ids: Seq<ir::NodeId>, h1: int, h2: int, c: int)
    requires
        h1 <= h2,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < h1,
    ensures
        igcapss(n, ids, h1, c) == igcapss(n, ids, h2, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < h1 by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_igcapss_hi(n, ids.drop_last(), h1, h2, c);
    }
}

/// [`gcapss`] reads only its ids below the bound.
pub proof fn lemma_gcapss_hi(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, h1: int, h2: int, c: int)
    requires
        h1 <= h2,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < h1,
    ensures
        gcapss(nodes, ids, h1, c) == gcapss(nodes, ids, h2, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < h1 by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_gcapss_hi(nodes, ids.drop_last(), h1, h2, c);
    }
}

/// [`gts`] reads only its ids below the bound: any bound above them all
/// gives the same.
pub proof fn lemma_gts_hi(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, h1: int, h2: int, c: int)
    requires
        h1 <= h2,
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < h1,
    ensures
        gts(nodes, ids, h1, c) == gts(nodes, ids, h2, c),
{
    lemma_gts_lts(nodes, ids, h1, c);
    assert forall|j: int| 0 <= j < ids.len() implies (#[trigger] ids[j]).spec_index() < h2 by {}
    lemma_gts_lts(nodes, ids, h2, c);
}

} // verus!

verus! {

// ---- Lowering a pattern of alternatives and groups ----

/// Node `k` of `nodes` is a node of a pattern of alternatives and groups,
/// as [`gw`] makes every node of one: an `Alternation` or a `Concat` of
/// two or more nodes below it, a non-capturing group of the node just
/// before it, a repeat of the item just before it, or an item.
pub open spec fn gnode(nodes: Seq<ast::Node>, k: int) -> bool {
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => bs@.len() >= 2 && forall|j: int| 0 <= j < bs@.len() ==> (#[trigger] bs@[j]).spec_index() < k,
        ast::NodeKind::Concat(items) => items@.len() >= 2 && forall|j: int|
            0 <= j < items@.len() ==> (#[trigger] items@[j]).spec_index() < k,
        ast::NodeKind::Group(g) => (g.kind is NonCapture || acap(nodes[k])) && k >= 1 && g.child.spec_index() == k - 1,
        ast::NodeKind::Repeat(_) => gnodes_rep_at(nodes, k) || gopt_at(nodes, k),
        ast::NodeKind::Assertion(_) => ast_anc(&nodes[k]),
        _ => ast_gitem(&nodes[k]),
    }
}

/// Every node of a subtree ([`gw`]) is a [`gnode`].
pub proof fn lemma_gw_nodes(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        forall|e: int| lo <= e <= k ==> #[trigger] gnode(nodes, e),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gws_lt(nodes, bs@, lo, k, 1);
                lemma_gws_nodes(nodes, bs@, lo, k, 1);
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gws_lt(nodes, items@, lo, k, 0);
                lemma_gws_nodes(nodes, items@, lo, k, 0);
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Group(g) => {
            if c >= 1 {
                lemma_gw_nodes(nodes, k, lo, c - 1);
            } else {
                lemma_gw_nodes(nodes, k - 1, lo, 2);
            }
        },
        ast::NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_gw_nodes(nodes, k, lo, c - 1);
            } else if gopt_at(nodes, k) {
                lemma_gw_nodes(nodes, k - 1, lo, 0);
            }
        },
        _ => {
            if c >= 1 {
                lemma_gw_nodes(nodes, k, lo, c - 1);
            }
        },
    }
}

/// Every node of a chain of subtrees ([`gws`]) is a [`gnode`].
pub proof fn lemma_gws_nodes(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        forall|e: int| lo <= e < hi ==> #[trigger] gnode(nodes, e),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        lemma_gw_nodes(nodes, x, s, c);
        lemma_gws_nodes(nodes, ids.drop_last(), lo, s, c);
    }
}

/// Every group of a pattern of alternatives and groups is a
/// non-capturing one.
pub proof fn lemma_gseq_nodes(a: &ast::Ast)
    requires
        ast_is_gseq(a),
    ensures
        forall|e: int| 0 <= e < a.nodes@.len() ==> #[trigger] gnode(a.nodes@, e),
{
    lemma_gw_nodes(a.nodes@, a.root.spec_index() as int, 0, 2);
}

/// What lowering makes of a pattern of alternatives and groups `a`
/// ([`ast_is_gseq`]): such a pattern of the same elements, capturing
/// groups too ([`ir_is_cgseq`]), each node lowered from the AST's node
/// of the same index ([`glowered`]), its capturing groups numbered 1 on
/// in the order of their `(` ([`ir_numbered`]), one for each of the
/// AST's ([`gcaps`]), with no names, limits or flags; the AST's options;
/// and the newline and `\R` conventions given.
pub open spec fn gseq_lowered(ir: &ir::Ir, a: &ast::Ast, newline: u32, bsr: u32) -> bool {
    &&& ir_is_cgseq(ir)
    &&& ir_cgtoks(ir) == ast_gtoks(a)
    &&& ir_gfacts(ir)
    &&& ir.captures as int == gcaps(a.nodes@, a.root.spec_index() as int, 2).len()
    &&& ir_numbered(ir)
    &&& ir.options == a.options
    &&& ir.newline == newline
    &&& ir.bsr == bsr
    &&& ir.nodes@.len() == a.nodes@.len()
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] glowered(a.nodes@, ir.nodes@, k)
}

/// [`ir_seq_facts`] but for the number of capturing groups, and with
/// `\d`'s shape among the class shapes ([`gshapes`]).
pub open spec fn ir_gfacts(ir: &ir::Ir) -> bool {
    &&& ir.names.spec_entries().len() == 0
    &&& ir.limits.heap is None && ir.limits.match_limit is None && ir.limits.depth is None
    &&& !ir.facts.has_lookbehind && !ir.facts.has_cr_or_lf && ir.facts.max_backref == 0
    &&& !ir.facts.has_code_unit && !ir.facts.has_recursion
    &&& !ir.facts.not_empty && !ir.facts.not_empty_at_start && !ir.facts.has_then && !ir.facts.no_jit
    &&& gshapes(ir.class_shapes@)
    &&& shapes_ok(ir.nodes@, ir.class_shapes@)
}

/// The AST's capturing groups ([`gcaps`]) are no more than `max`, and
/// they start in the pattern in the order of their `(`: the order the
/// lowering numbers them in, whichever way it reads them.
pub open spec fn gcaps_ok(a: &ast::Ast, max: int) -> bool {
    let cs = gcaps(a.nodes@, a.root.spec_index() as int, 2);
    &&& cs.len() <= max
    &&& forall|i: int, j: int|
        #![trigger cs[i], cs[j]]
        0 <= i < j < cs.len() ==> a.nodes@[cs[i]].span.start < a.nodes@[cs[j]].span.start
}

/// The groups of the pattern `p` under the compile options `c` are ones
/// the parser and the lowering take: no more capturing groups than
/// `MAX_GROUP_NUMBER`, and none under `NO_AUTO_CAPTURE`, where a `(`
/// opens a group that does not capture; no optional group under
/// `UNGREEDY`, where its `?` is lazy; and no anchor under `MULTILINE`,
/// where `^` and `$` are a line's.
pub open spec fn gcap_fit<U: CodeUnit>(p: Seq<U>, c: u32) -> bool {
    let n = ncap(pat_gtoks(p, 0, c));
    &&& n <= crate::parse::MAX_GROUP_NUMBER
    &&& c & opt::NO_AUTO_CAPTURE != 0 ==> n == 0
    &&& c & opt::UNGREEDY != 0 ==> !pat_gtoks(p, 0, c).contains(GTok::Close(true))
    &&& c & opt::MULTILINE != 0 ==> forall|t: int| 0 <= t < pat_gtoks(p, 0, c).len() ==> !(#[trigger] pat_gtoks(p, 0, c)[t] is A)
}

/// Where the AST nodes `cs` start in the pattern, in order: a group's
/// `(`.
pub open spec fn cstarts(nodes: Seq<ast::Node>, cs: Seq<int>) -> Seq<int> {
    Seq::new(cs.len(), |j: int| nodes[cs[j]].span.start as int)
}

/// `s` increases strictly.
pub open spec fn sincr(s: Seq<int>) -> bool {
    forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// [`gcapss`] with no bound: the capturing groups of the subtrees `ids`
/// of class `c`, in order.
pub open spec fn lcaps(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, c: int) -> Seq<int>
    decreases ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        lcaps(nodes, ids.drop_last(), c) + gcaps(nodes, ids.last().spec_index() as int, c)
    }
}

/// [`cstarts`] of two runs one after the other.
pub proof fn lemma_cstarts_cat(nodes: Seq<ast::Node>, a: Seq<int>, b: Seq<int>)
    ensures
        cstarts(nodes, a + b) == cstarts(nodes, a) + cstarts(nodes, b),
{
    assert(cstarts(nodes, a + b) =~= cstarts(nodes, a) + cstarts(nodes, b));
}

/// [`cstarts`] reads only the nodes below `hi`, every one of `cs` below
/// it.
pub proof fn lemma_cstarts_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, cs: Seq<int>, hi: int)
    requires
        forall|i: int| 0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < hi,
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        cstarts(nodes2, cs) == cstarts(nodes, cs),
{
    assert forall|j: int| 0 <= j < cs.len() implies #[trigger] nodes2[cs[j]] == nodes[cs[j]] by {
        assert(0 <= cs[j] < hi);
    }
    assert(cstarts(nodes2, cs) =~= cstarts(nodes, cs));
}

/// Two increasing runs, each of the first below each of the second, one
/// after the other: an increasing run.
pub proof fn lemma_sincr_cat(s: Seq<int>, t: Seq<int>)
    requires
        sincr(s),
        sincr(t),
        forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < t.len() ==> #[trigger] s[i] < #[trigger] t[j],
    ensures
        sincr(s + t),
{
    let u = s + t;
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies #[trigger] u[i] < #[trigger] u[j] by {
        if j < s.len() {
            assert(u[i] == s[i] && u[j] == s[j]);
        } else if i >= s.len() {
            assert(u[i] == t[i - s.len()] && u[j] == t[j - s.len()]);
        } else {
            assert(u[i] == s[i] && u[j] == t[j - s.len()]);
        }
    }
}

/// [`gcaps`] reads only the nodes up to `k` and names only them.
pub proof fn lemma_gcaps_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, k: int, c: int)
    requires
        0 <= k < nodes.len(),
        k < nodes2.len(),
        forall|e: int| 0 <= e <= k ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gcaps(nodes2, k, c) == gcaps(nodes, k, c),
        forall|i: int| 0 <= i < gcaps(nodes, k, c).len() ==> 0 <= #[trigger] gcaps(nodes, k, c)[i] <= k,
    decreases k, c, 0int,
{
    if 0 <= c <= 2 {
        let kind = nodes[k].kind;
        assert(nodes2[k] == nodes[k]);
        if c == 2 && kind is Alternation {
            lemma_gcapss_frame(nodes, nodes2, kind->Alternation_0@, k, 1);
        } else if c >= 1 && kind is Concat {
            lemma_gcapss_frame(nodes, nodes2, kind->Concat_0@, k, 0);
        } else if c >= 1 {
            lemma_gcaps_frame(nodes, nodes2, k, c - 1);
        } else if kind is Group {
            let ch = kind->Group_0.child.spec_index() as int;
            if ch < k {
                lemma_gcaps_frame(nodes, nodes2, ch, 2);
                let own: Seq<int> = if acap(nodes[k]) {
                    seq![k]
                } else {
                    Seq::empty()
                };
                let cs = gcaps(nodes, k, c);
                assert(cs == own + gcaps(nodes, ch, 2));
                assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] <= k by {
                    if i >= own.len() {
                        assert(cs[i] == gcaps(nodes, ch, 2)[i - own.len()]);
                    }
                }
            }
        } else if kind is Repeat {
            let ch = kind->Repeat_0.child.spec_index() as int;
            if ch < k {
                assert(nodes2[ch] == nodes[ch]);
            }
            if agrp(nodes, k) {
                lemma_gcaps_frame(nodes, nodes2, agch(nodes, k), 2);
            }
        }
    }
}

/// [`gcapss`] reads only the nodes below `hi` and names only them.
pub proof fn lemma_gcapss_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        0 <= hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        gcapss(nodes2, ids, hi, c) == gcapss(nodes, ids, hi, c),
        forall|i: int| 0 <= i < gcapss(nodes, ids, hi, c).len() ==> 0 <= #[trigger] gcapss(nodes, ids, hi, c)[i] < hi,
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        lemma_gcapss_frame(nodes, nodes2, ids.drop_last(), hi, c);
        let a = gcapss(nodes, ids.drop_last(), hi, c);
        let b: Seq<int> = if x < hi {
            gcaps(nodes, x, c)
        } else {
            Seq::empty()
        };
        if x < hi {
            lemma_gcaps_frame(nodes, nodes2, x, c);
        }
        let cs = gcapss(nodes, ids, hi, c);
        assert(cs == a + b);
        assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] < hi by {
            if i < a.len() {
                assert(cs[i] == a[i]);
            } else {
                assert(cs[i] == b[i - a.len()]);
            }
        }
    }
}

/// [`lcaps`] reads only the nodes below `hi` and names only them, every
/// one of `ids` below it.
pub proof fn lemma_lcaps_frame(nodes: Seq<ast::Node>, nodes2: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        0 <= hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
    ensures
        lcaps(nodes2, ids, c) == lcaps(nodes, ids, c),
        forall|i: int| 0 <= i < lcaps(nodes, ids, c).len() ==> 0 <= #[trigger] lcaps(nodes, ids, c)[i] < hi,
        cstarts(nodes2, lcaps(nodes, ids, c)) == cstarts(nodes, lcaps(nodes, ids, c)),
    decreases ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < hi by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_lcaps_frame(nodes, nodes2, ids.drop_last(), hi, c);
        assert forall|e: int| 0 <= e <= x implies #[trigger] nodes2[e] == nodes[e] by {}
        lemma_gcaps_frame(nodes, nodes2, x, c);
        let a = lcaps(nodes, ids.drop_last(), c);
        let b = gcaps(nodes, x, c);
        let cs = lcaps(nodes, ids, c);
        assert(cs == a + b);
        assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] < hi by {
            if i < a.len() {
                assert(cs[i] == a[i]);
            } else {
                assert(cs[i] == b[i - a.len()]);
            }
        }
    }
    lemma_cstarts_frame(nodes, nodes2, lcaps(nodes, ids, c), hi);
}

/// With every one of `ids` below `hi`, [`gcapss`] is [`lcaps`].
pub proof fn lemma_gcapss_lcaps(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, hi: int, c: int)
    requires
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
    ensures
        gcapss(nodes, ids, hi, c) == lcaps(nodes, ids, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        assert(ids.last() == ids[ids.len() - 1]);
        assert forall|j: int| 0 <= j < ids.drop_last().len() implies (#[trigger] ids.drop_last()[j]).spec_index() < hi by {
            assert(ids.drop_last()[j] == ids[j]);
        }
        lemma_gcapss_lcaps(nodes, ids.drop_last(), hi, c);
    }
}

/// One more subtree: [`lcaps`] of `ids` and `x`.
pub proof fn lemma_lcaps_push(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, x: ast::NodeId, c: int)
    ensures
        lcaps(nodes, ids.push(x), c) == lcaps(nodes, ids, c) + gcaps(nodes, x.spec_index() as int, c),
{
    assert(ids.push(x).drop_last() =~= ids);
}

/// The capturing groups of a pattern's AST, increasing where they start
/// and as many as its elements' capturing `(`s, within `max`: as
/// [`gcaps_ok`] asks.
pub proof fn lemma_gcaps_ok(a: &ast::Ast, max: int)
    requires
        ast_is_gseq(a),
        ncap(ast_gtoks(a)) <= max,
        sincr(cstarts(a.nodes@, gcaps(a.nodes@, a.root.spec_index() as int, 2))),
    ensures
        gcaps_ok(a, max),
{
    let cs = gcaps(a.nodes@, a.root.spec_index() as int, 2);
    let ss = cstarts(a.nodes@, cs);
    lemma_gcaps_ncap(a.nodes@, a.root.spec_index() as int, 0, 2);
    assert forall|i: int, j: int| 0 <= i < j < cs.len() implies a.nodes@[#[trigger] cs[i]].span.start < a.nodes@[#[trigger] cs[j]].span.start by {
        assert(ss[i] < ss[j]);
    }
}

/// [`gcaps`] of a subtree read as a wider class than it needs: the same.
pub proof fn lemma_gcaps_class(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        c >= 1 && !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation) ==> gcaps(nodes, k, c) == gcaps(nodes, k, 0),
        c == 2 && !(nodes[k].kind is Alternation) ==> gcaps(nodes, k, 2) == gcaps(nodes, k, 1),
        !(nodes[k].kind is Group) && !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation) && !gopt_at(nodes, k) ==> gcaps(
            nodes,
            k,
            c,
        ) =~= Seq::<int>::empty(),
{
    reveal_with_fuel(gcaps, 3);
    reveal_with_fuel(gw, 3);
    lemma_gw_class(nodes, k, lo, c);
}

/// The capturing groups of an AST subtree ([`gcaps`]) are nodes of it,
/// each a capturing group ([`acap`]).
pub proof fn lemma_gcaps_in(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        forall|i: int| 0 <= i < gcaps(nodes, k, c).len() ==> lo <= #[trigger] gcaps(nodes, k, c)[i] <= k && acap(
            nodes[gcaps(nodes, k, c)[i]],
        ),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gcapss_in(nodes, bs@, lo, k, 1);
                assert(gcaps(nodes, k, c) == gcapss(nodes, bs@, k, 1));
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gcapss_in(nodes, items@, lo, k, 0);
                assert(gcaps(nodes, k, c) == gcapss(nodes, items@, k, 0));
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Group(g) => {
            if c >= 1 {
                lemma_gcaps_in(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else {
                lemma_gw_class(nodes, k, lo, c);
                lemma_gcaps_in(nodes, k - 1, lo, 2);
                let own: Seq<int> = if acap(nodes[k]) {
                    seq![k]
                } else {
                    Seq::empty()
                };
                let cs = gcaps(nodes, k, c);
                assert(cs == own + gcaps(nodes, k - 1, 2));
                assert forall|i: int| 0 <= i < cs.len() implies lo <= #[trigger] cs[i] <= k && acap(nodes[cs[i]]) by {
                    if i >= own.len() {
                        assert(cs[i] == gcaps(nodes, k - 1, 2)[i - own.len()]);
                    }
                }
            }
        },
        ast::NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_gcaps_in(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else if gopt_at(nodes, k) {
                reveal_with_fuel(gw, 2);
                lemma_gcaps_in(nodes, k - 2, lo, 2);
                let own: Seq<int> = if acap(nodes[k - 1]) {
                    seq![k - 1]
                } else {
                    Seq::empty()
                };
                let cs = gcaps(nodes, k, c);
                assert(cs == own + gcaps(nodes, k - 2, 2));
                assert forall|i: int| 0 <= i < cs.len() implies lo <= #[trigger] cs[i] <= k && acap(nodes[cs[i]]) by {
                    if i >= own.len() {
                        assert(cs[i] == gcaps(nodes, k - 2, 2)[i - own.len()]);
                    }
                }
            } else {
                lemma_gcaps_class(nodes, k, lo, c);
            }
        },
        _ => {
            if c >= 1 {
                lemma_gcaps_in(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else {
                lemma_gcaps_class(nodes, k, lo, c);
            }
        },
    }
}

/// [`lemma_gcaps_in`] for a chain of subtrees: nodes from `lo` to just
/// below `hi`.
pub proof fn lemma_gcapss_in(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        forall|i: int| 0 <= i < gcapss(nodes, ids, hi, c).len() ==> lo <= #[trigger] gcapss(nodes, ids, hi, c)[i] < hi && acap(
            nodes[gcapss(nodes, ids, hi, c)[i]],
        ),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        lemma_gcaps_in(nodes, x, s, c);
        lemma_gcapss_in(nodes, ids.drop_last(), lo, s, c);
        lemma_gws_lt(nodes, ids.drop_last(), lo, s, c);
        lemma_gcapss_hi(nodes, ids.drop_last(), s, hi, c);
        let a = gcapss(nodes, ids.drop_last(), hi, c);
        let b = gcaps(nodes, x, c);
        let cs = gcapss(nodes, ids, hi, c);
        assert(cs == a + b);
        assert forall|i: int| 0 <= i < cs.len() implies lo <= #[trigger] cs[i] < hi && acap(nodes[cs[i]]) by {
            if i < a.len() {
                assert(cs[i] == a[i]);
            } else {
                assert(cs[i] == b[i - a.len()]);
            }
        }
    }
}

/// A run that holds `e` holds it with anything before or after it.
pub proof fn lemma_contains_cat(a: Seq<int>, b: Seq<int>, e: int)
    ensures
        a.contains(e) ==> (a + b).contains(e),
        b.contains(e) ==> (a + b).contains(e),
{
    if a.contains(e) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == e;
        assert((a + b)[i] == e);
    }
    if b.contains(e) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == e;
        assert((a + b)[a.len() + i] == e);
    }
}

/// Every capturing group ([`acap`]) among the nodes of an AST subtree is
/// one of its [`gcaps`].
pub proof fn lemma_gcaps_all(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        forall|e: int| lo <= e <= k && acap(nodes[e]) ==> #[trigger] gcaps(nodes, k, c).contains(e),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gcapss_all(nodes, bs@, lo, k, 1);
                assert(gcaps(nodes, k, c) == gcapss(nodes, bs@, k, 1));
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    assert(e != k);
                }
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gcapss_all(nodes, items@, lo, k, 0);
                assert(gcaps(nodes, k, c) == gcapss(nodes, items@, k, 0));
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    assert(e != k);
                }
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Group(g) => {
            if c >= 1 {
                lemma_gcaps_all(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else {
                lemma_gw_class(nodes, k, lo, c);
                lemma_gcaps_all(nodes, k - 1, lo, 2);
                let own: Seq<int> = if acap(nodes[k]) {
                    seq![k]
                } else {
                    Seq::empty()
                };
                let rest = gcaps(nodes, k - 1, 2);
                assert(gcaps(nodes, k, c) == own + rest);
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    lemma_contains_cat(own, rest, e);
                    if e == k {
                        assert(own[0] == k);
                    } else {
                        assert(rest.contains(e));
                    }
                }
            }
        },
        ast::NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_gcaps_all(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else if gopt_at(nodes, k) {
                reveal_with_fuel(gw, 2);
                lemma_gcaps_all(nodes, k - 2, lo, 2);
                let own: Seq<int> = if acap(nodes[k - 1]) {
                    seq![k - 1]
                } else {
                    Seq::empty()
                };
                let rest = gcaps(nodes, k - 2, 2);
                assert(gcaps(nodes, k, c) == own + rest);
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    lemma_contains_cat(own, rest, e);
                    assert(e != k);
                    if e == k - 1 {
                        assert(own[0] == k - 1);
                    } else {
                        assert(rest.contains(e));
                    }
                }
            } else {
                lemma_gw_class(nodes, k, lo, c);
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    assert(ast_gitem(&nodes[k - 1]));
                    assert(e == k - 1 || e == k);
                }
            }
        },
        _ => {
            if c >= 1 {
                lemma_gcaps_all(nodes, k, lo, c - 1);
                assert(gcaps(nodes, k, c) == gcaps(nodes, k, c - 1));
            } else {
                lemma_gw_class(nodes, k, lo, c);
                assert forall|e: int| lo <= e <= k && acap(nodes[e]) implies #[trigger] gcaps(nodes, k, c).contains(e) by {
                    assert(e == k);
                }
            }
        },
    }
}

/// [`lemma_gcaps_all`] for a chain of subtrees: the nodes from `lo` to
/// just below `hi`.
pub proof fn lemma_gcapss_all(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        forall|e: int| lo <= e < hi && acap(nodes[e]) ==> #[trigger] gcapss(nodes, ids, hi, c).contains(e),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        lemma_gcaps_all(nodes, x, s, c);
        lemma_gcapss_all(nodes, ids.drop_last(), lo, s, c);
        lemma_gws_lt(nodes, ids.drop_last(), lo, s, c);
        lemma_gcapss_hi(nodes, ids.drop_last(), s, hi, c);
        let a = gcapss(nodes, ids.drop_last(), hi, c);
        let b = gcaps(nodes, x, c);
        assert(gcapss(nodes, ids, hi, c) == a + b);
        assert forall|e: int| lo <= e < hi && acap(nodes[e]) implies #[trigger] gcapss(nodes, ids, hi, c).contains(e) by {
            lemma_contains_cat(a, b, e);
            if e < s {
                assert(gcapss(nodes, ids.drop_last(), s, c).contains(e));
            } else {
                assert(b.contains(e));
            }
        }
    }
}

/// The capturing groups of an AST subtree are as many as the `(` of
/// capturing groups among its elements.
pub proof fn lemma_gcaps_ncap(nodes: Seq<ast::Node>, k: int, lo: int, c: int)
    requires
        gw(nodes, k, lo, c),
    ensures
        gcaps(nodes, k, c).len() == ncap(gt(nodes, k, c)),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ast::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gcapss_ncap(nodes, bs@, lo, k, 1);
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gcapss_ncap(nodes, items@, lo, k, 0);
            } else {
                lemma_gw_class(nodes, k, lo, c);
            }
        },
        ast::NodeKind::Group(g) => {
            if c >= 1 {
                lemma_gcaps_ncap(nodes, k, lo, c - 1);
            } else {
                lemma_gcaps_ncap(nodes, k - 1, lo, 2);
                let b = gt(nodes, k - 1, 2);
                lemma_ncap_cat(seq![GTok::Open(acap(nodes[k]))], b);
                lemma_ncap_cat(seq![GTok::Open(acap(nodes[k]))] + b, seq![GTok::Close(false)]);
                lemma_ncap_one(GTok::Open(acap(nodes[k])));
                lemma_ncap_one(GTok::Close(false));
            }
        },
        _ => {
            if c >= 1 {
                lemma_gcaps_ncap(nodes, k, lo, c - 1);
            } else if nodes[k].kind is Repeat && gopt_at(nodes, k) {
                reveal_with_fuel(gw, 2);
                lemma_gcaps_ncap(nodes, k - 2, lo, 2);
                let b = gt(nodes, k - 2, 2);
                let o = GTok::Open(acap(nodes[k - 1]));
                assert(gt(nodes, k, c) == seq![o] + b + seq![GTok::Close(true)]);
                lemma_ncap_cat(seq![o], b);
                lemma_ncap_cat(seq![o] + b, seq![GTok::Close(true)]);
                lemma_ncap_one(o);
                lemma_ncap_one(GTok::Close(true));
            } else if nodes[k].kind is Repeat {
                assert(gt(nodes, k, c) == seq![GTok::P(nodes_tok(nodes, k))]);
                lemma_ncap_one(GTok::P(nodes_tok(nodes, k)));
            } else if nodes[k].kind is Assertion {
                lemma_ncap_one(GTok::A(ast_anc_of(nodes[k])));
            } else {
                lemma_ncap_one(GTok::P(nodes_tok(nodes, k)));
            }
        },
    }
}

/// [`lemma_gcaps_ncap`] for a chain of subtrees.
pub proof fn lemma_gcapss_ncap(nodes: Seq<ast::Node>, ids: Seq<ast::NodeId>, lo: int, hi: int, c: int)
    requires
        gws(nodes, ids, lo, hi, c),
    ensures
        gcapss(nodes, ids, hi, c).len() == ncap(gts(nodes, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = gmid(ids.drop_last(), lo);
        lemma_gcaps_ncap(nodes, x, s, c);
        lemma_gcapss_ncap(nodes, ids.drop_last(), lo, s, c);
        lemma_gws_lt(nodes, ids.drop_last(), lo, s, c);
        lemma_gts_hi(nodes, ids.drop_last(), s, hi, c);
        lemma_gcapss_hi(nodes, ids.drop_last(), s, hi, c);
        let bar: Seq<GTok> = if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        };
        lemma_ncap_cat(gts(nodes, ids.drop_last(), hi, c), bar);
        lemma_ncap_cat(gts(nodes, ids.drop_last(), hi, c) + bar, gt(nodes, x, c));
        if bar.len() > 0 {
            lemma_ncap_one(GTok::Bar);
        }
    }
}

/// No more of the elements `ts` open a capturing group than there are
/// elements; none, when none is `Open(true)`.
pub proof fn lemma_ncap_le(ts: Seq<GTok>)
    ensures
        ncap(ts) <= ts.len(),
        (forall|k: int| 0 <= k < ts.len() ==> #[trigger] ts[k] != GTok::Open(true)) ==> ncap(ts) == 0,
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_ncap_le(ts.drop_last());
        if forall|k: int| 0 <= k < ts.len() ==> #[trigger] ts[k] != GTok::Open(true) {
            assert forall|k: int| 0 <= k < ts.drop_last().len() implies #[trigger] ts.drop_last()[k] != GTok::Open(true) by {
                assert(ts.drop_last()[k] == ts[k]);
            }
            assert(ts.last() == ts[ts.len() - 1]);
        }
    }
}

/// [`cigts`] of a chain ([`cigws`]) ending below `s` is the same with
/// any bound from `s` up, and so is its count of capturing groups.
pub proof fn lemma_cigws_hi(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, lo: int, s: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, s, c),
        s <= hi,
    ensures
        cigts(nodes, ids, s, c) == cigts(nodes, ids, hi, c),
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < s,
    decreases s, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let m = igmid(ids.drop_last(), lo);
        lemma_cigws_hi(nodes, ids.drop_last(), lo, m, m, c);
        assert forall|j: int| 0 <= j < ids.len() implies (#[trigger] ids[j]).spec_index() < s by {
            if j < ids.len() - 1 {
                assert(ids.drop_last()[j] == ids[j]);
            }
        }
        lemma_cigts_hi(nodes, ids, s, hi, c);
    }
}

} // verus!

verus! {

// ---- The IR of a pattern of alternatives and groups, capturing ones too, node by node ----

/// Node `k` of `nodes` is a node of such an IR, as [`cigw`] makes every
/// node of one ([`gnode`] of an AST): an `Alternation` or a `Concat` of
/// two or more nodes below it, a group of the node just before it, a
/// repeat of the item just before it, an optional group just before it
/// ([`igopt_at`]), or an item.
pub open spec fn cignode(nodes: Seq<ir::Node>, k: int) -> bool {
    match nodes[k].kind {
        ir::NodeKind::Alternation(bs) => bs@.len() >= 2 && forall|j: int| 0 <= j < bs@.len() ==> (#[trigger] bs@[j]).spec_index() < k,
        ir::NodeKind::Concat(items) => items@.len() >= 2 && forall|j: int|
            0 <= j < items@.len() ==> {
                &&& (#[trigger] items@[j]).spec_index() < k
                &&& !(nodes[items@[j].spec_index() as int].kind is Concat)
                &&& !(nodes[items@[j].spec_index() as int].kind is Empty)
            },
        ir::NodeKind::Group(_) | ir::NodeKind::Capture { .. } => k >= 1 && igch(nodes[k].kind) == k - 1,
        ir::NodeKind::Repeat(_) => inodes_rep_at(nodes, k) || igopt_at(nodes, k),
        ir::NodeKind::Assertion(_) => ir_anc(&nodes[k]),
        _ => ir_gitem(&nodes[k]),
    }
}

/// Each subtree of an IR chain ([`cigws`]) ends below `hi`, the first
/// from `lo` and each from just after the one before; the last ends just
/// below `hi`.
pub proof fn lemma_cigws_each(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi
            && cigw(nodes, ids[j].spec_index() as int, igmid(ids.subrange(0, j), lo), c),
        lo <= hi,
        ids.len() > 0 ==> ids.last().spec_index() + 1 == hi,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        let s = igmid(d, lo);
        lemma_cigws_each(nodes, d, lo, s, c);
        assert forall|j: int| 0 <= j < ids.len() implies (#[trigger] ids[j]).spec_index() < hi
            && cigw(nodes, ids[j].spec_index() as int, igmid(ids.subrange(0, j), lo), c) by {
            if j < d.len() {
                assert(ids[j] == d[j]);
                assert(ids.subrange(0, j) =~= d.subrange(0, j));
            } else {
                assert(ids.subrange(0, j) =~= d);
                assert(ids[j] == ids.last());
            }
        }
    }
}

/// The first node of an IR subtree ([`cigw`]) is an item or an anchor.
pub proof fn lemma_cigw_lo(nodes: Seq<ir::Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        ir_gitem(&nodes[lo]) || ir_anc(&nodes[lo]),
        0 <= lo <= k < nodes.len(),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ir::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_cigws_each(nodes, bs@, lo, k, 1);
                assert(bs@.subrange(0, 0) =~= Seq::<ir::NodeId>::empty());
                lemma_cigw_lo(nodes, bs@[0].spec_index() as int, lo, 1);
            } else if c >= 1 {
                lemma_cigw_lo(nodes, k, lo, c - 1);
            }
        },
        ir::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_cigws_each(nodes, items@, lo, k, 0);
                assert(items@.subrange(0, 0) =~= Seq::<ir::NodeId>::empty());
                lemma_cigw_lo(nodes, items@[0].spec_index() as int, lo, 0);
            }
        },
        ir::NodeKind::Group(_) | ir::NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_cigw_lo(nodes, k, lo, c - 1);
            } else {
                lemma_cigw_lo(nodes, k - 1, lo, 2);
            }
        },
        ir::NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_cigw_lo(nodes, k, lo, c - 1);
            } else if igopt_at(nodes, k) {
                lemma_cigw_lo(nodes, k - 1, lo, 0);
            }
        },
        _ => {
            if c >= 1 {
                lemma_cigw_lo(nodes, k, lo, c - 1);
            }
        },
    }
}

/// Every node of an IR subtree ([`cigw`]) is an [`cignode`].
#[verifier::spinoff_prover]
pub proof fn lemma_cigw_nodes(nodes: Seq<ir::Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        forall|e: int| lo <= e <= k ==> #[trigger] cignode(nodes, e),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ir::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_cigws_each(nodes, bs@, lo, k, 1);
                lemma_cigws_nodes(nodes, bs@, lo, k, 1);
            } else if c >= 1 {
                lemma_cigw_nodes(nodes, k, lo, c - 1);
            }
        },
        ir::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_cigws_each(nodes, items@, lo, k, 0);
                lemma_cigws_nodes(nodes, items@, lo, k, 0);
                assert forall|j: int| 0 <= j < items@.len() implies !(nodes[(#[trigger] items@[j]).spec_index() as int].kind is Concat)
                    && !(nodes[items@[j].spec_index() as int].kind is Empty) by {
                    let x = items@[j].spec_index() as int;
                    assert(cigw(nodes, x, igmid(items@.subrange(0, j), lo), 0));
                }
            }
        },
        ir::NodeKind::Group(_) | ir::NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_cigw_nodes(nodes, k, lo, c - 1);
            } else {
                lemma_cigw_nodes(nodes, k - 1, lo, 2);
            }
        },
        _ => {
            if c >= 1 {
                lemma_cigw_nodes(nodes, k, lo, c - 1);
            } else if nodes[k].kind is Repeat && igopt_at(nodes, k) {
                lemma_cigw_nodes(nodes, k - 1, lo, 0);
                assert(cignode(nodes, k));
            } else if nodes[k].kind is Repeat {
                assert(ir_gitem(&nodes[k - 1]));
                assert(cignode(nodes, k - 1));
                assert(cignode(nodes, k));
            } else if nodes[k].kind is Assertion {
                assert(ir_anc(&nodes[k]));
                assert(cignode(nodes, k));
            } else {
                assert(ir_gitem(&nodes[k]));
                assert(cignode(nodes, k));
            }
        },
    }
}

/// Every node of an IR chain ([`cigws`]) is an [`cignode`].
pub proof fn lemma_cigws_nodes(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        forall|e: int| lo <= e < hi ==> #[trigger] cignode(nodes, e),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = igmid(ids.drop_last(), lo);
        lemma_cigw_nodes(nodes, x, s, c);
        lemma_cigws_nodes(nodes, ids.drop_last(), lo, s, c);
    }
}

/// Every node of a pattern of alternatives and groups' IR is an
/// [`cignode`].
pub proof fn lemma_cgseq_inodes(ir: &ir::Ir)
    requires
        ir_is_cgseq(ir),
    ensures
        forall|e: int| 0 <= e < ir.nodes@.len() ==> #[trigger] cignode(ir.nodes@, e),
{
    lemma_cigw_nodes(ir.nodes@, ir.root.spec_index() as int, 0, 2);
}

/// A subtree read as a body is read as an alternative but for an
/// `Alternation`, and as a piece but for a `Concat` too ([`cigt`]).
pub proof fn lemma_cigt_class(nodes: Seq<ir::Node>, k: int)
    requires
        0 <= k < nodes.len(),
    ensures
        !(nodes[k].kind is Alternation) ==> cigt(nodes, k, 2) == cigt(nodes, k, 1),
        !(nodes[k].kind is Alternation) && !(nodes[k].kind is Concat) ==> cigt(nodes, k, 1) == cigt(nodes, k, 0),
{
    reveal_with_fuel(cigt, 2);
}

/// The elements of the pieces `items` from `j` on, below `hi`, one
/// after another.
pub open spec fn ccrest(nodes: Seq<ir::Node>, items: Seq<ir::NodeId>, j: int, hi: int) -> Seq<GTok>
    decreases items.len() - j,
{
    if 0 <= j < items.len() {
        (if items[j].spec_index() < hi {
            cigt(nodes, items[j].spec_index() as int, 0)
        } else {
            Seq::empty()
        }) + ccrest(nodes, items, j + 1, hi)
    } else {
        Seq::empty()
    }
}

/// The alternatives `bs` from `j` on, below `hi`, each after a `Bar`.
pub open spec fn carest(nodes: Seq<ir::Node>, bs: Seq<ir::NodeId>, j: int, hi: int) -> Seq<GTok>
    decreases bs.len() - j,
{
    if 0 <= j < bs.len() {
        seq![GTok::Bar] + (if bs[j].spec_index() < hi {
            cigt(nodes, bs[j].spec_index() as int, 1)
        } else {
            Seq::empty()
        }) + carest(nodes, bs, j + 1, hi)
    } else {
        Seq::empty()
    }
}

/// [`ccrest`] of all but the last item, then the last item's.
proof fn lemma_ccrest_push(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, j: int, hi: int)
    requires
        ids.len() > 0,
        0 <= j <= ids.len(),
    ensures
        j < ids.len() ==> ccrest(nodes, ids, j, hi) == ccrest(nodes, ids.drop_last(), j, hi) + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 0)
        } else {
            Seq::empty()
        }),
    decreases ids.len() - j,
{
    if j < ids.len() {
        lemma_ccrest_push(nodes, ids, j + 1, hi);
        if j + 1 == ids.len() {
            assert(ccrest(nodes, ids, j + 1, hi) =~= Seq::<GTok>::empty());
            assert(ccrest(nodes, ids.drop_last(), j, hi) =~= Seq::<GTok>::empty());
            assert(ids[j] == ids.last());
        } else {
            assert(ids.drop_last()[j] == ids[j]);
        }
        assert(ccrest(nodes, ids, j, hi) =~= ccrest(nodes, ids.drop_last(), j, hi) + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 0)
        } else {
            Seq::empty()
        }));
    }
}

/// A chain of pieces' elements are its items', one after another.
pub proof fn lemma_ccrest(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    ensures
        cigts(nodes, ids, hi, 0) == ccrest(nodes, ids, 0, hi),
    decreases ids.len(),
{
    if ids.len() > 0 {
        lemma_ccrest(nodes, ids.drop_last(), hi);
        lemma_ccrest_push(nodes, ids, 0, hi);
        assert(cigts(nodes, ids, hi, 0) =~= cigts(nodes, ids.drop_last(), hi, 0) + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 0)
        } else {
            Seq::empty()
        }));
    }
}

/// [`carest`] of all but the last alternative, then a `Bar` and the last
/// alternative's elements.
proof fn lemma_carest_push(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, j: int, hi: int)
    requires
        ids.len() > 0,
        0 <= j < ids.len(),
    ensures
        carest(nodes, ids, j, hi) == carest(nodes, ids.drop_last(), j, hi) + seq![GTok::Bar] + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 1)
        } else {
            Seq::empty()
        }),
    decreases ids.len() - j,
{
    if j + 1 == ids.len() {
        assert(carest(nodes, ids, j + 1, hi) =~= Seq::<GTok>::empty());
        assert(carest(nodes, ids.drop_last(), j, hi) =~= Seq::<GTok>::empty());
        assert(ids[j] == ids.last());
        assert(carest(nodes, ids, j, hi) =~= carest(nodes, ids.drop_last(), j, hi) + seq![GTok::Bar] + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 1)
        } else {
            Seq::empty()
        }));
    } else {
        lemma_carest_push(nodes, ids, j + 1, hi);
        assert(ids.drop_last()[j] == ids[j]);
        assert(carest(nodes, ids, j, hi) =~= carest(nodes, ids.drop_last(), j, hi) + seq![GTok::Bar] + (if ids.last().spec_index() < hi {
            cigt(nodes, ids.last().spec_index() as int, 1)
        } else {
            Seq::empty()
        }));
    }
}

/// A chain of alternatives' elements are the first's, then each other's
/// after a `Bar`.
pub proof fn lemma_carest(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    requires
        ids.len() > 0,
    ensures
        cigts(nodes, ids, hi, 1) == (if ids[0].spec_index() < hi {
            cigt(nodes, ids[0].spec_index() as int, 1)
        } else {
            Seq::empty()
        }) + carest(nodes, ids, 1, hi),
    decreases ids.len(),
{
    if ids.len() == 1 {
        assert(ids.drop_last() =~= Seq::<ir::NodeId>::empty());
        assert(cigts(nodes, ids.drop_last(), hi, 1) =~= Seq::<GTok>::empty());
        assert(ids.last() == ids[0]);
        assert(carest(nodes, ids, 1, hi) =~= Seq::<GTok>::empty());
        assert(cigts(nodes, ids, hi, 1) =~= (if ids[0].spec_index() < hi {
            cigt(nodes, ids[0].spec_index() as int, 1)
        } else {
            Seq::empty()
        }));
    } else {
        lemma_carest(nodes, ids.drop_last(), hi);
        lemma_carest_push(nodes, ids, 1, hi);
        assert(ids.drop_last()[0] == ids[0]);
        assert(cigts(nodes, ids, hi, 1) =~= (if ids[0].spec_index() < hi {
            cigt(nodes, ids[0].spec_index() as int, 1)
        } else {
            Seq::empty()
        }) + carest(nodes, ids, 1, hi));
    }
}

/// A subtree's capturing groups ([`igcaps`]) are as many as the `(`s of
/// capturing groups among its elements ([`cigt`]).
pub proof fn lemma_igcaps_len(nodes: Seq<ir::Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        igcaps(nodes, k, c).len() == ncap(cigt(nodes, k, c)),
    decreases k, c, 0int,
{
    match nodes[k].kind {
        ir::NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_igcapss_len(nodes, bs@, lo, k, 1);
            } else if c >= 1 {
                lemma_igcaps_len(nodes, k, lo, c - 1);
            }
        },
        ir::NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_igcapss_len(nodes, items@, lo, k, 0);
            }
        },
        ir::NodeKind::Group(_) | ir::NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_igcaps_len(nodes, k, lo, c - 1);
            } else {
                let o = GTok::Open(nodes[k].kind is Capture);
                let b = cigt(nodes, k - 1, 2);
                lemma_ncap_cat(seq![o], b);
                lemma_ncap_cat(seq![o] + b, seq![GTok::Close(false)]);
                lemma_ncap_one(o);
                lemma_ncap_one(GTok::Close(false));
                lemma_igcaps_len(nodes, k - 1, lo, 2);
            }
        },
        _ => {
            if c >= 1 {
                lemma_igcaps_len(nodes, k, lo, c - 1);
            } else if nodes[k].kind is Repeat && igopt_at(nodes, k) {
                let b = cigt(nodes, k - 2, 2);
                let o = GTok::Open(nodes[k - 1].kind is Capture);
                lemma_ncap_cat(seq![o], b);
                lemma_ncap_cat(seq![o] + b, seq![GTok::Close(true)]);
                lemma_ncap_one(o);
                lemma_ncap_one(GTok::Close(true));
                reveal_with_fuel(cigw, 2);
                lemma_igcaps_len(nodes, k - 2, lo, 2);
            } else if nodes[k].kind is Assertion {
                lemma_ncap_one(GTok::A(nodes[k].kind->Assertion_0));
            } else {
                lemma_ncap_one(GTok::P(inode_tok(nodes, k)));
            }
        },
    }
}

/// [`lemma_igcaps_len`] for a chain of subtrees.
pub proof fn lemma_igcapss_len(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        igcapss(nodes, ids, hi, c).len() == ncap(cigts(nodes, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = igmid(ids.drop_last(), lo);
        let bar: Seq<GTok> = if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        };
        let a = cigts(nodes, ids.drop_last(), hi, c);
        lemma_ncap_cat(a, bar);
        lemma_ncap_cat(a + bar, cigt(nodes, x, c));
        if c == 1 && ids.len() > 1 {
            lemma_ncap_one(GTok::Bar);
        } else {
            assert(ncap(bar) == 0);
        }
        lemma_igcaps_len(nodes, x, s, c);
        lemma_igcapss_len(nodes, ids.drop_last(), lo, s, c);
        lemma_cigws_hi(nodes, ids.drop_last(), lo, s, hi, c);
        lemma_igcapss_hi(nodes, ids.drop_last(), s, hi, c);
    }
}

/// The numbers of the capturing groups of the subtrees `ids` from `j`
/// on, those below `hi`, read as class `c` ([`igcaps`]), one after
/// another.
pub open spec fn fcaps(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, j: int, hi: int, c: int) -> Seq<u32>
    decreases ids.len() - j,
{
    if 0 <= j < ids.len() {
        (if ids[j].spec_index() < hi {
            igcaps(nodes, ids[j].spec_index() as int, c)
        } else {
            Seq::empty()
        }) + fcaps(nodes, ids, j + 1, hi, c)
    } else {
        Seq::empty()
    }
}

/// [`fcaps`] of all but the last subtree, then the last one's.
proof fn lemma_fcaps_push(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, j: int, hi: int, c: int)
    requires
        ids.len() > 0,
        0 <= j <= ids.len(),
    ensures
        j < ids.len() ==> fcaps(nodes, ids, j, hi, c) == fcaps(nodes, ids.drop_last(), j, hi, c) + (if ids.last().spec_index() < hi {
            igcaps(nodes, ids.last().spec_index() as int, c)
        } else {
            Seq::empty()
        }),
    decreases ids.len() - j,
{
    if j < ids.len() {
        lemma_fcaps_push(nodes, ids, j + 1, hi, c);
        if j + 1 == ids.len() {
            assert(fcaps(nodes, ids, j + 1, hi, c) =~= Seq::<u32>::empty());
            assert(fcaps(nodes, ids.drop_last(), j, hi, c) =~= Seq::<u32>::empty());
            assert(ids[j] == ids.last());
        } else {
            assert(ids.drop_last()[j] == ids[j]);
        }
        assert(fcaps(nodes, ids, j, hi, c) =~= fcaps(nodes, ids.drop_last(), j, hi, c) + (if ids.last().spec_index() < hi {
            igcaps(nodes, ids.last().spec_index() as int, c)
        } else {
            Seq::empty()
        }));
    }
}

/// A chain's capturing groups ([`igcapss`]) are its subtrees', one after
/// another ([`fcaps`]).
pub proof fn lemma_fcaps(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, c: int)
    ensures
        igcapss(nodes, ids, hi, c) == fcaps(nodes, ids, 0, hi, c),
    decreases ids.len(),
{
    if ids.len() > 0 {
        lemma_fcaps(nodes, ids.drop_last(), hi, c);
        lemma_fcaps_push(nodes, ids, 0, hi, c);
        assert(igcapss(nodes, ids, hi, c) =~= igcapss(nodes, ids.drop_last(), hi, c) + (if ids.last().spec_index() < hi {
            igcaps(nodes, ids.last().spec_index() as int, c)
        } else {
            Seq::empty()
        }));
    } else {
        assert(fcaps(nodes, ids, 0, hi, c) =~= Seq::<u32>::empty());
    }
}

} // verus!

verus! {

// ---- Patterns of alternatives and groups that are sequences ----

/// An anchor among the elements of a pattern of alternatives and groups
/// is the first or the last: `^` the first, `$` the last.
pub proof fn lemma_anc_ends<U: CodeUnit>(p: Seq<U>, lim: int, c: u32)
    requires
        gpattern(p, lim),
    ensures
        forall|t: int|
            0 <= t < pat_gtoks(p, 0, c).len() && (#[trigger] pat_gtoks(p, 0, c)[t]) is A ==> t == 0 || t == pat_gtoks(p, 0, c).len() - 1,
        forall|t: int| 0 <= t < pat_gtoks(p, 0, c).len() && #[trigger] pat_gtoks(p, 0, c)[t] == GTok::A(ir::Anchor::Circ) ==> t == 0,
        forall|t: int|
            0 <= t < pat_gtoks(p, 0, c).len() && (#[trigger] pat_gtoks(p, 0, c)[t] matches GTok::A(ir::Anchor::Dollar { .. })) ==> t
                == pat_gtoks(p, 0, c).len() - 1,
        forall|t: int|
            0 <= t < pat_gtoks(p, 0, c).len() && (#[trigger] pat_gtoks(p, 0, c)[t]) is A ==> pat_gtoks(p, 0, c)[t]->A_0 is Circ
                || pat_gtoks(p, 0, c)[t]->A_0 is Dollar,
{
    lemma_anc_ends_from(p, 0, c);
}

/// [`lemma_anc_ends`] from `i` on, `i` among the leading comments or past
/// them: among the elements of `p` from `i`, an anchor is `^` or `$`, a
/// `^` only the first element of the whole pattern's (`i` before it, past
/// comments alone) and a `$` the last.
pub proof fn lemma_anc_ends_from<U: CodeUnit>(p: Seq<U>, i: int, c: u32)
    requires
        0 <= i,
        cskip(p, i) == cskip(p, 0) || i > cskip(p, 0),
    ensures
        forall|t: int|
            0 <= t < pat_gtoks(p, i, c).len() && (#[trigger] pat_gtoks(p, i, c)[t]) is A ==> {
                let a = pat_gtoks(p, i, c)[t]->A_0;
                &&& a is Circ || a is Dollar
                &&& a is Circ ==> cskip(p, i) == cskip(p, 0) && t == 0
                &&& a is Dollar ==> t == pat_gtoks(p, i, c).len() - 1
            },
    decreases p.len() - i,
{
    let ts = pat_gtoks(p, i, c);
    if 0 <= i < p.len() {
        let n = if open_at(p, i) {
            i + 3
        } else if cap_at(p, i) || bar_at(p, i) || anc_at(p, i) {
            i + 1
        } else if close_at(p, i) {
            if qmark_at(p, i + 1) {
                i + 2
            } else {
                i + 1
            }
        } else if cmt_at(p, i) {
            cmt_end(p, i)
        } else {
            i + piece_len(p, i)
        };
        let cm = cmt_at(p, i) && !open_at(p, i) && !cap_at(p, i) && !bar_at(p, i) && !close_at(p, i);
        if cm {
            lemma_cmt_run(p, i + 3);
            assert(cskip(p, i) == cskip(p, n));
        } else {
            lemma_cskip_ge(p, 0);
            if !cmt_at(p, i) {
                assert(cskip(p, i) == i);
            } else {
                // A comment starts with `(?#`, which no `(?:`, `(`, `|` or
                // `)` does.
                assert(false);
            }
            assert(n > i) by {
                if !open_at(p, i) && !(cap_at(p, i) || bar_at(p, i) || anc_at(p, i)) && !close_at(p, i) {
                    lemma_cls_run(p, cls_from(p, i));
                }
            }
        }
        lemma_anc_ends_from(p, n, c);
        let rest = pat_gtoks(p, n, c);
        if cm {
            assert(ts == rest);
        } else {
            assert(ts == seq![ts[0]] + rest);
            assert forall|t: int| 0 <= t < ts.len() && (#[trigger] ts[t]) is A implies {
                let a = ts[t]->A_0;
                &&& a is Circ || a is Dollar
                &&& a is Circ ==> cskip(p, i) == cskip(p, 0) && t == 0
                &&& a is Dollar ==> t == ts.len() - 1
            } by {
                if t > 0 {
                    assert(ts[t] == rest[t - 1]);
                    if rest[t - 1]->A_0 is Circ {
                        lemma_cskip_ge(p, n);
                    }
                } else if !(p[i].spec_value() == 0x5e) {
                    assert(anc_at(p, i));
                    assert(rest.len() == 0);
                }
            }
        }
    }
}

/// A pattern of alternatives and groups that is a sequence of pieces
/// from `i` on has only pieces among its elements from `i` on: an item
/// is no `(`, `|` or `)`.
pub proof fn lemma_gfrom_rseq<U: CodeUnit>(p: Seq<U>, i: int, d: Seq<bool>, fresh: bool, lim: int, c: u32)
    requires
        0 <= i,
        gfrom(p, i, d, fresh, lim),
        rseq_from(p, i),
    ensures
        forall|k: int| 0 <= k < pat_gtoks(p, i, c).len() ==> (#[trigger] pat_gtoks(p, i, c)[k]) is P,
    decreases p.len() - i,
{
    if i < p.len() {
        lemma_cls_run(p, cls_from(p, i));
        assert(item_at(p, i));
        assert(!open_at(p, i) && !cap_at(p, i) && !bar_at(p, i) && !close_at(p, i) && !cmt_at(p, i));
        let n = i + piece_len(p, i);
        lemma_gfrom_rseq(p, n, d, false, lim, c);
        let rest = pat_gtoks(p, n, c);
        assert(pat_gtoks(p, i, c) == seq![GTok::P(pat_rtok(p, i, c))] + rest);
        assert forall|k: int| 0 <= k < pat_gtoks(p, i, c).len() implies (#[trigger] pat_gtoks(p, i, c)[k]) is P by {
            if k > 0 {
                assert(pat_gtoks(p, i, c)[k] == rest[k - 1]);
            }
        }
    }
}

/// A pattern of alternatives and groups with an element that is no piece
/// is no sequence of pieces ([`rseq_pattern`]).
pub proof fn lemma_gpat_not_rseq<U: CodeUnit>(p: Seq<U>, lim: int, c: u32, k: int)
    requires
        gpattern(p, lim),
        0 <= k < pat_gtoks(p, 0, c).len(),
        !(pat_gtoks(p, 0, c)[k] is P),
    ensures
        !rseq_pattern(p),
{
    if rseq_pattern(p) {
        if opt_pre(p) {
            assert(!open_at(p, 0) && !cap_at(p, 0) && !bar_at(p, 0) && !close_at(p, 0) && !cmt_at(p, 0));
            assert(!gitem_at(p, 0));
        } else {
            lemma_gfrom_rseq(p, 0, Seq::empty(), true, lim, c);
        }
    }
}

/// A subtree of an IR with no group, capturing or not, no alternation and
/// no assertion has only pieces among its elements ([`cigt`]).
pub proof fn lemma_cigt_plain(nodes: Seq<ir::Node>, k: int, c: int)
    requires
        k < nodes.len(),
        forall|e: int| 0 <= e <= k ==> !(#[trigger] nodes[e].kind is Group) && !(nodes[e].kind is Capture) && !(
        nodes[e].kind is Alternation) && !(nodes[e].kind is Assertion),
    ensures
        forall|j: int| 0 <= j < cigt(nodes, k, c).len() ==> (#[trigger] cigt(nodes, k, c)[j]) is P,
    decreases k, c, 0int,
{
    if 0 <= k && 0 <= c <= 2 {
        if c >= 1 && nodes[k].kind is Concat {
            lemma_cigts_plain(nodes, nodes[k].kind->Concat_0@, k);
        } else if c >= 1 {
            lemma_cigt_plain(nodes, k, c - 1);
        }
    }
}

/// A chain of pieces ([`cigts`] of class 0) below `hi` of an IR with no
/// group, capturing or not, no alternation and no assertion has only
/// pieces among its elements.
pub proof fn lemma_cigts_plain(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    requires
        hi <= nodes.len(),
        forall|e: int| 0 <= e < hi ==> !(#[trigger] nodes[e].kind is Group) && !(nodes[e].kind is Capture) && !(
        nodes[e].kind is Alternation) && !(nodes[e].kind is Assertion),
    ensures
        forall|j: int| 0 <= j < cigts(nodes, ids, hi, 0).len() ==> (#[trigger] cigts(nodes, ids, hi, 0)[j]) is P,
    decreases hi, 0int, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let a = cigts(nodes, ids.drop_last(), hi, 0);
        lemma_cigts_plain(nodes, ids.drop_last(), hi);
        let g: Seq<GTok> = if x < hi { cigt(nodes, x, 0) } else { Seq::empty() };
        if x < hi {
            lemma_cigt_plain(nodes, x, 0);
        }
        assert(cigts(nodes, ids, hi, 0) == a + g);
        assert forall|j: int| 0 <= j < cigts(nodes, ids, hi, 0).len() implies (#[trigger] cigts(nodes, ids, hi, 0)[j]) is P by {
            if j < a.len() {
                assert(cigts(nodes, ids, hi, 0)[j] == a[j]);
            } else {
                assert(cigts(nodes, ids, hi, 0)[j] == g[j - a.len()]);
            }
        }
    }
}

} // verus!
