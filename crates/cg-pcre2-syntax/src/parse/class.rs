//! Character classes: `[...]`, POSIX classes, `\p{..}`, and the extended
//! class syntaxes (`PCRE2_ALT_EXTENDED_CLASS` and `(?[...])`).
//!
//! This follows the class loop of upstream's `parse_regex()`, state for
//! state, so the error codes and offsets match PCRE2 10.49. Nested classes
//! (extended syntax only) are frames on an explicit stack, bounded by
//! upstream's `ECLASS_NEST_LIMIT`; nothing recurses (design 6).
//!
//! The AST shape (design 4.1):
//!
//! - Every `[...]` is a [`NodeKind::Class`]. Without operators its items
//!   are the class contents, with nested classes as [`ClassItem::Nested`].
//!   With operators its only item is a nested [`NodeKind::ClassSetOp`].
//! - An operand of an operator is a nested class used alone, or else a
//!   synthesized non-negated class holding the operand's items.
//! - Operators bind as upstream compiles them: juxtaposition, then `!`,
//!   then `&&`/`&`, then the rest, left to right. A run of one operator is
//!   one n-ary node (`A - B - C` is `Difference(A, B, C)`).
//! - A Perl `( ... )` with operators has no node of its own: it is its
//!   expression. Around a single operand it is a nested class, as upstream
//!   parses it (`(?[(\d)])` is `[[\d]]`, #286).
//! - `\p` names stay unresolved, but an unknown name is rejected here
//!   (`ERROR_UNKNOWN_UNICODE_PROPERTY`), where upstream rejects it, so
//!   that error ordering and `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` match.

use alloc::vec::Vec;
use vstd::prelude::*;

use crate::ast::{
    Assertion, CharType, Class, ClassItem, ClassOperator, ClassSetOp, NodeId, NodeKind, PosixClass,
    Property, Span,
};
use crate::codes;
use crate::units::CodeUnit;

use super::escape::{self, Escape};
use super::{ParseError, Parser, Repeats, opt, try_one, try_push, xopt};

verus! {

/// The deepest class nesting (`ECLASS_NEST_LIMIT`).
const ECLASS_NEST_LIMIT: usize = 15;
/// The most significant characters in a `\p{..}` name: upstream reads it
/// into a 50-unit buffer and fails at the 49th.
const MAX_PROPERTY_NAME: usize = 48;

/// Class parsing state kept across items: the frame stack, kept to reuse
/// its allocation from one class to the next, and the POSIX look-ahead's
/// ledger.
pub(crate) struct State {
    pub(crate) stack: Vec<Level>,
    /// What [`check_posix_syntax`] has scanned in this parse (PW1).
    pub(crate) scans: Ghost<Scans>,
}

impl State {
    pub(crate) fn new() -> (r: State)
        ensures
            r.scans@.last == -1,
            r.scans@.work == 0,
            forall|s: Seq<u8>| #[trigger] r.scans@.wf(s),
            forall|s: Seq<u8>| #[trigger] r.scans@.repeats.wf(s),
            r.scans@.repeats.behind(0),
    {
        let ghost none = super::Brace { last: -1, work: 0, end: 0 };
        let r = State {
            stack: Vec::new(),
            scans: Ghost(
                Scans {
                    last: -1,
                    work: 0,
                    colon: 0,
                    dot: 0,
                    equals: 0,
                    repeats: Repeats {
                        item: none,
                        peek: none,
                        escape: none,
                        reads: none,
                        names: super::Names::none(),
                        props: none,
                    },
                },
            ),
        };
        proof {
            reveal(Scans::wf);
            assert forall|s: Seq<u8>| #[trigger] r.scans@.repeats.wf(s) by {
                super::lemma_brace_none(s, 0);
                super::lemma_brace_none(s, 1);
                super::lemma_brace_none(s, 2);
                super::lemma_brace_none(s, 3);
                super::lemma_names_none(s);
                super::lemma_brace_none(s, 4);
            }
        }
        r
    }
}

/// The ledger of upstream's `check_posix_syntax()` look-ahead over one
/// parse (PW1). CVE-2015-8391 was that look-ahead rescanning the rest of
/// the pattern from every `[:`, quadratic work: here each scan stops at
/// the next `[` and the same terminator, so the scans for one terminator
/// cover disjoint stretches, and `work` (calls plus loop steps) stays at
/// most `colon + dot + equals`, at most three times the pattern length.
// Read only by the proof; the plain build erases the reads.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(crate) struct Scans {
    /// The `[` before the latest scan's terminator, -1 before the first.
    pub(crate) last: int,
    /// Calls plus loop steps, summed over the parse's scans.
    pub(crate) work: int,
    /// Where the latest scan for `:` stopped (0 before the first).
    pub(crate) colon: int,
    /// As `colon`, for `.`.
    pub(crate) dot: int,
    /// As `colon`, for `=`.
    pub(crate) equals: int,
    /// The quantifier look-ahead's ledgers (PW2), kept here so that every
    /// function seen to leave this ledger alone is seen to leave them
    /// alone too.
    pub(crate) repeats: Repeats,
}

/// A POSIX terminator: `:`, `.` or `=`.
pub(crate) open spec fn posix_term(b: u8) -> bool {
    b == 0x3a || b == 0x2e || b == 0x3d
}

/// A `[` at `k`, then the terminator `t`: where a scan for `t` begins.
pub(crate) open spec fn posix_open(s: Seq<u8>, k: int, t: u8) -> bool {
    &&& 0 <= k
    &&& k + 1 < s.len()
    &&& s[k] == 0x5b
    &&& s[k + 1] == t
}

impl Scans {
    /// Where the latest scan for the terminator `t` stopped.
    pub(crate) open spec fn end(self, t: u8) -> int {
        if t == 0x3a {
            self.colon
        } else if t == 0x2e {
            self.dot
        } else {
            self.equals
        }
    }

    /// The ledger after a scan for `t` from the `[` at `k`, which stopped
    /// at `stop` and cost `cost`.
    pub(crate) open spec fn charged(self, k: int, t: u8, stop: int, cost: int) -> Scans {
        Scans {
            last: k,
            work: self.work + cost,
            colon: if t == 0x3a { stop } else { self.colon },
            dot: if t == 0x2e { stop } else { self.dot },
            equals: if t == 0x3a || t == 0x2e { self.equals } else { stop },
            repeats: self.repeats,
        }
    }

    /// The ledger is sound for the pattern bytes `s`: the work is within
    /// the stops, each stop is in the pattern, and no scan for `t` can
    /// begin after `last` and before `t`'s stop.
    pub(crate) closed spec fn wf(self, s: Seq<u8>) -> bool {
        &&& self.work <= self.colon + self.dot + self.equals
        &&& 0 <= self.colon <= s.len()
        &&& 0 <= self.dot <= s.len()
        &&& 0 <= self.equals <= s.len()
        &&& self.last >= -1
        &&& forall|t: u8, k: int| posix_term(t) && self.last < k && #[trigger] posix_open(s, k, t) ==> self.end(t) <= k
    }
}

/// The ledger's soundness does not depend on the quantifier look-ahead's
/// ledgers kept with it (PW2).
pub(crate) proof fn lemma_repeats_apart(a: Scans, b: Scans, s: Seq<u8>)
    requires
        a.wf(s),
        b == (Scans { repeats: b.repeats, ..a }),
    ensures
        b.wf(s),
{
    reveal(Scans::wf);
}

/// PW1: the POSIX look-ahead's work over a whole parse is at most three
/// times the pattern's length.
pub(crate) proof fn lemma_posix_work(sc: Scans, s: Seq<u8>)
    requires
        sc.wf(s),
    ensures
        sc.work <= 3 * s.len(),
{
    reveal(Scans::wf);
}

/// A scan for `t` from the `[` at `k`, past `last`, that met no other
/// `[` and `t` before `stop` and cost at most `stop - k`, keeps the ledger
/// sound.
proof fn lemma_charge(sc: Scans, s: Seq<u8>, k: int, t: u8, stop: int, cost: int)
    requires
        sc.wf(s),
        posix_term(t),
        sc.last < k,
        posix_open(s, k, t),
        k + 1 < stop <= s.len(),
        cost <= stop - k,
        forall|j: int| k + 1 < j < stop ==> !#[trigger] posix_open(s, j, t),
    ensures
        sc.charged(k, t, stop, cost).wf(s),
{
    reveal(Scans::wf);
    assert(sc.end(t) <= k);
    let n = sc.charged(k, t, stop, cost);
    assert forall|u: u8, j: int| posix_term(u) && n.last < j && #[trigger] posix_open(s, j, u) implies n.end(u) <= j by {
        if u == t {
            assert(j != k + 1);
        }
    }
}

/// Upstream's `class_mode_state`. The order matters: the Perl modes are
/// last.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, StructuralEq)]
enum Mode {
    /// An ordinary `[...]`.
    #[default]
    Normal,
    /// A `[...]` under `PCRE2_ALT_EXTENDED_CLASS` (UTS#18 operators).
    AltExt,
    /// The expression level of `(?[...])`, or a `(...)` inside it.
    PerlExt,
    /// A `[...]` inside `(?[...])`: ordinary contents, spaces ignored.
    PerlLeaf,
}

/// Upstream's `class_range_state` (its two "OK" states are one here: they
/// differ only for EBCDIC).
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
enum Range {
    /// A hyphen here is a literal.
    No,
    /// After `a-`: the last item is the range's first character.
    Started,
    /// After a class item such as `\d`: `-]` is allowed, `-a` is not.
    ForbidNo,
    /// After `\d-`.
    ForbidStarted,
    /// After a character: a hyphen starts a range.
    Ok,
}

/// Upstream's `class_op_state`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
enum OpState {
    /// At the start of an expression.
    Empty,
    /// After an operand.
    Operand,
    /// After an operator.
    Operator,
}

/// A finished piece of an extended class expression.
#[derive(Debug)]
enum Token {
    /// Juxtaposed items, and where they are.
    Operand(Vec<ClassItem>, Span),
    /// Perl's `!`, at this offset.
    Not(usize),
    /// A binary operator.
    Binary(ClassOperator),
}

/// One open `[` (or Perl `(`).
#[derive(Debug, Default)]
pub(crate) struct Level {
    /// Where its node's span starts.
    start: usize,
    /// A `(` inside `(?[...])`.
    paren: bool,
    /// `[^`
    negated: bool,
    /// The mode inside it.
    mode: Mode,
    /// The operands and operators before the current operand.
    tokens: Vec<Token>,
    /// The items of the current operand.
    items: Vec<ClassItem>,
    /// Where the current operand is.
    span: Span,
    /// The UTS#18 operator used at this level (`class_op_used`).
    op_used: Option<u32>,
}

impl Level {
    fn new(start: usize, paren: bool, negated: bool, mode: Mode) -> (l: Level)
        ensures
            l.start == start && l.paren == paren && l.negated == negated && l.mode == mode,
            l.tokens@.len() == 0 && l.items@.len() == 0,
    {
        Level {
            start,
            paren,
            negated,
            mode,
            tokens: Vec::new(),
            items: Vec::new(),
            span: Span { start: 0, end: 0 },
            op_used: None,
        }
    }

    /// Adds an item spanning `start..end` to the current operand.
    fn push(&mut self, item: ClassItem, start: usize, end: usize) -> (r: Result<(), ParseError>)
        ensures
            r is Ok ==> final(self).items@ == old(self).items@.push(item),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            final(self).start == old(self).start && final(self).paren == old(self).paren,
            final(self).negated == old(self).negated && final(self).mode == old(self).mode,
            final(self).tokens == old(self).tokens,
    {
        if self.items.is_empty() {
            self.span.start = start;
        }
        self.span.end = end;
        try_push(&mut self.items, item, end)
    }

    /// Ends the current operand, if it has items.
    fn end_operand(&mut self, at: usize) -> Result<(), ParseError> {
        if self.items.is_empty() {
            return Ok(());
        }
        let items = core::mem::take(&mut self.items);
        try_push(&mut self.tokens, Token::Operand(items, self.span), at)
    }
}

/// What opening a class found.
enum Opened {
    /// An empty class (`PCRE2_ALLOW_EMPTY_CLASS`): its node.
    Empty(NodeId),
    /// A class with contents, and its first character and offset.
    Open(Level, u32, usize),
}

/// What to do after one character.
enum Step {
    /// Read the next character.
    Next,
    /// Handle this character (and its offset), already read.
    Again(u32, usize),
    /// The outermost class is finished: its node.
    Done(NodeId),
}

/// The class parser's state, upstream's `class_*` variables.
struct Ctx {
    /// The innermost open class.
    cur: Level,
    /// The classes around it, innermost last.
    stack: Vec<Level>,
    range: Range,
    /// The first character of a started range.
    range_first: u32,
    op: OpState,
    /// The offset after the hyphen of a forbidden range.
    forbid_ptr: usize,
    /// Inside `\Q...\E`.
    in_quote: bool,
    /// The deepest `stack.len()` reached by a non-empty class.
    max_depth: usize,
    /// For `(?[...])`: the outermost class must be followed by `)`.
    perl: bool,
}


/// The character `c` was read at `s`, past the last `[` the POSIX
/// look-ahead scanned from (PW1) and the last `\` the escapes' readers
/// scanned from (PW3), and before `s + 2` the last `{` the property names'
/// loop scanned from (PW3); an ASCII `c` is the one code unit before the
/// cursor.
pub(crate) open spec fn char_read<'p, U: CodeUnit>(p: Parser<'p, U>, c: u32, s: usize) -> bool {
    &&& p.class.scans@.last < s
    &&& p.class.scans@.repeats.reads.last < s
    &&& p.class.scans@.repeats.props.last < s + 2
    &&& c < 0x80 ==> s + 1 == p.pos && p.pattern@[s as int].spec_value() == c
}

/// An ASCII character `c` read as the one code unit at `q` is that unit's
/// byte.
proof fn lemma_ascii_read<'p, U: CodeUnit>(p: Parser<'p, U>, q: int, c: u32)
    requires
        0 <= q < p.pattern@.len(),
        c < 0x80,
        c == p.pattern@[q].spec_value(),
    ensures
        p.bytes()[q] == c,
{
    assert(p.bytes()[q] == super::spec_syntax_byte(p.pattern@[q].spec_value()));
}

// ---- The direct emit's class items (`crate::subset::cls_at`) ----

/// A class item ([`crate::subset::kls_at`]: a sequence's or `[^c]`)
/// starts at `s`, its `[` just read, under options that keep its
/// characters literals.
pub(crate) open spec fn cls_ready<'p, U: CodeUnit>(p: Parser<'p, U>, s: usize) -> bool {
    &&& crate::subset::kls_at(p.pattern@, s as int)
    &&& p.pos == s + 1
    &&& p.options.compile & opt::UTF == 0
    &&& p.options.compile & opt::EXTENDED_MORE == 0
    &&& p.options.compile & opt::ALT_EXTENDED_CLASS == 0
}

/// What parsing the class item at `s` left: the cursor past its `]`, its
/// node ([`crate::subset::item_node`]) added and in the branch, and the
/// rest of the parser as it was but the class parser's kept stack and the
/// quantifier flag.
pub(crate) open spec fn cls_parsed<'p, U: CodeUnit>(p0: Parser<'p, U>, p1: Parser<'p, U>, s: usize) -> bool {
    &&& p1.pos == s + crate::subset::tok_len(p0.pattern@, s as int)
    &&& p1.nodes@.len() == p0.nodes@.len() + 1
    &&& p1.nodes@.drop_last() == p0.nodes@
    &&& crate::subset::item_node(p1.nodes@.last().kind, p0.pattern@, s as int)
    &&& p1.nodes@.last().options == p0.options
    &&& p1.nodes@.last().span == (Span { start: s, end: p1.pos })
    &&& p1.items@.len() == p0.items@.len() + 1
    &&& p1.items@.drop_last() == p0.items@
    &&& p1.items@.last().spec_index() == p0.nodes@.len()
    &&& p1.ok_quantifier
    &&& p1 == Parser { pos: p1.pos, class: p1.class, nodes: p1.nodes, items: p1.items, ok_quantifier: p1.ok_quantifier, ..p0 }
}

/// The class parser in a class item: an ordinary, outermost `[...]` with
/// no operator and no quote.
spec fn cls_base(x: Ctx) -> bool {
    &&& x.cur.mode == Mode::Normal
    &&& !x.cur.paren
    &&& x.cur.tokens@.len() == 0
    &&& x.stack@.len() == 0
    &&& (x.op is Empty || x.op is Operand)
    &&& !x.in_quote
    &&& !x.perl
}

/// [`cls_base`], with no range started.
spec fn cls_ctx(x: Ctx) -> bool {
    &&& cls_base(x)
    &&& (x.range is No || x.range is Ok)
}

/// The atoms of a class item from `f` are parsed up to the one at `b`
/// ([`crate::subset::cls_items`]): `items` are the atoms' before it.
spec fn cls_upto<U: CodeUnit>(items: Seq<ClassItem>, p: Seq<U>, f: int, b: int) -> bool {
    &&& f <= b
    &&& items + crate::subset::cls_items(p, b) == crate::subset::cls_items(p, f)
    &&& b + crate::subset::cls_run(p, b) == f + crate::subset::cls_run(p, f)
}

/// One more atom, at `b`, parsed: its item joins the items before it.
proof fn lemma_cls_upto_step<U: CodeUnit>(items: Seq<ClassItem>, p: Seq<U>, f: int, b: int)
    requires
        0 <= b,
        cls_upto(items, p, f, b),
        b < p.len(),
        crate::subset::cls_char(p[b].spec_value()),
    ensures
        cls_upto(items.push(crate::subset::atom_item(p, b)), p, f, b + crate::subset::atom_len(p, b)),
{
    let n = b + crate::subset::atom_len(p, b);
    assert(crate::subset::cls_items(p, b) == seq![crate::subset::atom_item(p, b)] + crate::subset::cls_items(p, n));
    assert(items.push(crate::subset::atom_item(p, b)) + crate::subset::cls_items(p, n) =~= items + crate::subset::cls_items(p, b));
}

/// `p1` is `p0` with the class node of `level`'s items added, node `id`.
spec fn closed_level<'p, U: CodeUnit>(p0: Parser<'p, U>, p1: Parser<'p, U>, level: Level, id: NodeId) -> bool {
    &&& id.spec_index() == p0.nodes@.len()
    &&& p1.nodes@.len() == p0.nodes@.len() + 1
    &&& p1.nodes@.drop_last() == p0.nodes@
    &&& p1.nodes@.last().kind == NodeKind::Class(Class { negated: level.negated, items: level.items })
    &&& p1.nodes@.last().options == p0.options
    &&& p1.nodes@.last().span == (Span { start: level.start, end: p0.pos })
    &&& p1 == Parser { nodes: p1.nodes, ..p0 }
}

/// A level just opened for a class item at `s`, negated or not.
spec fn level_fresh(l: Level, s: usize, negated: bool) -> bool {
    &&& l.start == s
    &&& !l.paren
    &&& l.negated == negated
    &&& l.mode == Mode::Normal
    &&& l.tokens@.len() == 0
    &&& l.items@.len() == 0
}
const fn ch(b: u8) -> (r: u32)
    ensures
        r == b as u32,
{
    b as u32
}

/// `[[:<:]]` and `[[:>:]]` (after the `[`) and what they stand for.
// verus! needs the lifetime written out.
#[allow(clippy::redundant_static_lifetimes)]
exec const POSIX_WORD_ASSERTIONS: [(&'static [u8], Assertion); 2] = [
    (b"[:<:]]", Assertion::PosixWordStart),
    (b"[:>:]]", Assertion::PosixWordEnd),
];

/// `[` at `start`, with the cursor after it. Also handles `[[:<:]]`,
/// `[[:>:]]` and the POSIX-class-outside-a-class errors. On success the
/// class is added with `Parser::push_atom` (or `push_item`).
pub(crate) fn parse_class<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
        old(p).pos == start + 1,
        old(p).bytes()[start as int] == 0x5b,
        old(p).class.scans@.last < start,
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        cls_ready(*old(p), start) ==> crate::subset::heap_only(r) && (r is Ok ==> cls_parsed(*old(p), *final(p), start)),
{
    proof {
        reveal(crate::subset::cls_meta);
    }
    let ghost cls = cls_ready(*p, start);
    proof {
        if cls {
            crate::subset::lemma_cls_run(p.pattern@, crate::subset::cls_from(p.pattern@, start as int));
            crate::subset::lemma_kls_at(p.pattern@, start as int);
            assert(crate::subset::cls_char(p.pattern@[crate::subset::cls_from(p.pattern@, start as int)].spec_value()));
            assert(p.bytes()[p.pos as int] == p.pattern@[p.pos as int].spec_value() as u8);
        }
    }
    // [[:<:]] and [[:>:]] are \b(?=\w) and \b(?<=\w); both start with `[`.
    if p.peek(0) == Some(b'[') {
        let words = POSIX_WORD_ASSERTIONS;
        let mut k: usize = 0;
        while k < 2
            invariant
                p.inv(),
                *p == *old(p),
                !cls,
                cls == cls_ready(*old(p), start),
            decreases 2 - k,
        {
            let (text, assertion) = words[k];
            if p.starts_with_at(p.pos, text) {
                p.pos += text.len();
                p.push_atom(NodeKind::Assertion(assertion), start)?;
                return Ok(());
            }
            k += 1;
        }
    }
    // A POSIX class outside a class is an error, as in Perl.
    if let Some(b) = p.peek(0) {
        if matches!(b, b':' | b'.' | b'=') {
            if let Some(term) = check_posix_syntax(p, p.pos) {
                let code = if b == b':' {
                    codes::ERROR_POSIX_CLASS_NOT_IN_CLASS
                } else {
                    codes::ERROR_POSIX_NO_SUPPORT_COLLATING
                };
                return Err(p.error(code, term + 2));
            }
        }
    }
    let mode = if p.options.compile & opt::ALT_EXTENDED_CLASS != 0 {
        Mode::AltExt
    } else {
        Mode::Normal
    };
    parse_body(p, start, mode)
}

/// `(?[` at `start`, with the cursor after the `[`: a Perl extended class.
pub(crate) fn parse_perl_extended_class<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    parse_body(p, start, Mode::PerlExt)
}

/// `\p` or `\P` (`negated`) at `start`, with the cursor after the letter:
/// reads `{name}`, `{^name}` or a one-letter name and leaves the cursor
/// after it. The caller adds the node. An error here is subject to
/// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`.
///
/// This is upstream's `get_ucp()`: the syntax errors are
/// `ERROR_MALFORMED_UNICODE_PROPERTY` at the offending character, and an
/// unknown name is `ERROR_UNKNOWN_UNICODE_PROPERTY` after the item.
///
/// The cursor is at the `{` of a name, if there is one, and it is past
/// the last one the name loop scanned from, so the ledger (PW3) charges
/// the loop against the stretch from that `{` to where it stops: the loop
/// goes over no other `{`.
pub(crate) fn parse_property<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    _start: usize,
    negated: bool,
) -> (r: Result<Property, ParseError>)
    requires
        old(p).inv(),
        old(p).class.scans@.repeats.props.last < old(p).pos,
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        final(p).class.scans@ == (Scans {
            repeats: Repeats { props: final(p).class.scans@.repeats.props, ..old(p).class.scans@.repeats },
            ..old(p).class.scans@
        }),
        final(p).class.scans@.repeats.props == old(p).class.scans@.repeats.props
            || final(p).class.scans@.repeats.props.last == old(p).pos,
{
    let ghost k = p.pos as int;
    let Some(c) = p.next_char() else {
        return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
    };
    let mut negated = negated;
    let (name_start, name_end) = if c == ch(b'{') {
        if p.at_end() {
            return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
        }
        proof {
            assert(p.bytes()[k] == 0x7b);
        }
        let ghost s = p.bytes();
        let mut name_start = p.pos;
        let mut caret = false;
        let mut significant = 0usize;
        // The loop's steps so far: one per unit it moved over, since every
        // character it moves on from is ASCII and none is a `{`.
        let ghost mut steps: int = 0;
        loop
            invariant
                p.inv(),
                p.moved_on(*old(p)),
                p.class.scans == old(p).class.scans,
                s == p.bytes(),
                k == old(p).pos,
                0 <= k < s.len(),
                s[k] == 0x7b,
                old(p).class.scans@.repeats.props.last < k,
                k < p.pos,
                steps == p.pos - k - 1,
                forall|j: int| k < j < p.pos ==> #[trigger] s[j] != 0x7b,
                significant <= MAX_PROPERTY_NAME,
                name_start <= p.pos,
            ensures
                p.inv(),
                p.moved_on(*old(p)),
                p.class.scans == old(p).class.scans,
                s == p.bytes(),
                k == old(p).pos,
                k < p.pos,
                steps == p.pos - k - 1,
                forall|j: int| k < j < p.pos ==> #[trigger] s[j] != 0x7b,
                name_start <= p.pos,
            decreases p.pattern@.len() - p.pos,
        {
            let ghost q = p.pos as int;
            proof {
                steps = steps + 1;
            }
            let Some(c) = p.next_char() else {
                p.charge_props(Ghost(k), Ghost(q), Ghost(steps + 1));
                return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
            };
            // Loose matching: these are skipped.
            if matches!(c, 0x09..=0x0d | 0x20 | 0x2d | 0x5f) {
                proof {
                    lemma_ascii_read(*p, q, c);
                }
                continue;
            }
            // A first significant "^" negates.
            if significant == 0 && !caret && c == ch(b'^') {
                proof {
                    lemma_ascii_read(*p, q, c);
                }
                caret = true;
                name_start = p.pos;
                continue;
            }
            if c == ch(b'}') {
                proof {
                    lemma_ascii_read(*p, q, c);
                }
                break;
            }
            // Names are ASCII letters and digits, with "&" (L&), and ":" or
            // "=" between a property and its value; anything else between
            // "&" and "z" is caught by the lookup.
            if !(ch(b'&')..=ch(b'z')).contains(&c) {
                p.charge_props(Ghost(k), Ghost(q), Ghost(steps + 1));
                return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
            }
            proof {
                lemma_ascii_read(*p, q, c);
            }
            significant += 1;
            if significant > MAX_PROPERTY_NAME {
                p.charge_props(Ghost(k), Ghost(q), Ghost(steps + 1));
                return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
            }
        }
        p.charge_props(Ghost(k), Ghost(p.pos as int), Ghost(steps + 1));
        negated = negated != caret;
        (name_start, p.pos.saturating_sub(1))
    } else if matches!(u8::try_from(c), Ok(b) if b.is_ascii_alphabetic()) {
        (p.pos.saturating_sub(1), p.pos)
    } else {
        return Err(p.error_here(codes::ERROR_MALFORMED_UNICODE_PROPERTY));
    };
    // The name is ASCII (checked above), so its units are its bytes. Loose
    // matching allows any number of skipped characters, so the copy is
    // input-sized.
    let mut name = Vec::new();
    let n = name_end.saturating_sub(name_start);
    if crate::room::try_reserve_exact(&mut name, n).is_err() {
        return Err(p.error_here(codes::ERROR_HEAP_FAILED));
    }
    // The units `name_start..name_end` as bytes (`filter_map` of `at`).
    let mut i = name_start;
    while i < name_end
        invariant
            name_start <= i,
            i < name_end ==> name@.len() + (name_end - i) <= n,
            crate::room::spec_capacity(&name) >= n,
        decreases name_end - i,
    {
        if let Some(b) = p.at(i) {
            crate::room::push_within(&mut name, b);
        }
        i += 1;
    }
    if cg_pcre2_unicode::lookup_property(&name).is_none() {
        return Err(p.error_here(codes::ERROR_UNKNOWN_UNICODE_PROPERTY));
    }
    let Some(name) = crate::room::try_boxed(name) else {
        return Err(p.error_here(codes::ERROR_HEAP_FAILED));
    };
    Ok(Property { negated, name })
}

/// Upstream's `check_posix_syntax()`: `pos` is at the `:`, `.` or `=`
/// after a `[`. Returns the offset of the matching terminator, which a `]`
/// follows, or `None` if this is not a POSIX class (an unescaped `]`, or
/// `[` and the terminator, come first).
///
/// The cursor is at `pos`, just after the `[`, and that `[` is past the
/// last one scanned from, so the ledger (PW1) charges this scan against
/// the stretch from its `[` to where it stops.
fn check_posix_syntax<U: CodeUnit>(p: &mut Parser<'_, U>, pos: usize) -> (r: Option<usize>)
    requires
        old(p).inv(),
        pos == old(p).pos,
        1 <= pos < old(p).pattern@.len(),
        posix_term(old(p).bytes()[pos as int]),
        old(p).bytes()[pos - 1] == 0x5b,
        old(p).class.scans@.last < pos - 1,
    ensures
        r matches Some(t) ==> pos < t && t + 2 <= old(p).pattern@.len(),
        final(p).inv(),
        *final(p) == (Parser { class: State { scans: final(p).class.scans, ..old(p).class }, ..*old(p) }),
        final(p).class.scans@.last == pos - 1,
{
    let ghost s = p.bytes();
    let ghost t = s[pos as int];
    let ghost sc = p.class.scans@;
    let ghost k = pos - 1;
    let term = p.at(pos)?;
    let mut i = pos.checked_add(1)?;
    let ghost mut steps: int = 0;
    while p.pattern.len().saturating_sub(i) >= 2
        invariant
            *p == *old(p),
            p.inv(),
            pos == p.pos,
            s == p.bytes(),
            s.len() == p.pattern@.len(),
            sc == old(p).class.scans@,
            sc.wf(s),
            k == pos - 1,
            sc.last < k,
            posix_term(t),
            posix_open(s, k, t),
            t == term,
            pos < i <= s.len(),
            0 <= steps <= i - pos - 1,
            forall|j: int| pos < j < i ==> !#[trigger] posix_open(s, j, t),
        decreases p.pattern@.len() - i,
    {
        proof {
            steps = steps + 1;
        }
        let (b, next) = (p.at(i)?, p.at(i + 1)?);
        if b == b'\\' && (next == b']' || next == b'\\') {
            i += 1;
        } else if (b == b'[' && next == term) || b == b']' {
            proof {
                lemma_charge(sc, s, k, t, i as int, steps + 1);
            }
            p.class.scans = Ghost(sc.charged(k, t, i as int, steps + 1));
            return None;
        } else if b == term && next == b']' {
            proof {
                lemma_charge(sc, s, k, t, i as int, steps + 1);
            }
            p.class.scans = Ghost(sc.charged(k, t, i as int, steps + 1));
            return Some(i);
        }
        i += 1;
    }
    proof {
        lemma_charge(sc, s, k, t, i as int, steps + 1);
    }
    p.class.scans = Ghost(sc.charged(k, t, i as int, steps + 1));
    None
}

/// The POSIX class names.
// verus! needs the lifetime written out.
#[allow(clippy::redundant_static_lifetimes)]
exec const POSIX_CLASSES: [(&'static [u8], PosixClass); 14] = [
    (b"alpha", PosixClass::Alpha),
    (b"lower", PosixClass::Lower),
    (b"upper", PosixClass::Upper),
    (b"alnum", PosixClass::Alnum),
    (b"ascii", PosixClass::Ascii),
    (b"blank", PosixClass::Blank),
    (b"cntrl", PosixClass::Cntrl),
    (b"digit", PosixClass::Digit),
    (b"graph", PosixClass::Graph),
    (b"print", PosixClass::Print),
    (b"punct", PosixClass::Punct),
    (b"space", PosixClass::Space),
    (b"word", PosixClass::Word),
    (b"xdigit", PosixClass::Xdigit),
];

/// The POSIX class named by the code units `start..end` of the pattern
/// (`find` over `POSIX_CLASSES`).
fn posix_class<U: CodeUnit>(p: &Parser<'_, U>, start: usize, end: usize) -> Option<PosixClass> {
    let len = end.checked_sub(start)?;
    let names = POSIX_CLASSES;
    let mut k: usize = 0;
    while k < names.len()
        decreases names@.len() - k,
    {
        if names[k].0.len() == len && p.starts_with_at(start, names[k].0) {
            return Some(names[k].1);
        }
        k += 1;
    }
    None
}

/// The outermost class, whose node spans from `start`; the cursor is after
/// its `[`.
fn parse_body<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
    mode: Mode,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        mode == Mode::Normal && cls_ready(*old(p), start) ==> crate::subset::heap_only(r) && (r is Ok ==> cls_parsed(
            *old(p),
            *final(p),
            start,
        )),
{
    let ghost cls = mode == Mode::Normal && cls_ready(*p, start);
    let ghost p0 = *p;
    let ghost pat = p0.pattern@;
    let ghost f = crate::subset::cls_from(pat, start as int);
    let ghost n = crate::subset::cls_run(pat, f);
    proof {
        if cls {
            crate::subset::lemma_cls_run(pat, f);
            crate::subset::lemma_kls_at(pat, start as int);
        }
    }
    let (level, c, c_start) = match open_level(p, start, false, mode)? {
        Opened::Empty(id) => return p.push_node(id, true),
        Opened::Open(level, c, c_start) => (level, c, c_start),
    };
    let mut stack = core::mem::take(&mut p.class.stack);
    stack.clear();
    let mut ctx = Ctx {
        cur: level,
        stack,
        range: Range::No,
        range_first: 0,
        op: OpState::Empty,
        forbid_ptr: 0,
        in_quote: false,
        max_depth: 0,
        perl: mode == Mode::PerlExt,
    };
    let ghost p1 = *p;
    let mut step = ctx.first(p, c, c_start)?;
    // Where the parse is in the class item: at the atom at `b` (`phase`
    // 0), or in the range there after its first character (1) or its
    // hyphen (2).
    let ghost mut b: int = f;
    let ghost mut phase: int = 0;
    proof {
        if cls {
            assert(ctx.cur.items@ + crate::subset::cls_items(pat, b) =~= crate::subset::cls_items(pat, f));
        }
    }
    loop
        invariant
            p.inv(),
            p.moved_on(*old(p)),
            step matches Step::Again(_, s) ==> s < p.pos,
            step matches Step::Again(c1, s1) ==> char_read(*p, c1, s1),
            p0 == *old(p),
            pat == p0.pattern@,
            cls == (mode == Mode::Normal && cls_ready(p0, start)),
            f == crate::subset::cls_from(pat, start as int),
            n == crate::subset::cls_run(pat, f),
            cls ==> {
                &&& n >= 1
                &&& f + n < pat.len()
                &&& pat[f + n].spec_value() == 0x5d
            },
            cls ==> !(step is Done) ==> {
                &&& cls_base(ctx)
                &&& ctx.cur.start == start && ctx.cur.negated == crate::subset::cls_neg(pat, start as int)
                &&& *p == Parser { pos: p.pos, class: p.class, ..p0 }
            },
            cls ==> !(step is Done) && phase == 0 ==> {
                &&& cls_upto(ctx.cur.items@, pat, f, b)
                &&& ctx.range is No || ctx.range is Ok
                &&& step is Next ==> p.pos == b
                &&& step matches Step::Again(c1, s1) ==> s1 == b && c1 == pat[b].spec_value() && p.pos == b + 1
            },
            cls ==> !(step is Done) && phase != 0 ==> {
                &&& phase == 1 || phase == 2
                &&& crate::subset::cls_range(pat, b)
                &&& ctx.cur.items@.len() > 0
                &&& cls_upto(ctx.cur.items@.drop_last(), pat, f, b)
                &&& ctx.cur.items@.last() == ClassItem::Literal(pat[b].spec_value())
                &&& ctx.range_first == pat[b].spec_value()
                &&& phase == 1 ==> ctx.range is Ok
                &&& phase == 2 ==> ctx.range is Started
                &&& step is Next
                &&& p.pos == b + phase
            },
            cls ==> (step matches Step::Done(id) ==> {
                &&& p.pos == f + n + 1
                &&& id.spec_index() == p0.nodes@.len()
                &&& p.nodes@.len() == p0.nodes@.len() + 1
                &&& p.nodes@.drop_last() == p0.nodes@
                &&& crate::subset::item_node(p.nodes@.last().kind, pat, start as int)
                &&& p.nodes@.last().options == p0.options
                &&& p.nodes@.last().span == (Span { start, end: p.pos })
                &&& *p == Parser { pos: p.pos, class: p.class, nodes: p.nodes, ..p0 }
            }),
        decreases p.pattern@.len() - p.pos, (if step is Again { 1int } else { 0int }),
    {
        match step {
            Step::Next => {
                if p.at_end() {
                    let code = if ctx.cur.mode == Mode::AltExt
                        && ctx.stack.is_empty()
                        && ctx.max_depth == 1
                    {
                        codes::ERROR_ECLASS_HINT_SQUARE_BRACKET
                    } else {
                        codes::ERROR_MISSING_SQUARE_BRACKET
                    };
                    proof {
                        if cls {
                            crate::subset::lemma_cls_run(pat, b);
                            if phase != 0 {
                                assert(b + 2 < pat.len());
                            }
                        }
                    }
                    return Err(p.error_here(code));
                }
                let c_start = p.pos;
                let ghost pc = *p;
                let c = p.next_char().unwrap_or_default();
                let ghost x0 = ctx;
                proof {
                    if cls {
                        assert(c == pat[c_start as int].spec_value());
                        crate::subset::lemma_cls_run(pat, b);
                    }
                }
                step = ctx.item(p, c, c_start)?;
                proof {
                    if cls {
                        lemma_cls_step(x0, ctx, pat, start as int, f, b, phase, c, step);
                        if phase == 0 && b == f + n {
                            assert(ctx.cur.items@.len() >= 0);
                            assert(x0.cur.items@ =~= crate::subset::cls_items(pat, f));
                        }
                        if phase == 0 {
                            if b < f + n {
                                if crate::subset::cls_range(pat, b) {
                                    phase = 1;
                                } else {
                                    b = b + 1;
                                }
                            }
                        } else if phase == 1 {
                            phase = 2;
                        } else {
                            b = b + 3;
                            phase = 0;
                        }
                    }
                }
            }
            Step::Again(c, c_start) => {
                let ghost x0 = ctx;
                proof {
                    if cls {
                        crate::subset::lemma_cls_run(pat, b);
                    }
                }
                step = ctx.item(p, c, c_start)?;
                proof {
                    if cls {
                        lemma_cls_step(x0, ctx, pat, start as int, f, b, phase, c, step);
                        if crate::subset::cls_range(pat, b) {
                            phase = 1;
                        } else {
                            b = b + 1;
                        }
                    }
                }
            }
            Step::Done(id) => {
                p.class.stack = ctx.stack;
                let r = p.push_node(id, true);
                proof {
                    if cls && r is Ok {
                        crate::subset::lemma_kls_at(pat, start as int);
                        assert(p.items@.drop_last() =~= p0.items@);
                    }
                }
                return r;
            }
        }
    }
}


/// One character `c` of the class item at `s`, at the atom at `b` in
/// `phase` ([`parse_body`]), as [`Ctx::item`] takes it from `x0` to `x1`
/// with the result `step`: the parse moves to the next phase, or past the
/// atom, or the class closes.
proof fn lemma_cls_step<U: CodeUnit>(x0: Ctx, x1: Ctx, p: Seq<U>, s: int, f: int, b: int, phase: int, c: u32, step: Step)
    requires
        cls_base(x0),
        x0.cur.start == s,
        phase == 0 ==> cls_upto(x0.cur.items@, p, f, b) && (x0.range is No || x0.range is Ok),
        phase != 0 ==> {
            &&& phase == 1 || phase == 2
            &&& crate::subset::cls_range(p, b)
            &&& x0.cur.items@.len() > 0
            &&& cls_upto(x0.cur.items@.drop_last(), p, f, b)
            &&& x0.cur.items@.last() == ClassItem::Literal(p[b].spec_value())
            &&& x0.range_first == p[b].spec_value()
            &&& phase == 1 ==> x0.range is Ok
            &&& phase == 2 ==> x0.range is Started
        },
        0 <= b + phase < p.len(),
        c == p[b + phase].spec_value(),
        // What `Ctx::item` gives, by case.
        crate::subset::cls_char(c) && (x0.range is No || x0.range is Ok) ==> step is Next && cls_ctx(x1) && x1.cur.start == x0.cur.start && x1.cur.negated == x0.cur.negated
            && x1.range is Ok && x1.range_first == c && x1.cur.items@ == x0.cur.items@.push(ClassItem::Literal(c)),
        crate::subset::cls_char(c) && x0.range is Started && x0.range_first < c && x0.cur.items@.len() > 0 ==> step is Next
            && cls_ctx(x1) && x1.range is No && x1.cur.start == x0.cur.start && x1.cur.negated == x0.cur.negated && x1.cur.items@ == x0.cur.items@.update(
            x0.cur.items@.len() - 1,
            ClassItem::Range { first: x0.range_first, last: c },
        ),
        c == 0x2d && x0.range is Ok ==> step is Next && cls_base(x1) && x1.range is Started && x1.range_first == x0.range_first
            && x1.cur == x0.cur,
    ensures
        phase == 0 && b < p.len() && crate::subset::cls_char(p[b].spec_value()) ==> {
            &&& crate::subset::cls_range(p, b) ==> {
                &&& cls_base(x1) && x1.cur.start == s && x1.cur.negated == x0.cur.negated && step is Next
                &&& x1.cur.items@.len() > 0
                &&& cls_upto(x1.cur.items@.drop_last(), p, f, b)
                &&& x1.cur.items@.last() == ClassItem::Literal(p[b].spec_value())
                &&& x1.range_first == p[b].spec_value()
                &&& x1.range is Ok
            }
            &&& !crate::subset::cls_range(p, b) ==> cls_base(x1) && x1.cur.start == s && x1.cur.negated == x0.cur.negated && step is Next && cls_upto(
                x1.cur.items@,
                p,
                f,
                b + 1,
            ) && (x1.range is No || x1.range is Ok)
        },
        phase == 1 ==> {
            &&& cls_base(x1) && x1.cur.start == s && x1.cur.negated == x0.cur.negated && step is Next
            &&& x1.cur.items@.len() > 0
            &&& cls_upto(x1.cur.items@.drop_last(), p, f, b)
            &&& x1.cur.items@.last() == ClassItem::Literal(p[b].spec_value())
            &&& x1.range_first == p[b].spec_value()
            &&& x1.range is Started
        },
        phase == 2 ==> cls_base(x1) && x1.cur.start == s && x1.cur.negated == x0.cur.negated && step is Next && cls_upto(x1.cur.items@, p, f, b + 3) && x1.range is No,
{
    if phase == 0 && b < p.len() && crate::subset::cls_char(p[b].spec_value()) {
        if crate::subset::cls_range(p, b) {
            assert(x1.cur.items@.drop_last() =~= x0.cur.items@);
        } else {
            lemma_cls_upto_step(x0.cur.items@, p, f, b);
        }
    } else if phase == 2 {
        let pre = x0.cur.items@.drop_last();
        assert(x1.cur.items@ =~= pre.push(crate::subset::atom_item(p, b)));
        lemma_cls_upto_step(pre, p, f, b);
    }
}

/// Reads the start of a class whose `[` (or Perl `(`) is just before the
/// cursor: a `^`, and the `\E`, `\Q\E` and (in extended-more and Perl
/// modes) spaces that may come before or after it. `start` is where the
/// node's span starts.
fn open_level<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
    paren: bool,
    mode: Mode,
) -> (r: Result<Opened, ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        r matches Ok(Opened::Open(_, _, c_start)) ==> c_start < final(p).pos && old(p).pos < final(p).pos,
        r matches Ok(Opened::Open(_, c, c_start)) ==> char_read(*final(p), c, c_start),
        !paren && mode == Mode::Normal && cls_ready(*old(p), start) ==> {
            let f = crate::subset::cls_from(old(p).pattern@, start as int);
            &&& r matches Ok(Opened::Open(level, c, c_start)) && level_fresh(
                level,
                start,
                crate::subset::cls_neg(old(p).pattern@, start as int),
            ) && c == old(p).pattern@[f].spec_value() && c_start == f
            &&& *final(p) == Parser { pos: (f + 1) as usize, ..*old(p) }
        },
{
    let ghost cls = !paren && mode == Mode::Normal && cls_ready(*p, start);
    let ghost pat = p.pattern@;
    let ghost neg = crate::subset::cls_neg(pat, start as int);
    let ghost f = crate::subset::cls_from(pat, start as int);
    proof {
        if cls {
            crate::subset::lemma_cls_run(pat, f);
            crate::subset::lemma_kls_at(pat, start as int);
        }
    }
    let extended_more = p.options.compile & opt::EXTENDED_MORE != 0;
    let mut negated = false;
    let mut c: u32;
    let mut c_start: usize;
    loop
        invariant_except_break
            cls ==> (*p == *old(p) && !negated) || (neg && negated && *p == Parser { pos: (start + 2) as usize, ..*old(p) }),
        invariant
            p.inv(),
            p.moved_on(*old(p)),
            cls == (!paren && mode == Mode::Normal && cls_ready(*old(p), start)),
            pat == old(p).pattern@,
            neg == crate::subset::cls_neg(pat, start as int),
            f == crate::subset::cls_from(pat, start as int),
            cls ==> f < pat.len() && crate::subset::cls_char(pat[f].spec_value()),
        ensures
            p.inv(),
            p.moved_on(*old(p)),
            c_start < p.pos,
            old(p).pos < p.pos,
            char_read(*p, c, c_start),
            cls ==> negated == neg && c == pat[f].spec_value() && c_start == f
                && *p == (Parser { pos: (f + 1) as usize, ..*old(p) }),
        decreases p.pattern@.len() - p.pos,
    {
        if p.at_end() {
            return Err(p.error_here(if paren {
                codes::ERROR_MISSING_CLOSING_PARENTHESIS
            } else {
                codes::ERROR_MISSING_SQUARE_BRACKET
            }));
        }
        c_start = p.pos;
        c = p.next_char().unwrap_or_default();
        proof {
            if cls {
                // A class character is no `\\`, space or tab.
                crate::subset::lemma_cls_char(pat[f].spec_value());
            }
        }
        if mode == Mode::PerlExt {
            break;
        }
        if c == ch(b'\\') {
            if p.peek(0) == Some(b'E') {
                p.pos += 1;
            } else if p.starts_with_at(p.pos, b"Q\\E") {
                p.pos += 3;
            } else {
                break;
            }
        } else if (c == ch(b' ') || c == ch(b'\t')) && (extended_more || mode >= Mode::PerlExt) {
            continue;
        } else if !negated && c == ch(b'^') {
            negated = true;
        } else {
            break;
        }
    }
    if c == ch(b']') && p.opts.options & opt::ALLOW_EMPTY_CLASS != 0 && mode < Mode::PerlExt {
        let class = Class {
            negated,
            items: Vec::new(),
        };
        let id = p.add_node_span(NodeKind::Class(class), Span::new(start, p.pos))?;
        return Ok(Opened::Empty(id));
    }
    Ok(Opened::Open(
        Level::new(start, paren, negated, mode),
        c,
        c_start,
    ))
}

impl Ctx {
    /// The first character of a class just opened: a `]` there is a
    /// literal, except in a Perl expression.
    fn first<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        c: u32,
        c_start: usize,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            c_start < old(p).pos,
            char_read(*old(p), c, c_start),
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            r matches Ok(Step::Again(_, s)) ==> s < final(p).pos,
            r matches Ok(Step::Again(c1, s1)) ==> char_read(*final(p), c1, s1),
            c != 0x5d ==> r == Ok::<Step, ParseError>(Step::Again(c, c_start)) && *final(self) == *old(self)
                && *final(p) == *old(p),
    {
        if c == ch(b']') && self.cur.mode != Mode::PerlExt {
            self.literal(p, c, c_start)?;
            return Ok(Step::Next);
        }
        Ok(Step::Again(c, c_start))
    }

    /// One character `c`, at `c_start`, with the cursor after it.
    fn item<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        c: u32,
        c_start: usize,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            c_start < old(p).pos,
            char_read(*old(p), c, c_start),
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            r matches Ok(Step::Again(_, s)) ==> s < final(p).pos && old(p).pos < final(p).pos,
            r matches Ok(Step::Again(c1, s1)) ==> char_read(*final(p), c1, s1),
            cls_base(*old(self)) && old(p).options.compile & opt::EXTENDED_MORE == 0 ==> {
                &&& crate::subset::cls_char(c) && cls_ctx(*old(self)) ==> {
                    &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
                    &&& r is Ok ==> r == Ok::<Step, ParseError>(Step::Next) && cls_ctx(*final(self)) && final(self).cur.start
                        == old(self).cur.start && final(self).cur.negated == old(self).cur.negated && final(self).range is Ok && final(self).range_first == c
                        && final(self).cur.items@ == old(self).cur.items@.push(ClassItem::Literal(c)) && *final(p) == *old(p)
                }
                &&& crate::subset::cls_char(c) && old(self).range is Started && old(self).range_first < c
                    && old(self).cur.items@.len() > 0 ==> {
                    &&& r == Ok::<Step, ParseError>(Step::Next)
                    &&& cls_ctx(*final(self)) && final(self).range is No && final(self).cur.start == old(self).cur.start && final(self).cur.negated == old(self).cur.negated
                    &&& final(self).cur.items@ == old(self).cur.items@.update(
                        old(self).cur.items@.len() - 1,
                        ClassItem::Range { first: old(self).range_first, last: c },
                    )
                    &&& *final(p) == *old(p)
                }
                &&& c == 0x2d && old(self).range is Ok ==> {
                    &&& r == Ok::<Step, ParseError>(Step::Next)
                    &&& cls_base(*final(self)) && final(self).range is Started && final(self).range_first == old(self).range_first
                    &&& final(self).cur == old(self).cur
                    &&& *final(p) == *old(p)
                }
                &&& c == 0x5d && cls_ctx(*old(self)) ==> {
                    &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
                    &&& r matches Ok(s) ==> s matches Step::Done(id) && closed_level(*old(p), *final(p), old(self).cur, id)
                }
            },
    {
        proof {
            reveal(crate::subset::cls_meta);
        }
        let mode = self.cur.mode;
        let ptr = p.pos;

        // Inside \Q...\E everything but \E is literal. A Perl expression
        // allows only an empty \Q\E.
        if self.in_quote {
            if c == ch(b'\\') && p.peek(0) == Some(b'E') {
                self.in_quote = false;
                p.pos += 1;
                return Ok(Step::Next);
            }
            if mode == Mode::PerlExt {
                return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_CHAR, ptr));
            }
            self.literal(p, c, c_start)?;
            return Ok(Step::Next);
        }

        // Spaces and tabs (only) are skipped in extended-more mode and
        // anywhere in a Perl extended class.
        if (c == ch(b' ') || c == ch(b'\t'))
            && (p.options.compile & opt::EXTENDED_MORE != 0 || mode >= Mode::PerlExt)
        {
            return Ok(Step::Next);
        }

        // POSIX classes, and the unsupported [.ch.] and [=ch=].
        if c == ch(b'[')
            && p.remaining() >= 3
            && matches!(p.at(ptr), Some(b':' | b'.' | b'='))
        {
            proof {
                assert(p.bytes()[c_start as int] == 0x5b);
            }
            if let Some(term) = check_posix_syntax(p, ptr) {
                return self.posix(p, c_start, term);
            }
        }

        // A nested class (extended syntax), or a Perl "(".
        if (c == ch(b'[') && matches!(mode, Mode::AltExt | Mode::PerlExt))
            || (c == ch(b'(') && mode == Mode::PerlExt)
        {
            return self.open_nested(p, c, c_start);
        }

        // The end of a class, or of a Perl "(".
        if c == ch(b']') || (c == ch(b')') && mode == Mode::PerlExt) {
            return self.close(p, c);
        }

        if mode == Mode::PerlExt {
            let binary = match u8::try_from(c) {
                Ok(b'+' | b'|') => Some(ClassOperator::Union),
                Ok(b'-') => Some(ClassOperator::Difference),
                Ok(b'&') => Some(ClassOperator::Intersection),
                Ok(b'^') => Some(ClassOperator::SymmetricDifference),
                _ => None,
            };
            if let Some(op) = binary {
                if self.op != OpState::Operand {
                    return Err(p.error(codes::ERROR_ECLASS_UNEXPECTED_OPERATOR, ptr));
                }
                self.cur.end_operand(ptr)?;
                try_push(&mut self.cur.tokens, Token::Binary(op), ptr)?;
                self.range = Range::No;
                self.op = OpState::Operator;
                return Ok(Step::Next);
            }
            if c == ch(b'!') {
                if self.op == OpState::Operand {
                    return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_EXPR, ptr));
                }
                try_push(&mut self.cur.tokens, Token::Not(c_start), ptr)?;
                self.range = Range::No;
                self.op = OpState::Operator;
                return Ok(Step::Next);
            }
        }

        // A UTS#18 operator: "||", "--", "&&" or "~~".
        if mode == Mode::AltExt {
            if let Ok(b) = u8::try_from(c) {
                if matches!(b, b'|' | b'-' | b'&' | b'~') && p.at(ptr) == Some(b) {
                    return self.alt_operator(p, b);
                }
            }
        }

        if c == ch(b'\\') {
            proof {
                assert(p.bytes()[c_start as int] == 0x5c);
            }
            return self.escape(p, c_start);
        }

        // A Perl expression has no bare literals.
        if mode == Mode::PerlExt {
            return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_CHAR, ptr));
        }

        if c == ch(b'-') {
            match self.range {
                Range::Ok => {
                    self.range = Range::Started;
                    return Ok(Step::Next);
                }
                Range::ForbidNo => {
                    self.cur.push(ClassItem::Literal(c), c_start, ptr)?;
                    self.range = Range::ForbidStarted;
                    self.forbid_ptr = ptr;
                    return Ok(Step::Next);
                }
                _ => {}
            }
        }
        self.literal(p, c, c_start)?;
        Ok(Step::Next)
    }

    /// A character `c` at `start` (upstream's `CLASS_LITERAL`): ends a
    /// started range, or may start one.
    fn literal<U: CodeUnit>(
        &mut self,
        p: &Parser<'_, U>,
        c: u32,
        start: usize,
    ) -> (r: Result<(), ParseError>)
        ensures
            cls_ctx(*old(self)) ==> {
                &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
                &&& r is Ok ==> cls_ctx(*final(self)) && final(self).cur.start == old(self).cur.start && final(self).cur.negated == old(self).cur.negated
                    && final(self).range is Ok && final(self).range_first == c
                    && final(self).cur.items@ == old(self).cur.items@.push(ClassItem::Literal(c))
            },
            cls_base(*old(self)) && old(self).range is Started && old(self).range_first < c && old(self).cur.items@.len() > 0 ==> {
                &&& r is Ok
                &&& cls_ctx(*final(self)) && final(self).range is No && final(self).cur.start == old(self).cur.start && final(self).cur.negated == old(self).cur.negated
                &&& final(self).cur.items@ == old(self).cur.items@.update(
                    old(self).cur.items@.len() - 1,
                    ClassItem::Range { first: old(self).range_first, last: c },
                )
            },
    {
        let ptr = p.pos;
        if self.op == OpState::Operand && self.cur.mode == Mode::PerlExt {
            return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_EXPR, ptr));
        }
        match self.range {
            Range::Started => {
                let first = self.range_first;
                if first > c {
                    return Err(p.error(codes::ERROR_CLASS_RANGE_ORDER, ptr));
                }
                // A one-character range is that character.
                if first != c {
                    let n = self.cur.items.len();
                    if n > 0 {
                        self.cur.items[n - 1] = ClassItem::Range { first, last: c };
                    }
                }
                self.cur.span.end = ptr;
                self.range = Range::No;
            }
            Range::ForbidStarted => {
                return Err(p.error(codes::ERROR_CLASS_INVALID_RANGE, self.forbid_ptr));
            }
            _ => {
                self.cur.push(ClassItem::Literal(c), start, ptr)?;
                self.range = Range::Ok;
                self.range_first = c;
            }
        }
        self.op = OpState::Operand;
        Ok(())
    }

    /// A class item that is not a character (`\d`, `\p{..}`): it may not
    /// be part of a range.
    fn set_item<U: CodeUnit>(
        &mut self,
        p: &Parser<'_, U>,
        item: ClassItem,
        start: usize,
    ) -> (r: Result<Step, ParseError>)
        ensures
            r matches Ok(s) ==> s is Next,
    {
        let ptr = p.pos;
        match self.range {
            Range::Started => return Err(p.error(codes::ERROR_CLASS_INVALID_RANGE, ptr)),
            Range::ForbidStarted => {
                return Err(p.error(codes::ERROR_CLASS_INVALID_RANGE, self.forbid_ptr));
            }
            _ => {}
        }
        if self.op == OpState::Operand && self.cur.mode == Mode::PerlExt {
            return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_EXPR, ptr));
        }
        self.cur.push(item, start, ptr)?;
        self.range = Range::ForbidNo;
        self.op = OpState::Operand;
        Ok(Step::Next)
    }

    /// A hyphen that started a range which did not happen (`a-]`, `a-[`,
    /// `a-&&`) is a literal.
    fn abandon_range(&mut self, end: usize) -> (r: Result<(), ParseError>)
        ensures
            !(old(self).range is Started) ==> r is Ok && *final(self) == *old(self),
    {
        if self.range == Range::Started {
            self.cur.push(ClassItem::Literal(ch(b'-')), end, end)?;
            self.range = Range::No;
        }
        Ok(())
    }

    /// `[:name:]` at `start`, with the cursor at the `:` (or `.` or `=`) and
    /// `term` the offset of the terminator before the `]`.
    fn posix<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        start: usize,
        term: usize,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            old(p).pos < term,
            term + 2 <= old(p).pattern@.len(),
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            !(r matches Ok(Step::Again(_, _))),
    {
        let ptr = p.pos;
        let end = term + 2;
        match self.range {
            // Upstream faults a hyphen before or after a POSIX class.
            Range::Started => return Err(p.error(codes::ERROR_CLASS_INVALID_RANGE, end)),
            Range::ForbidStarted => {
                return Err(p.error(codes::ERROR_CLASS_INVALID_RANGE, self.forbid_ptr));
            }
            _ => {}
        }
        if self.op == OpState::Operand && self.cur.mode == Mode::PerlExt {
            return Err(p.error(codes::ERROR_PERL_ECLASS_UNEXPECTED_EXPR, end));
        }
        if p.at(ptr) != Some(b':') {
            return Err(p.error(codes::ERROR_POSIX_NO_SUPPORT_COLLATING, end));
        }
        let mut name_start = ptr + 1;
        let negated = p.at(name_start) == Some(b'^');
        if negated {
            name_start += 1;
        }
        let class = posix_class(p, name_start, term);
        p.pos = end;
        let Some(class) = class else {
            return Err(p.error(codes::ERROR_UNKNOWN_POSIX_CLASS, end));
        };
        self.cur
            .push(ClassItem::Posix { negated, class }, start, end)?;
        self.range = Range::ForbidNo;
        self.op = OpState::Operand;
        Ok(Step::Next)
    }

    /// A nested `[` (or Perl `(`), `c`, at `start`.
    fn open_nested<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        c: u32,
        start: usize,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            start < old(p).pos,
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            r matches Ok(Step::Again(_, s)) ==> s < final(p).pos && old(p).pos < final(p).pos,
            r matches Ok(Step::Again(c1, s1)) ==> char_read(*final(p), c1, s1),
    {
        let mode = self.cur.mode;
        let paren = c == ch(b'(');
        let new_mode = if !paren && mode == Mode::PerlExt {
            Mode::PerlLeaf
        } else {
            mode
        };
        // "-[" is a literal hyphen.
        self.abandon_range(start)?;
        if self.op == OpState::Operand && mode == Mode::PerlExt {
            return Err(p.error_here(codes::ERROR_PERL_ECLASS_UNEXPECTED_EXPR));
        }
        // The error points at the "[" (or "(").
        if self.stack.len() >= ECLASS_NEST_LIMIT - 1 {
            return Err(p.error(codes::ERROR_ECLASS_NEST_TOO_DEEP, start));
        }
        match open_level(p, start, paren, new_mode)? {
            Opened::Empty(id) => {
                self.cur.push(ClassItem::Nested(id), start, p.pos)?;
                self.range = Range::No;
                self.op = OpState::Operand;
                Ok(Step::Next)
            }
            Opened::Open(level, c, c_start) => {
                let parent = core::mem::replace(&mut self.cur, level);
                try_push(&mut self.stack, parent, p.pos)?;
                self.max_depth = self.max_depth.max(self.stack.len());
                self.range = Range::No;
                self.op = OpState::Empty;
                self.first(p, c, c_start)
            }
        }
    }

    /// `]`, or a Perl `)`, just read.
    fn close<U: CodeUnit>(&mut self, p: &mut Parser<'_, U>, c: u32) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            old(p).pos >= 1,
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            !(r matches Ok(Step::Again(_, _))),
            cls_ctx(*old(self)) && c == 0x5d ==> {
                &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
                &&& r matches Ok(s) ==> s matches Step::Done(id) && closed_level(*old(p), *final(p), old(self).cur, id)
            },
    {
        let ptr = p.pos;
        let mode = self.cur.mode;
        // In a Perl expression "]" closes only the "(?[" and ")" only a "(".
        if mode == Mode::PerlExt {
            if c == ch(b']') && !self.stack.is_empty() {
                return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, ptr - 1));
            }
            if c == ch(b')') && self.stack.is_empty() {
                return Err(p.error(codes::ERROR_UNMATCHED_CLOSING_PARENTHESIS, ptr));
            }
        }
        if self.op == OpState::Operator {
            return Err(p.error(codes::ERROR_ECLASS_EXPECTED_OPERAND, ptr));
        }
        if mode == Mode::PerlExt && self.op == OpState::Empty {
            return Err(p.error(codes::ERROR_PERL_ECLASS_EMPTY_EXPR, ptr));
        }
        // "a-]" ends with a literal hyphen.
        self.abandon_range(ptr - 1)?;

        let Some(parent) = self.stack.pop() else {
            // The outermost class.
            if self.perl {
                if p.at(ptr) != Some(b')') {
                    return Err(p.error(codes::ERROR_PERL_ECLASS_MISSING_CLOSE, ptr));
                }
                p.pos += 1;
            }
            // (`core::mem::take`, whose result Verus does not specify.)
            let mut level = Level::new(0, false, false, Mode::Normal);
            core::mem::swap(&mut level, &mut self.cur);
            return Ok(Step::Done(close_level(p, level)?));
        };
        let level = core::mem::replace(&mut self.cur, parent);
        let start = level.start;
        let id = close_level(p, level)?;
        self.cur.push(ClassItem::Nested(id), start, ptr)?;
        self.range = Range::No;
        self.op = OpState::Operand;
        Ok(Step::Next)
    }

    /// `||`, `--`, `&&` or `~~` (`b` twice), with the cursor at the second
    /// character.
    fn alt_operator<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        b: u8,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            1 <= old(p).pos < old(p).pattern@.len(),
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            !(r matches Ok(Step::Again(_, _))),
    {
        let op_start = p.pos - 1;
        p.pos += 1;
        if p.peek(0) == Some(b) {
            while p.peek(0) == Some(b)
                invariant
                    p.inv(),
                    p.moved_on(*old(p)),
                decreases p.pattern@.len() - p.pos,
            {
                p.pos += 1;
            }
            return Err(p.error_here(codes::ERROR_ECLASS_INVALID_OPERATOR));
        }
        if self.op != OpState::Operand {
            return Err(p.error_here(codes::ERROR_ECLASS_UNEXPECTED_OPERATOR));
        }
        // Different operators need brackets: [A--B&&C] is an error.
        if self.cur.op_used.is_some_and(|used| used != u32::from(b)) {
            return Err(p.error_here(codes::ERROR_ECLASS_MIXED_OPERATORS));
        }
        self.abandon_range(op_start)?;
        let op = match b {
            b'|' => ClassOperator::Union,
            b'-' => ClassOperator::Difference,
            b'&' => ClassOperator::Intersection,
            _ => ClassOperator::SymmetricDifference,
        };
        let pos = p.pos;
        self.cur.end_operand(pos)?;
        try_push(&mut self.cur.tokens, Token::Binary(op), pos)?;
        self.range = Range::No;
        self.op = OpState::Operator;
        self.cur.op_used = Some(u32::from(b));
        Ok(Step::Next)
    }

    /// A backslash at `start`, with the cursor after it, past the last one
    /// the escapes' readers scanned from (PW3), and the `{` after it past
    /// the last one the property names' loop scanned from (PW3).
    fn escape<U: CodeUnit>(
        &mut self,
        p: &mut Parser<'_, U>,
        start: usize,
    ) -> (r: Result<Step, ParseError>)
        requires
            old(p).inv(),
            old(p).pos == start + 1,
            old(p).bytes()[start as int] == 0x5c,
            old(p).class.scans@.repeats.reads.last < start,
            old(p).class.scans@.repeats.props.last < start + 2,
        ensures
            final(p).inv(),
            final(p).moved_on(*old(p)),
            !(r matches Ok(Step::Again(_, _))),
    {
        let after = p.pos;
        let (esc, end) = match escape::check_escape(p, after, true) {
            Ok(v) => v,
            Err(e) => {
                if p.options.extra & xopt::BAD_ESCAPE_IS_LITERAL == 0
                    || self.cur.mode >= Mode::PerlExt
                {
                    return Err(e);
                }
                // The character after the backslash is taken literally.
                p.pos = after;
                let c = p.next_char().unwrap_or(ch(b'\\'));
                self.literal(p, c, start)?;
                return Ok(Step::Next);
            }
        };
        p.pos = end;
        let item = match esc {
            Escape::Literal(c) => {
                self.literal(p, c, start)?;
                return Ok(Step::Next);
            }
            // \b is a backspace in a class, and \k (like \g) is a "k".
            Escape::Assertion(Assertion::WordBoundary) | Escape::K => {
                let c = if esc == Escape::K { ch(b'k') } else { 0x08 };
                self.literal(p, c, start)?;
                return Ok(Step::Next);
            }
            Escape::Quote => {
                self.in_quote = true;
                return Ok(Step::Next);
            }
            Escape::EndQuote => return Ok(Step::Next),
            Escape::Type(CharType::NotNewline) => {
                return Err(p.error_here(codes::ERROR_BACKSLASH_N_IN_CLASS));
            }
            Escape::Type(
                t @ (CharType::Digit
                | CharType::NotDigit
                | CharType::Space
                | CharType::NotSpace
                | CharType::Word
                | CharType::NotWord
                | CharType::HSpace
                | CharType::NotHSpace
                | CharType::VSpace
                | CharType::NotVSpace),
            ) => ClassItem::CharType(t),
            Escape::Property { negated } => ClassItem::Property(parse_property(p, start, negated)?),
            // \B, \R, \X, \A, \Z, \z, \G, \K and \C.
            _ => return Err(p.error_here(codes::ERROR_ESCAPE_INVALID_IN_CLASS)),
        };
        self.set_item(p, item, start)
    }
}

/// Turns a finished level into its node: a class, or the expression of a
/// Perl `(...)`. A Perl `(...)` without operators is a nested class, as
/// upstream parses it, so `(?[(a)])` is an extended class and not the
/// character `a` (#286). The cursor is after its `]` or `)` (and the `)`
/// of `(?[...])`).
fn close_level<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    level0: Level,
) -> (r: Result<NodeId, ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).unmoved(*old(p)),
        level0.tokens@.len() == 0 ==> {
            &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
            &&& r matches Ok(id) ==> closed_level(*old(p), *final(p), level0, id)
        },
{
    let mut level = level0;
    let span = Span::new(level.start, p.pos);
    let items = if level.tokens.is_empty() {
        level.items
    } else {
        level.end_operand(p.pos)?;
        let expr = build_expr(p, level.tokens)?;
        if level.paren {
            return Ok(expr);
        }
        try_one(ClassItem::Nested(expr), p.pos)?
    };
    let class = Class {
        negated: level.negated,
        items,
    };
    let ghost pb = *p;
    let r = p.add_node_span(NodeKind::Class(class), span);
    proof {
        if r is Ok {
            assert(p.nodes@.drop_last() =~= pb.nodes@);
        }
    }
    r
}

/// The node for an operand: a nested class used alone, or a class of its
/// items.
fn operand_node<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    items: Vec<ClassItem>,
    span: Span,
) -> (r: Result<NodeId, ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).unmoved(*old(p)),
{
    if items.len() == 1 {
        if let Some(ClassItem::Nested(id)) = items.first() {
            return Ok(*id);
        }
    }
    let class = Class {
        negated: false,
        items,
    };
    p.add_node_span(NodeKind::Class(class), span)
}

/// One operator applied to `operands` (a single operand is itself).
fn apply<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    op: ClassOperator,
    operands: Vec<(NodeId, Span)>,
) -> (r: Result<(NodeId, Span), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).unmoved(*old(p)),
{
    let Some(first) = operands.first() else {
        return Err(p.error_here(codes::ERROR_INTERNAL_PARSED_OVERFLOW));
    };
    let Some(last) = operands.last() else {
        return Err(p.error_here(codes::ERROR_INTERNAL_PARSED_OVERFLOW));
    };
    if operands.len() == 1 {
        return Ok(*first);
    }
    let span = Span::new(first.1.start, last.1.end);
    // The nodes (`map` and `collect`).
    let mut ids = Vec::new();
    if crate::room::try_reserve_exact(&mut ids, operands.len()).is_err() {
        return Err(p.error_here(codes::ERROR_HEAP_FAILED));
    }
    let mut k: usize = 0;
    while k < operands.len()
        invariant
            k <= operands@.len(),
            ids@.len() == k,
            crate::room::spec_capacity(&ids) >= operands@.len(),
        decreases operands@.len() - k,
    {
        crate::room::push_within(&mut ids, operands[k].0);
        k += 1;
    }
    let operands = ids;
    let id = p.add_node_span(NodeKind::ClassSetOp(ClassSetOp { op, operands }), span)?;
    Ok((id, span))
}

/// Builds the expression of one level from its tokens, which the class
/// loop has checked alternate as `!* operand (binary !* operand)*`.
/// Iterative, with upstream's precedence (`compile_class_binary_loose()`
/// and friends): `!`, then intersection, then the rest, left to right.
fn build_expr<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    tokens: Vec<Token>,
) -> (r: Result<NodeId, ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).unmoved(*old(p)),
{
    // Operands with their "!"s applied, and the binary operators between.
    let mut terms: Vec<(NodeId, Span)> = Vec::new();
    let mut ops: Vec<ClassOperator> = Vec::new();
    let mut nots: Vec<usize> = Vec::new();
    for token in tokens
        invariant
            p.inv(),
            p.unmoved(*old(p)),
    {
        match token {
            Token::Not(at) => try_push(&mut nots, at, at)?,
            Token::Binary(op) => try_push(&mut ops, op, p.pos)?,
            Token::Operand(items, span) => {
                let mut id = operand_node(p, items, span)?;
                let mut span = span;
                loop
                    invariant
                        p.inv(),
                        p.unmoved(*old(p)),
                    decreases nots@.len(),
                {
                    let Some(at) = nots.pop() else { break };
                    span.start = at;
                    let not = ClassSetOp {
                        op: ClassOperator::Not,
                        operands: try_one(id, at)?,
                    };
                    id = p.add_node_span(NodeKind::ClassSetOp(not), span)?;
                }
                try_push(&mut terms, (id, span), p.pos)?;
            }
        }
    }

    // Intersections bind tighter than the other operators.
    let Some(&first) = terms.first() else {
        return Err(p.error_here(codes::ERROR_INTERNAL_PARSED_OVERFLOW));
    };
    let mut loose: Vec<(NodeId, Span)> = Vec::new();
    let mut loose_ops: Vec<ClassOperator> = Vec::new();
    let mut run = try_one(first, p.pos)?;
    // Each operator and the term after it (`zip`).
    let mut k: usize = 0;
    while k < ops.len() && k + 1 < terms.len()
        invariant
            p.inv(),
            p.unmoved(*old(p)),
        decreases ops@.len() - k,
    {
        let op = ops[k];
        let term = terms[k + 1];
        k += 1;
        if op == ClassOperator::Intersection {
            try_push(&mut run, term, p.pos)?;
        } else {
            let done = apply(p, ClassOperator::Intersection, core::mem::take(&mut run))?;
            try_push(&mut loose, done, p.pos)?;
            try_push(&mut loose_ops, op, p.pos)?;
            try_push(&mut run, term, p.pos)?;
        }
    }
    let done = apply(p, ClassOperator::Intersection, run)?;
    try_push(&mut loose, done, p.pos)?;

    // The rest, left to right, a run of one operator as one node.
    let Some(&first) = loose.first() else {
        return Err(p.error_here(codes::ERROR_INTERNAL_PARSED_OVERFLOW));
    };
    let mut acc = try_one(first, p.pos)?;
    let mut acc_op = None;
    // Each operator and the term after it (`zip`).
    let mut k: usize = 0;
    while k < loose_ops.len() && k + 1 < loose.len()
        invariant
            p.inv(),
            p.unmoved(*old(p)),
        decreases loose_ops@.len() - k,
    {
        let op = loose_ops[k];
        let term = loose[k + 1];
        k += 1;
        match acc_op {
            Some(prev) if prev != op => {
                let done = apply(p, prev, core::mem::take(&mut acc))?;
                try_push(&mut acc, done, p.pos)?;
            }
            _ => {}
        }
        acc_op = Some(op);
        try_push(&mut acc, term, p.pos)?;
    }
    let op = acc_op.unwrap_or(ClassOperator::Union);
    Ok(apply(p, op, acc)?.0)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::ParseOptions;

    /// Parses the class at the start of `pattern` directly: the main loop
    /// cannot run in extended mode until #12 lands.
    fn class(pattern: &[u8], options: u32) -> Result<(Class, usize), ParseError> {
        let opts = ParseOptions {
            options,
            ..ParseOptions::default()
        };
        let mut p = Parser::new(pattern, &opts, options);
        p.pos = 1;
        parse_class(&mut p, 0)?;
        let Some(Node {
            kind: NodeKind::Class(c),
            ..
        }) = p.nodes.last()
        else {
            panic!("no class");
        };
        Ok((c.clone(), p.pos))
    }

    use crate::ast::Node;

    #[test]
    fn extended_more_skips_spaces_and_tabs() {
        let x = opt::EXTENDED_MORE;
        let (c, end) = class(b"[ a -\tz ]", x).unwrap();
        assert_eq!(
            c.items,
            [ClassItem::Range {
                first: 0x61,
                last: 0x7a
            }]
        );
        assert_eq!(end, 9);
        let (c, _) = class(b"[ ^ a]", x).unwrap();
        assert!(c.negated);
        assert_eq!(c.items, [ClassItem::Literal(0x61)]);
        // Without it they are literals.
        let (c, _) = class(b"[ a]", 0).unwrap();
        assert_eq!(
            c.items,
            [ClassItem::Literal(0x20), ClassItem::Literal(0x61)]
        );
        // Errors, checked against PCRE2 10.49 with /xx.
        let e = |p: &[u8]| class(p, x).map(|_| ()).unwrap_err();
        let at = |code, offset| ParseError { code, offset };
        assert_eq!(e(b"[a- \\d]"), at(codes::ERROR_CLASS_INVALID_RANGE, 6));
        assert_eq!(e(b"[\\d - z]"), at(codes::ERROR_CLASS_INVALID_RANGE, 5));
        assert_eq!(e(b"[ ^ ]"), at(codes::ERROR_MISSING_SQUARE_BRACKET, 5));
        assert_eq!(e(b"[ ]"), at(codes::ERROR_MISSING_SQUARE_BRACKET, 3));
    }
}
