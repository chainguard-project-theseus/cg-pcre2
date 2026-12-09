//! Group forms beyond the core set, and references: atomic and
//! branch-reset groups, lookaround (symbolic and alphabetic forms),
//! `(*scan_substring:`, script runs, conditionals, recursion and subroutine
//! calls, and `\g`/`\k`/`(?P=`/`(?P>` references.
//!
//! The core groups (`( )`, `(?: )` and named captures) and numeric
//! backreferences `\1`... (with the octal-or-backreference rule, in
//! `escape`) are parsed elsewhere.
//!
//! This follows the `(?`, `(*` and `\g`/`\k` parts of upstream's
//! `parse_regex()`, `read_number()` and `parse_capture_list()`, so error
//! codes and offsets match PCRE2 10.49. References stay unresolved (design
//! 4.1): a signed number is kept as written in [`Reference::Relative`], but
//! it is range-checked against the capture count so far, as upstream does
//! while parsing (`ERROR_ZERO_RELATIVE_REFERENCE`,
//! `ERROR_BAD_SUBPATTERN_REFERENCE`, `ERROR_SUBPATTERN_NUMBER_TOO_BIG`).
//!
//! Errors that upstream raises while compiling rather than parsing are the
//! IR's: an unknown group or name, and too many branches in a conditional
//! group (`ERROR_TOO_MANY_CONDITION_BRANCHES`,
//! `ERROR_DEFINE_TOO_MANY_BRANCHES`). Upstream reports those only when the
//! whole pattern parses, so the parser accepts them.
//!
//! Groups are opened with `Parser::open_group`, which handles `(?|` capture
//! numbering and marks a condition assertion as not quantifiable; the main
//! loop closes them.

use alloc::vec::Vec;
use vstd::prelude::*;

use crate::ast::{
    Condition, GroupKind, LookDirection, Name, NodeId, NodeKind, Recurse, Reference, Span,
};
use crate::codes;
use crate::units::CodeUnit;

use super::escape::Escape;
use super::{MAX_GROUP_NUMBER, Number, ParseError, Parser, eq_ascii, is_digit, try_copy, try_push};

verus! {

/// Group parsing state kept across items (none).
#[derive(Debug, Default)]
pub(crate) struct State {}

/// The largest major or minor number in `(?(VERSION>=x.y)`.
const MAX_VERSION_NUMBER: u32 = 1000;

/// A placeholder for the assertion of an assertion condition, replaced by
/// [`close_conditional`] once the assertion has been parsed.
exec const PENDING_ASSERTION: NodeId = NodeId::new(usize::MAX);

/// What an alphabetic assertion name such as `pla` stands for.
#[derive(Clone, Copy)]
enum Alpha {
    Look(LookDirection, bool, bool),
    ScanSubstring,
    Atomic,
    ScriptRun(bool),
}

/// Upstream's `alasnames` table.
// verus! needs the lifetime written out.
#[allow(clippy::redundant_static_lifetimes)]
exec const ALPHA_NAMES: [(&'static [u8], Alpha); 19] = [
    (b"pla", Alpha::Look(LookDirection::Ahead, false, true)),
    (b"positive_lookahead", Alpha::Look(LookDirection::Ahead, false, true)),
    (b"plb", Alpha::Look(LookDirection::Behind, false, true)),
    (b"positive_lookbehind", Alpha::Look(LookDirection::Behind, false, true)),
    (b"napla", Alpha::Look(LookDirection::Ahead, false, false)),
    (b"non_atomic_positive_lookahead", Alpha::Look(LookDirection::Ahead, false, false)),
    (b"naplb", Alpha::Look(LookDirection::Behind, false, false)),
    (b"non_atomic_positive_lookbehind", Alpha::Look(LookDirection::Behind, false, false)),
    (b"nla", Alpha::Look(LookDirection::Ahead, true, true)),
    (b"negative_lookahead", Alpha::Look(LookDirection::Ahead, true, true)),
    (b"nlb", Alpha::Look(LookDirection::Behind, true, true)),
    (b"negative_lookbehind", Alpha::Look(LookDirection::Behind, true, true)),
    (b"scs", Alpha::ScanSubstring),
    (b"scan_substring", Alpha::ScanSubstring),
    (b"atomic", Alpha::Atomic),
    (b"sr", Alpha::ScriptRun(false)),
    (b"script_run", Alpha::ScriptRun(false)),
    (b"asr", Alpha::ScriptRun(true)),
    (b"atomic_script_run", Alpha::ScriptRun(true)),
];

/// The alphabetic assertion `name` stands for (`ALPHA_NAMES`).
fn alpha_kind(name: &[u32]) -> Option<Alpha> {
    let names = ALPHA_NAMES;
    let mut k: usize = 0;
    while k < names.len()
        decreases names@.len() - k,
    {
        if eq_ascii(name, names[k].0) {
            return Some(names[k].1);
        }
        k += 1;
    }
    None
}

fn lookaround(direction: LookDirection, negated: bool, atomic: bool) -> GroupKind {
    GroupKind::Lookaround {
        direction,
        negated,
        atomic,
    }
}

/// `(?` at `start`, with the cursor after the `?`, followed by one of
/// `| > = ! * < ( R + & P` or a digit (or `-` and a digit): every `(?` form
/// that is not an option setting, a comment, a callout, a named capture,
/// `(?:` or `(?[`. For `P` the next character is `=` or `>`; for `<` it is
/// `=`, `!` or `*`.
pub(crate) fn parse_group<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> Result<(), ParseError>
    requires
        old(p).inv(),
        old(p).pos < old(p).pattern@.len() && old(p).bytes()[old(p).pos as int] == 0x3c
            ==> old(p).pos + 1 < old(p).pattern@.len(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    use LookDirection::{Ahead, Behind};
    // Nothing is kept across items (the main loop owns the group stack).
    let State {} = &p.groups;
    let Some(c) = p.at(p.pos) else {
        return Err(p.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
    };
    let kind = match c {
        b'|' => GroupKind::BranchReset,
        b'>' => GroupKind::Atomic,
        b'=' => lookaround(Ahead, false, true),
        b'!' => lookaround(Ahead, true, true),
        b'*' => lookaround(Ahead, false, false),
        b'<' => {
            let kind = match p.at(p.pos + 1) {
                Some(b'=') => lookaround(Behind, false, true),
                Some(b'!') => lookaround(Behind, true, true),
                _ => lookaround(Behind, false, false),
            };
            p.pos += 2;
            return p.open_group(kind, start);
        }
        b'(' => return parse_condition(p, start),
        b'R' => {
            // (?R) is (?0); it may take a return list.
            p.pos += 1;
            if !matches!(p.at(p.pos), Some(b')' | b'(')) {
                return Err(p.error_here(codes::ERROR_PARENS_QUERY_R_MISSING_CLOSING));
            }
            return recursion_arguments(p, start, Reference::Number(0));
        }
        b'+' if !p.at(p.pos + 1).is_some_and(is_digit) => {
            if p.pos + 1 >= p.pattern.len() {
                return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, p.pos + 1));
            }
            let at = p.forward_char(p.pos + 1);
            return Err(p.error(codes::ERROR_BAD_RELATIVE_REFERENCE, at));
        }
        b'+' | b'-' | b'0'..=b'9' => {
            let target = match read_reference_number(p, p.pos) {
                Ok(Some((r, q))) => {
                    p.pos = q;
                    r
                }
                Err((code, at)) => return Err(p.error(code, at)),
                // Unreachable: a digit follows.
                Ok(None) => return Err(p.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS)),
            };
            return recursion_arguments(p, start, target);
        }
        b'&' => {
            let (name, q) = p.read_name(p.pos, None)?;
            p.pos = q;
            return recursion_arguments(p, start, Reference::Name(name));
        }
        b'P' => {
            p.pos += 1;
            if p.at(p.pos) == Some(b'>') {
                let (name, q) = p.read_name(p.pos, None)?;
                p.pos = q;
                return recursion_arguments(p, start, Reference::Name(name));
            }
            // (?P=name)
            let (name, q) = p.read_name(p.pos, Some(b')'))?;
            p.pos = q;
            p.push_atom(NodeKind::Backref(Reference::Name(name)), start)?;
            return Ok(());
        }
        // Unreachable: the caller only dispatches the characters above.
        _ => return Err(p.error_here(codes::ERROR_INVALID_AFTER_PARENS_QUERY)),
    };
    p.pos += 1;
    p.open_group(kind, start)
}

/// `(*` at `start` followed by a lowercase letter, with the cursor at the
/// `*`: an alphabetic assertion or group such as `(*pla:` or `(*atomic:`.
pub(crate) fn parse_alpha_assertion<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> Result<(), ParseError>
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    let (name, end) = p.read_name(p.pos, None)?;
    if end >= p.pattern.len() {
        return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, end));
    }
    if p.at(end) != Some(b':') {
        let at = p.forward_char(end);
        return Err(p.error(codes::ERROR_ALPHA_ASSERTION_UNKNOWN, at));
    }
    let Some(alpha) = alpha_kind(&name.text) else {
        return Err(p.error(codes::ERROR_ALPHA_ASSERTION_UNKNOWN, end));
    };
    // Only the atomic lookaround assertions may be conditions.
    if p.prev_expect_cond_assert > 0 && !matches!(alpha, Alpha::Look(_, _, true)) {
        return Err(p.error(codes::ERROR_CONDITION_ASSERTION_EXPECTED, end));
    }
    p.pos = end + 1;
    let kind = match alpha {
        Alpha::Look(direction, negated, atomic) => lookaround(direction, negated, atomic),
        Alpha::Atomic => GroupKind::Atomic,
        Alpha::ScriptRun(atomic) => GroupKind::ScriptRun { atomic },
        Alpha::ScanSubstring => {
            let (groups, q) = parse_capture_list(p, p.pos)?;
            p.pos = q;
            GroupKind::ScanSubstring { groups }
        }
    };
    p.open_group(kind, start)
}

/// `\g` or `\k` (`escape` is [`Escape::G`] or [`Escape::K`]) at `start`,
/// with the cursor after the letter: reads the reference, leaves the cursor
/// after it, and returns the node for the caller to add (`Backref` or
/// `Recurse`). An error here is subject to
/// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`.
///
/// The scan is charged to the reference readers' ledger (PW4). An error
/// outside `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` ends the parse, so the
/// cursor moves to the end: a scan that read a name too long there,
/// to the end of its run, closes the ledger.
pub(crate) fn parse_escape_reference<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    Ghost(start): Ghost<int>,
    escape: Escape,
) -> (r: Result<NodeKind, ParseError>)
    requires
        old(p).inv(),
        0 <= start,
        old(p).pos == start + 2,
        old(p).bytes()[start] == 0x5c,
        old(p).bytes()[start + 1] != 0x5c,
        old(p).class.scans@.repeats.names.last < start,
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        final(p).class.scans@ == (super::class::Scans {
            repeats: super::Repeats { names: final(p).class.scans@.repeats.names, ..old(p).class.scans@.repeats },
            ..old(p).class.scans@
        }),
        final(p).options == old(p).options,
        final(p).class.scans@.repeats.names.last == start || (r is Err && old(p).options.extra
            & super::xopt::BAD_ESCAPE_IS_LITERAL == 0),
{
    let lenient = p.options.extra & super::xopt::BAD_ESCAPE_IS_LITERAL != 0;
    let rs = scan_reference(p, escape, lenient);
    let ghost g = rs.1@;
    let r = rs.0;
    match r {
        Ok((_, q)) => p.pos = q,
        // The error ends the parse: nothing reads the cursor again.
        Err(_) if !lenient => p.pos = p.pattern.len(),
        Err(_) => {},
    }
    p.charge_names(Ghost(start), Ghost(g));
    match r {
        Ok((kind, _)) => Ok(kind),
        Err(e) => Err(e),
    }
}

/// What a reference scan from the `\` at `k` did (PW4), as `g`: its front
/// `g.0` is in the pattern and it read no `\` before it, and, if `g.1`,
/// it read the spaces from `g.2` to `g.3` after a name that began at the
/// front. If `g.5`, its work `g.4` is at most three times the units from
/// `k` to the front, plus those spaces, plus `name_slack`; if not, at
/// most three times the units from `k` to the end, plus `name_slack`.
pub(crate) open spec fn ref_read<U: CodeUnit>(p: &Parser<'_, U>, k: int, g: (int, bool, int, int, int, bool)) -> bool {
    &&& k < g.0 <= p.pattern@.len()
    &&& forall|j: int| k < j < g.0 ==> #[trigger] p.bytes()[j] != 0x5c
    &&& g.1 ==> g.0 < g.2 <= g.0 + 128 && super::space_run(p.bytes(), g.2, g.3)
    &&& g.5 ==> g.4 <= 3 * (g.0 - k) + super::name_slack() + (if g.1 {
        g.3 - g.2
    } else {
        0
    })
    &&& !g.5 ==> g.4 <= 3 * (p.bytes().len() - k) + super::name_slack()
}

/// What [`Parser::scan_name`] read (`g`) gives a reference scan whose
/// other readers cost `extra`.
pub(crate) open spec fn name_out(g: (int, int, int, bool, int), extra: int, lenient: bool) -> (
    int,
    bool,
    int,
    int,
    int,
    bool,
) {
    (g.0, g.3, g.1, g.2, extra + g.4, lenient || g.1 - g.0 <= super::MAX_NAME_SIZE)
}

/// A reference's node and the offset after it, or an error, and, ghost,
/// what [`scan_reference`] read ([`ref_read`]).
type RefScanned = (Result<(NodeKind, usize), ParseError>, Ghost<(int, bool, int, int, int, bool)>);

/// [`parse_escape_reference`]'s reading, from the `\` two units before
/// the cursor: the node and the offset after the reference, and, ghost,
/// what it read ([`ref_read`]). `lenient` is
/// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`: the work is bounded then, and
/// otherwise unless the scan read a name too long, which is an error.
fn scan_reference<U: CodeUnit>(
    p: &Parser<'_, U>,
    escape: Escape,
    lenient: bool,
) -> (r: RefScanned)
    requires
        2 <= p.pos <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
        p.bytes()[p.pos - 2] == 0x5c,
        p.bytes()[p.pos - 1] != 0x5c,
    ensures
        r.0 matches Ok((_, q)) ==> p.pos <= q <= p.pattern@.len(),
        ref_read(p, p.pos - 2, r.1@),
        !r.1@.5 ==> r.0 is Err && !lenient,
{
    let ghost k = p.pos - 2;
    let ptr = p.pos;
    // The reference's letter and nothing more: one for the call.
    let ghost short = (k + 2, false, 0int, 0int, 1int, true);
    let delimiter = p.at(ptr);
    if escape != Escape::G {
        // \k<name>, \k'name' or \k{name}.
        let terminator = match delimiter {
            Some(b'<') => b'>',
            Some(b'\'') => b'\'',
            Some(b'{') => b'}',
            _ => return (Err(p.error(codes::ERROR_BACKSLASH_K_SYNTAX, ptr)), Ghost(short)),
        };
        let sn = p.scan_name(ptr, Some(terminator), lenient);
        let ghost out = name_out(sn.1@, 1, lenient);
        return match sn.0 {
            Ok((name, q)) => (Ok((NodeKind::Backref(Reference::Name(name)), q)), Ghost(out)),
            Err(e) => (Err(e), Ghost(out)),
        };
    }
    match delimiter {
        None => (Err(p.error(codes::ERROR_BACKSLASH_G_SYNTAX, ptr)), Ghost(short)),
        // \g<n>, \g'n', \g<name> and \g'name' are subroutine calls. A bad
        // number is reported at the delimiter.
        Some(d @ (b'<' | b'\'')) => {
            let terminator = if d == b'<' { b'>' } else { b'\'' };
            let (target, q, g) = match read_reference_number(p, ptr + 1) {
                Ok(Some((r, q))) => {
                    let ghost g = (q as int, false, 0int, 0int, 4 + (q - ptr), true);
                    if p.at(q) != Some(terminator) {
                        return (Err(p.error(codes::ERROR_MISSING_NUMBER_TERMINATOR, q)), Ghost(g));
                    }
                    (r, q + 1, Ghost(g))
                }
                Err((code, _at)) => {
                    let ghost g = (_at as int, false, 0int, 0int, 3 + (_at - ptr), true);
                    return (Err(p.error(code, ptr)), Ghost(g));
                },
                Ok(None) => {
                    let sn = p.scan_name(ptr, Some(terminator), lenient);
                    let ghost out = name_out(sn.1@, 4, lenient);
                    match sn.0 {
                        Ok((name, q)) => (Reference::Name(name), q, Ghost(out)),
                        Err(e) => return (Err(e), Ghost(out)),
                    }
                }
            };
            (Ok((NodeKind::Recurse(alloc::boxed::Box::new(Recurse {
                target,
                returns: None,
            })), q)), g)
        }
        // \g{n} is a backreference by number, \g{name} by name. A bad
        // number is reported at the brace.
        Some(b'{') => {
            let q0 = p.skip_spaces(ptr + 1);
            match read_reference_number(p, q0) {
                Ok(Some((r, q))) => {
                    let q2 = p.skip_spaces(q);
                    let ghost g = (q2 as int, false, 0int, 0int, 6 + (q2 - ptr), true);
                    if p.at(q2) != Some(b'}') {
                        return (Err(p.error(codes::ERROR_MISSING_NUMBER_TERMINATOR, q2)), Ghost(g));
                    }
                    (numbered_backref(p, r, q2 + 1), Ghost(g))
                }
                Err((code, _at)) => {
                    let ghost g = (_at as int, false, 0int, 0int, 4 + (_at - ptr), true);
                    (Err(p.error(code, ptr)), Ghost(g))
                },
                Ok(None) => {
                    let sn = p.scan_name(ptr, Some(b'}'), lenient);
                    let ghost out = name_out(sn.1@, 5 + (q0 - ptr), lenient);
                    match sn.0 {
                        Ok((name, q)) => (Ok((NodeKind::Backref(Reference::Name(name)), q)), Ghost(out)),
                        Err(e) => (Err(e), Ghost(out)),
                    }
                }
            }
        }
        // \gn, \g+n and \g-n.
        Some(_) => match read_reference_number(p, ptr) {
            Ok(Some((r, q))) => {
                let ghost g = (q as int, false, 0int, 0int, 3 + (q - ptr), true);
                (numbered_backref(p, r, q), Ghost(g))
            }
            Err((code, at)) => {
                let ghost g = (at as int, false, 0int, 0int, 3 + (at - ptr), true);
                (Err(p.error(code, at)), Ghost(g))
            },
            Ok(None) => (Err(p.error(codes::ERROR_BACKSLASH_G_SYNTAX, ptr)), Ghost((k + 2, false, 0int, 0int, 4int, true))),
        },
    }
}

/// A `\g` backreference by number that ends before `q`: `\g0` and `\g{0}`
/// are `ERROR_BAD_SUBPATTERN_REFERENCE`, at `q`. Returns the node and
/// `q`.
fn numbered_backref<U: CodeUnit>(p: &Parser<'_, U>, r: Reference, q: usize) -> (out: Result<(NodeKind, usize), ParseError>)
    ensures
        out matches Ok((_, q1)) ==> q1 == q,
{
    if r == Reference::Number(0) {
        return Err(p.error(codes::ERROR_BAD_SUBPATTERN_REFERENCE, q));
    }
    Ok((NodeKind::Backref(r), q))
}

/// Called at the `)` of a conditional group with its kind and its body
/// (the cursor is after the `)`): returns the node kind to add, a
/// `NodeKind::Group` with the condition completed.
///
/// For an assertion condition the body's first branch starts with the
/// assertion group, possibly after a callout. Both move into the
/// [`Condition::Assertion`], and the branch keeps what follows them. The
/// branch gets the shape the main loop gives any branch (`Empty`, one
/// item, or a `Concat`). Existing nodes are rewritten in place, never
/// moved, and new nodes are only appended, so children still come before
/// their parents. A branch left with one item is replaced by that item,
/// which leaves the old branch node as an unreachable `Empty` leaf.
pub(crate) fn close_conditional<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    kind: GroupKind,
    body: NodeId,
) -> Result<NodeKind, ParseError>
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    if let GroupKind::Conditional(Condition::Assertion { assertion, .. }) = kind {
        if assertion == PENDING_ASSERTION {
            let (callout, assertion, body) = split_assertion(p, body)?;
            let group = alloc::boxed::Box::new(crate::ast::Group {
                kind: GroupKind::Conditional(Condition::Assertion { callout, assertion }),
                child: body,
            });
            return Ok(NodeKind::Group(group));
        }
    }
    Ok(NodeKind::Group(alloc::boxed::Box::new(crate::ast::Group {
        kind,
        child: body,
    })))
}

/// Takes the leading callout and assertion out of the first branch of an
/// assertion condition's `body`. Returns them and the new body.
fn split_assertion<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    body: NodeId,
) -> Result<(Option<NodeId>, NodeId, NodeId), ParseError>
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    let is_assertion = |p: &Parser<'_, U>, id: NodeId| {
        matches!(p.node(id).map(|n| &n.kind), Some(NodeKind::Group(g))
            if matches!(g.kind, GroupKind::Lookaround { .. } | GroupKind::ScanSubstring { .. }))
    };
    let is_callout = |p: &Parser<'_, U>, id: NodeId| {
        matches!(p.node(id).map(|n| &n.kind), Some(NodeKind::Callout(_)))
    };
    let body_start = p.node(body).map_or(p.pos, |n| n.span.start);
    let bad = p.error(codes::ERROR_CONDITION_ASSERTION_EXPECTED, body_start);

    let (first, alternation) = match p.node(body).map(|n| &n.kind) {
        Some(NodeKind::Alternation(branches)) => (*branches.first().ok_or(bad)?, Some(body)),
        Some(_) => (body, None),
        None => return Err(bad),
    };

    // The first branch is the assertion alone.
    if is_assertion(p, first) {
        let end = p.node(first).map_or(p.pos, |n| n.span.end);
        let Some(alternation) = alternation else {
            // The whole body: the yes branch is empty.
            let group_end = p.pos.saturating_sub(1).max(end);
            let empty = p.add_node_span(NodeKind::Empty, Span::new(end, group_end))?;
            return Ok((None, first, empty));
        };
        // Repurpose the alternation node as the empty first branch, and add
        // a new alternation after it.
        let Some(node) = p.node_mut(alternation) else {
            return Err(bad);
        };
        let span = node.span;
        let NodeKind::Alternation(mut branches) =
            core::mem::replace(&mut node.kind, NodeKind::Empty)
        else {
            return Err(bad);
        };
        node.span = Span::new(end, end);
        if let Some(b) = branches.first_mut() {
            *b = alternation;
        }
        let new_body = p.add_node_span(NodeKind::Alternation(branches), span)?;
        return Ok((None, first, new_body));
    }

    // The first branch is a Concat: [callout] assertion rest...
    let items = match p.node(first).map(|n| &n.kind) {
        Some(NodeKind::Concat(items)) => try_copy(items.as_slice(), p.pos)?,
        _ => return Err(bad),
    };
    let mut i = 0;
    let mut callout = None;
    if items.len() > 1 && is_callout(p, items[0]) && is_assertion(p, items[1]) {
        callout = Some(items[0]);
        i = 1;
    }
    let assertion = *items.get(i).ok_or(bad)?;
    if !is_assertion(p, assertion) {
        return Err(bad);
    }
    let rest_start = p.node(assertion).map_or(p.pos, |n| n.span.end);
    // `assertion` is item `i`, so `i + 1` is at most the length.
    if i + 1 > items.len() {
        return Err(bad);
    }
    let rest: Vec<NodeId> = try_copy(vstd::slice::slice_subrange(items.as_slice(), i + 1, items.len()), p.pos)?;
    let Some(node) = p.node_mut(first) else {
        return Err(bad);
    };
    if rest.len() != 1 {
        node.span.start = rest_start;
        node.kind = if rest.is_empty() {
            NodeKind::Empty
        } else {
            NodeKind::Concat(rest)
        };
        return Ok((callout, assertion, body));
    }
    let only = rest[0];
    // One item left: it becomes the branch itself, and the old branch node
    // an unreachable leaf. Nodes are never moved, so ids held elsewhere
    // (such as a callout's) stay valid.
    node.kind = NodeKind::Empty;
    node.span = Span::new(rest_start, rest_start);
    let Some(alternation) = alternation else {
        return Ok((callout, assertion, only));
    };
    if let Some(n) = p.node_mut(alternation) {
        if let NodeKind::Alternation(branches) = &mut n.kind {
            if let Some(b) = branches.first_mut() {
                *b = only;
            }
        }
    }
    Ok((callout, assertion, alternation))
}

// ---- Helpers ----

/// Reads a group number at `pos`, unsigned or signed (relative to the
/// capture count so far), as upstream's `read_number()` with `allow_sign`
/// set to `bracount`. Returns `None` if there is no number (a sign alone is
/// not consumed), the reference and the offset after it, or an error code
/// and the offset after the digits.
fn read_reference_number<U: CodeUnit>(
    p: &Parser<'_, U>,
    pos: usize,
) -> (r: Result<Option<(Reference, usize)>, (i32, usize)>)
    requires
        pos <= p.pattern@.len(),
    ensures
        r matches Ok(Some((_, q))) ==> pos < q <= p.pattern@.len() && forall|j: int| pos <= j < q
            ==> #[trigger] p.bytes()[j] != 0x5c,
        r matches Err((_, at)) ==> pos <= at <= p.pattern@.len() && forall|j: int| pos <= j < at
            ==> #[trigger] p.bytes()[j] != 0x5c,
{
    let base = p.capture_count;
    let sign = p.at(pos);
    match p.read_number(
        pos,
        Some(base),
        MAX_GROUP_NUMBER,
        codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG,
    ) {
        (Number::Missing, _) => Ok(None),
        (Number::Error(code), q) => Err((code, q)),
        (Number::Value(n), q) => {
            // read_number made a signed number absolute; keep it as written.
            let written = match sign {
                Some(b'+') => n.checked_sub(base).and_then(|v| i32::try_from(v).ok()),
                Some(b'-') => base
                    .checked_add(1)
                    .and_then(|b| b.checked_sub(n))
                    .and_then(|v: u32| -> (r: Option<i32>)
                        ensures
                            r matches Some(x) ==> x >= 0,
                        { i32::try_from(v).ok() })
                    .map(|v: i32| -> (r: i32)
                        requires
                            v >= 0,
                        { -v }),
                _ => return Ok(Some((Reference::Number(n), q))),
            };
            match written {
                Some(r) => Ok(Some((Reference::Relative(r), q))),
                None => Err((codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG, q)),
            }
        }
    }
}

/// The optional return list and the `)` of a recursion or subroutine call
/// to `target` (`(?1`, `(?R`, `(?&name`, ...), with the cursor after the
/// target. Adds the call.
fn recursion_arguments<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
    target: Reference,
) -> Result<(), ParseError>
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    let mut returns = None;
    if p.at(p.pos) == Some(b'(') {
        let (list, q) = parse_capture_list(p, p.pos)?;
        p.pos = q;
        returns = Some(list);
    }
    if p.at(p.pos) != Some(b')') {
        return Err(p.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
    }
    p.pos += 1;
    let call = Recurse { target, returns };
    p.push_atom(NodeKind::Recurse(alloc::boxed::Box::new(call)), start)?;
    Ok(())
}

/// A group list `(1,-1,<name>,'name')` at `pos` (upstream's
/// `parse_capture_list()`). Returns the references and the offset after
/// the `)`.
fn parse_capture_list<U: CodeUnit>(
    p: &Parser<'_, U>,
    pos: usize,
) -> (r: Result<(Vec<Reference>, usize), ParseError>)
    requires
        pos <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        r matches Ok((_, q)) ==> pos < q <= p.pattern@.len(),
{
    if p.at(pos) != Some(b'(') {
        return Err(p.error(codes::ERROR_MISSING_OPENING_PARENTHESIS, pos));
    }
    let mut list = Vec::new();
    let mut ptr = pos;
    loop
        invariant
            pos <= ptr < p.pattern@.len(),
        decreases p.pattern@.len() - ptr,
    {
        ptr += 1;
        if ptr >= p.pattern.len() {
            return Err(p.error(codes::ERROR_EXPECTED_CAPTURE_GROUP, ptr));
        }
        let r = match read_reference_number(p, ptr) {
            Ok(Some((r, q))) => {
                if r == Reference::Number(0) {
                    return Err(p.error(codes::ERROR_BAD_SUBPATTERN_REFERENCE, q));
                }
                ptr = q;
                r
            }
            Err((code, at)) => return Err(p.error(code, at)),
            Ok(None) => {
                let terminator = match p.at(ptr) {
                    Some(b'<') => b'>',
                    Some(b'\'') => b'\'',
                    _ => return Err(p.error(codes::ERROR_EXPECTED_CAPTURE_GROUP, ptr)),
                };
                let (name, q) = p.read_name(ptr, Some(terminator))?;
                ptr = q;
                Reference::Name(name)
            }
        };
        try_push(&mut list, r, ptr)?;
        match p.at(ptr) {
            None => return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, ptr)),
            Some(b')') => return Ok((list, ptr + 1)),
            Some(b',') => {}
            Some(_) => return Err(p.error(codes::ERROR_MISSING_CONDITION_CLOSING, ptr)),
        }
    }
}

/// `(?(` at `start`, with the cursor at the second `(`: reads the
/// condition and opens the conditional group.
fn parse_condition<U: CodeUnit>(p: &mut Parser<'_, U>, start: usize) -> Result<(), ParseError>
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
{
    let mut ptr = p.pos + 1;
    let Some(c) = p.at(ptr) else {
        return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, ptr));
    };

    // An assertion follows, possibly after a callout: the main loop reads
    // it as the first item of the body, from the second "(".
    if c == b'?' || c == b'*' {
        let pending = Condition::Assertion {
            callout: None,
            assertion: PENDING_ASSERTION,
        };
        p.open_group(GroupKind::Conditional(pending), start)?;
        p.expect_cond_assert = 2;
        return Ok(());
    }

    let condition = match read_reference_number(p, ptr) {
        Ok(Some((r, q))) => {
            if r == Reference::Number(0) {
                return Err(p.error(codes::ERROR_BAD_SUBPATTERN_REFERENCE, q));
            }
            ptr = q;
            Condition::Group(r)
        }
        Err((code, at)) => return Err(p.error(code, at)),
        Ok(None) if is_version_condition(p, ptr) => {
            let (condition, q) = read_version(p, ptr)?;
            ptr = q;
            condition
        }
        Ok(None) => {
            let (condition, q) = read_condition_name(p, ptr)?;
            ptr = q;
            condition
        }
    };
    if p.at(ptr) != Some(b')') {
        return Err(p.error(codes::ERROR_MISSING_CONDITION_CLOSING, ptr));
    }
    p.pos = ptr + 1;
    p.open_group(GroupKind::Conditional(condition), start)
}

/// Is there a `VERSION` condition at `ptr`? Upstream wants at least ten
/// code units left and something other than `)` after the word.
fn is_version_condition<U: CodeUnit>(p: &Parser<'_, U>, ptr: usize) -> (r: bool)
    ensures
        r ==> ptr + 10 <= p.pattern@.len(),
{
    p.pattern.len().saturating_sub(ptr) >= 10
        && p.starts_with_at(ptr, b"VERSION")
        && p.at(ptr + 7) != Some(b')')
}

/// `VERSION[>]=major[.minor]` at `ptr`, followed by `)`. Returns the
/// condition and the offset of the `)`.
fn read_version<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
) -> (r: Result<(Condition, usize), ParseError>)
    requires
        ptr + 10 <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        r matches Ok((_, q)) ==> ptr < q < p.pattern@.len(),
{
    let syntax = |at: usize, forward: bool| {
        let at = if forward && at < p.pattern.len() {
            p.forward_char(at)
        } else {
            at
        };
        p.error(codes::ERROR_VERSION_CONDITION_SYNTAX, at)
    };
    let mut q = ptr + 7;
    let at_least = p.at(q) == Some(b'>');
    if at_least {
        q += 1;
    }
    // Upstream points one character further on for "=" than for ">=".
    if p.at(q) != Some(b'=') {
        return Err(syntax(q, !at_least));
    }
    q += 1;
    if !p.at(q).is_some_and(is_digit) {
        return Err(syntax(q, !at_least));
    }
    let read = |at: usize| -> (r: Result<(u32, usize), ParseError>)
        requires
            at <= p.pattern@.len(),
        ensures
            r matches Ok((_, q)) ==> at <= q <= p.pattern@.len(),
        { match p.read_number(
        at,
        None,
        MAX_VERSION_NUMBER,
        codes::ERROR_VERSION_CONDITION_SYNTAX,
    ) {
        (Number::Value(n), q) => Ok((n, q)),
        (_, q) => Err(p.error(codes::ERROR_VERSION_CONDITION_SYNTAX, q)),
    } };
    let (major, next) = read(q)?;
    q = next;
    let mut minor = 0;
    if p.at(q) == Some(b'.') {
        q += 1;
        if !p.at(q).is_some_and(is_digit) {
            return Err(syntax(q, true));
        }
        let (n, next) = read(q)?;
        minor = n;
        q = next;
    }
    if p.at(q) != Some(b')') {
        return Err(syntax(q, true));
    }
    let condition = Condition::Version {
        at_least,
        major,
        minor,
    };
    Ok((condition, q))
}

/// A named condition at `ptr`: `R&name)`, `<name>`, `'name'`, or a bare
/// `name)`, where a bare `DEFINE`, `R` or `R` and digits is special. Returns
/// the condition and the offset where its `)` should be.
fn read_condition_name<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
) -> (r: Result<(Condition, usize), ParseError>)
    requires
        1 <= ptr < p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        r matches Ok((_, q)) ==> ptr - 1 <= q <= p.pattern@.len(),
{
    match p.at(ptr) {
        Some(b'R') if p.at(ptr + 1) == Some(b'&') => {
            let (name, q) = p.read_name(ptr + 1, Some(b')'))?;
            Ok((Condition::Recursion(Some(Reference::Name(name))), q - 1))
        }
        Some(d @ (b'<' | b'\'')) => {
            let terminator = if d == b'<' { b'>' } else { b'\'' };
            let (name, q) = p.read_name(ptr, Some(terminator))?;
            Ok((Condition::Group(Reference::Name(name)), q))
        }
        _ => {
            // read_name starts at the code unit before the name.
            let (name, q) = p.read_name(ptr - 1, Some(b')'))?;
            Ok((bare_condition(name), q - 1))
        }
    }
}

/// Whether every code unit of `s` is a decimal digit.
fn all_digits(s: &[u32]) -> (r: bool)
    ensures
        r ==> forall|i: int| 0 <= i < s@.len() ==> 0x30 <= #[trigger] s@[i] <= 0x39,
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            forall|k: int| 0 <= k < i ==> 0x30 <= #[trigger] s@[k] <= 0x39,
        decreases s@.len() - i,
    {
        if !matches!(s[i], 0x30..=0x39) {
            return false;
        }
        i += 1;
    }
    true
}

/// The condition for a bare `(?(name)`: `DEFINE`, `R`, `R` and digits, or
/// a group name. `R` and digits keeps its value, saturated at `u32::MAX`
/// (anything above `MAX_GROUP_NUMBER` is an error only if no group has that
/// name, which the IR decides).
fn bare_condition(name: Name) -> Condition {
    let text: &[u32] = &name.text;
    if eq_ascii(text, b"DEFINE") {
        return Condition::Define;
    }
    if let Some((&r, digits)) = text.split_first() {
        if r == u32::from(b'R') && all_digits(digits) {
            if digits.is_empty() {
                return Condition::Recursion(None);
            }
            // The digits' value, saturated (`fold`).
            let mut n: u32 = 0;
            let mut k: usize = 0;
            while k < digits.len()
                invariant
                    forall|i: int| 0 <= i < digits@.len() ==> 0x30 <= #[trigger] digits@[i] <= 0x39,
                decreases digits@.len() - k,
            {
                n = n.saturating_mul(10).saturating_add(digits[k] - u32::from(b'0'));
                k += 1;
            }
            return Condition::Recursion(Some(Reference::Number(n)));
        }
    }
    Condition::Group(Reference::Name(name))
}

} // verus!
