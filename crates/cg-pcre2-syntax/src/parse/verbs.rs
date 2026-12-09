//! Backtracking control verbs `(*VERB)` and `(*VERB:NAME)`, callouts
//! `(?C...)`, and automatic callouts (`PCRE2_AUTO_CALLOUT`).
//!
//! This follows the verb, callout and `manage_callouts()` code of upstream's
//! `parse_regex()`, so error codes and offsets match PCRE2 10.49.
//!
//! - **Verbs.** A verb name is read here in full, up to its `)`. Upstream
//!   reads it in its main loop with an `inverbname` flag; reading it here
//!   gives the same results because nothing in a name changes the nesting
//!   depth or calls `manage_callouts()`. Under `PCRE2_ALT_VERBNAMES`,
//!   backslash escapes go through `escape::check_escape`, `\Q...\E` quotes,
//!   and with `PCRE2_EXTENDED` as well, white space and `#` comments are
//!   skipped by `options::skip_extended` (white space below 256 is what the
//!   tables' `ctypes` mark as space). The name is kept as characters; the
//!   compiler encodes it in the library's code units. The length limit
//!   (`MAX_MARK`: 255 code units in the 8-bit library, 65535 in the 16-
//!   and 32-bit ones) applies to the name as written, as upstream checks
//!   it, and in UTF mode also to the name as the compiler encodes it: under
//!   `PCRE2_NO_UTF_CHECK` an invalid byte is read as the character of its
//!   value, which takes two bytes, so a name of 128 such bytes is too long
//!   (error 176) rather than an internal error later.
//! - `(*ACCEPT:NAME)` and `(*FAIL:NAME)` are one `Verb` node with a name.
//!   Upstream turns them into `(*MARK:NAME)` followed by the verb; the IR
//!   does that. Only `(*ACCEPT)` may be quantified: upstream wraps it in a
//!   non-capturing group first, and here the `Repeat` node's child is the
//!   verb, which the IR lowers the same way.
//! - **Callouts.** `(?C)`, `(?Cn)` and `(?C"text")` (with every upstream
//!   delimiter) become `Callout` nodes that record the offset after the item
//!   and the length of the next item (the callout block fields).
//! - **Automatic callouts.** [`auto_callout`] is upstream's
//!   `manage_callouts()`. It adds a `CalloutKind::Auto` node before each
//!   item; an item that emits nothing upstream (an option setting that
//!   changes nothing) leaves the previous automatic callout to move forward,
//!   and an explicit callout replaces the automatic callout just before it.

use alloc::{boxed::Box, vec::Vec};
use vstd::prelude::*;

use crate::ast::{Callout, CalloutKind, NodeId, NodeKind, Span, Verb, VerbKind};
use crate::tables::CTYPE_SPACE;
use crate::units::CodeUnit;
use crate::{Width, codes};

use super::escape::{self, Escape};
use super::{MAX_GROUP_NUMBER, Number, ParseError, Parser, is_digit, opt};
use super::{eq_ascii, options, try_push, xopt};

verus! {

/// The longest verb name, in code units (`MAX_MARK` for the 8-bit library).
pub const MAX_MARK: usize = 255;

/// The longest verb name, in code units of `width` (upstream's `MAX_MARK`:
/// the length must fit one code unit of the compiled program, 255 or
/// 65535).
pub const fn max_mark(width: Width) -> usize {
    match width {
        Width::W8 => MAX_MARK,
        Width::W16 | Width::W32 => 65535,
    }
}

/// The largest callout number.
const MAX_CALLOUT_NUMBER: u32 = 255;

/// String callout delimiters, opening and closing (upstream's
/// `callout_start_delims` and `callout_end_delims`).
const CALLOUT_DELIMITERS: [(u8, u8); 8] = [
    (b'`', b'`'),
    (b'\'', b'\''),
    (b'"', b'"'),
    (b'^', b'^'),
    (b'%', b'%'),
    (b'#', b'#'),
    (b'$', b'$'),
    (b'{', b'}'),
];

/// Verb and callout state kept across items.
#[derive(Debug, Default)]
pub(crate) struct State {
    /// Upstream's `previous_callout`: the callout whose `next_item_length`
    /// the next [`auto_callout`] completes.
    previous_callout: Option<NodeId>,
    /// The node count when an automatic `previous_callout` was last added
    /// or moved forward. Every node between it and this count is an
    /// unchanged setting's `SetOptions`, so [`nothing_emitted_since`]
    /// scans only the nodes added since, and each node at most once
    /// (#1642).
    checked_nodes: usize,
    /// Upstream's `after_manual_callout`: positive just after an explicit
    /// callout, so that its next item is skipped before the length is
    /// taken.
    after_manual_callout: i32,
}

impl State {
    /// `after_manual_callout` never goes below 0.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.after_manual_callout >= 0
    }

    /// No callout waits for its length and none was just written: an
    /// automatic callout step with `AUTO_CALLOUT` off does nothing.
    pub(crate) closed spec fn quiet(&self) -> bool {
        self.previous_callout is None && self.after_manual_callout == 0
    }

    /// No callout yet.
    pub(crate) fn new() -> (s: State)
        ensures
            s.wf(),
            s.quiet(),
    {
        State {
            previous_callout: None,
            checked_nodes: 0,
            after_manual_callout: 0,
        }
    }
}

/// Whether a verb takes an argument (upstream's `has_arg`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Arg {
    /// `(*MARK)` and `(*:NAME)`: a non-empty argument is required.
    Required,
    /// The verb may have an argument.
    Optional,
}

/// The verb names (upstream's `verbnames` and `verbs` tables).
// verus! needs the lifetime written out.
#[allow(clippy::redundant_static_lifetimes)]
exec const VERBS: [(&'static [u8], VerbKind, Arg); 9] = [
    (b"", VerbKind::Mark, Arg::Required),
    (b"MARK", VerbKind::Mark, Arg::Required),
    (b"ACCEPT", VerbKind::Accept, Arg::Optional),
    (b"F", VerbKind::Fail, Arg::Optional),
    (b"FAIL", VerbKind::Fail, Arg::Optional),
    (b"COMMIT", VerbKind::Commit, Arg::Optional),
    (b"PRUNE", VerbKind::Prune, Arg::Optional),
    (b"SKIP", VerbKind::Skip, Arg::Optional),
    (b"THEN", VerbKind::Then, Arg::Optional),
];

/// `(*` at `start` not followed by a lowercase letter, `)` or the end, with
/// the cursor at the `*`.
pub(crate) fn parse_verb<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        r is Ok ==> final(p).pos > old(p).pos,
{
    let (name, mut ptr) = p.read_name(p.pos, None)?;
    if !matches!(p.at(ptr), Some(b':' | b')')) {
        return Err(p.error(codes::ERROR_VERB_UNKNOWN, ptr));
    }
    // The verb with this name (`find`).
    let verbs = VERBS;
    let mut k: usize = 0;
    let mut found: Option<(VerbKind, Arg)> = None;
    while k < verbs.len()
        decreases verbs@.len() - k,
    {
        if eq_ascii(&name.text, verbs[k].0) {
            found = Some((verbs[k].1, verbs[k].2));
            break;
        }
        k += 1;
    }
    let Some((kind, arg)) = found else {
        return Err(p.error(codes::ERROR_VERB_UNKNOWN, ptr));
    };
    // An empty argument is no argument.
    if p.at(ptr) == Some(b':') && p.at(ptr + 1) == Some(b')') {
        ptr += 1;
    }
    if arg == Arg::Required && p.at(ptr) != Some(b':') {
        return Err(p.error(codes::ERROR_MARK_MISSING_ARGUMENT, ptr));
    }
    let name = if p.at(ptr) == Some(b':') {
        let (name, end) = read_verb_name(p, ptr + 1)?;
        ptr = end;
        Some(name)
    } else {
        ptr += 1;
        None
    };
    p.pos = ptr;
    let node = NodeKind::Verb(Verb { kind, name });
    if kind == VerbKind::Accept {
        p.push_atom(node, start)?;
    } else {
        p.push_item(node, start)?;
    }
    Ok(())
}

/// Reads a verb's argument starting at `pos` (after the `:`), up to and
/// including its `)`. Returns the characters and the offset after the `)`.
fn read_verb_name<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    pos: usize,
) -> (r: Result<(Box<[u32]>, usize), ParseError>)
    requires
        old(p).inv(),
        pos <= old(p).pattern@.len(),
        old(p).pos <= pos,
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        r matches Ok((_, end)) ==> pos < end <= final(p).pattern@.len() && final(p).pos <= end,
{
    let ghost p0 = *p;
    let alt_verbnames = p.options.compile & opt::ALT_VERBNAMES != 0;
    let skip_space = alt_verbnames && p.options.compile & opt::EXTENDED != 0;
    let mut chars: Vec<u32> = Vec::new();
    let mut ptr = pos;
    let mut in_quote = false;
    loop
        invariant
            p.inv(),
            p.moved_on(p0),
            p0 == *old(p),
            pos <= ptr <= p.pattern@.len(),
            p0.pos <= pos,
            p.pos <= ptr,
        ensures
            p.inv(),
            p.moved_on(p0),
            pos < ptr <= p.pattern@.len(),
            p.pos <= ptr,
        decreases p.pattern@.len() - ptr,
    {
        // A name that runs to the end of the pattern is malformed.
        let Some((c, len)) = p.char_at(ptr) else {
            return Err(p.error(codes::ERROR_VERB_UNKNOWN, ptr));
        };
        let item_start = ptr;
        ptr += len;
        if in_quote {
            if c == u32::from(b'\\') && p.at(ptr) == Some(b'E') {
                in_quote = false;
                ptr += 1;
            } else {
                try_push(&mut chars, c, item_start)?;
            }
            continue;
        }
        if skip_space && is_extended_skip(p, c) {
            p.pos = ptr;
            if options::skip_extended(p, c) {
                ptr = p.pos;
                continue;
            }
        }
        if c == u32::from(b')') {
            // The limit is on code units as written, and on the code units
            // the compiler stores (longer than written only for invalid
            // UTF-8 under PCRE2_NO_UTF_CHECK).
            let max = max_mark(U::WIDTH);
            if item_start - pos > max || encoded_len(p, &chars) > max {
                return Err(p.error(codes::ERROR_VERB_NAME_TOO_LONG, item_start));
            }
            break;
        }
        if c != u32::from(b'\\') || !alt_verbnames {
            try_push(&mut chars, c, item_start)?;
            continue;
        }
        // PCRE2_ALT_VERBNAMES: only escaped characters, \Q and \E. The
        // cursor goes to the escape first: `\N{` there charges the
        // quantifier look-ahead's ledger, which stays behind the cursor
        // (PW2). Whatever follows sets the cursor again before reading it.
        p.pos = ptr;
        let (esc, end) = escape::check_escape(p, ptr, false)?;
        match esc {
            Escape::Literal(c) => try_push(&mut chars, c, item_start)?,
            Escape::BraceU => {
                try_push(&mut chars, u32::from(b'u'), item_start)?;
                try_push(&mut chars, u32::from(b'{'), item_start)?;
            }
            Escape::Quote => in_quote = true,
            Escape::EndQuote => {}
            Escape::G => return Err(backslash_g_error(p, end)),
            _ => return Err(p.error(codes::ERROR_ESCAPE_INVALID_IN_VERB, end)),
        }
        ptr = end;
    }
    let Some(chars) = crate::room::try_boxed(chars) else {
        return Err(p.error(codes::ERROR_HEAP_FAILED, ptr));
    };
    Ok((chars, ptr))
}

/// The length of a verb name in code units as the compiler stores it: UTF
/// of the library's width in UTF mode, one unit per character otherwise.
/// Saturates, which is past [`max_mark`] either way.
fn encoded_len<U: CodeUnit>(p: &Parser<'_, U>, chars: &[u32]) -> usize {
    if !p.utf() {
        return chars.len();
    }
    let mut n: usize = 0;
    for c in chars {
        let len = match (U::WIDTH, *c) {
            (Width::W8, 0..=0x7f) => 1,
            (Width::W8, 0x80..=0x7ff) => 2,
            (Width::W8, 0x800..=0xffff) => 3,
            (Width::W8, _) => 4,
            (Width::W16, 0x1_0000..) => 2,
            _ => 1,
        };
        n = n.saturating_add(len);
    }
    n
}

/// Is `c` white space or `#` in extended mode, so that it is not part of a
/// verb name under `PCRE2_EXTENDED` and `PCRE2_ALT_VERBNAMES`? Below 256
/// these are the characters the tables' `ctypes` mark as space, `#` and
/// NEL; above, U+200E, U+200F, U+2028 and U+2029 (upstream's test in the
/// verb-name branch of `parse_regex()`).
fn is_extended_skip<U: CodeUnit>(p: &Parser<'_, U>, c: u32) -> bool {
    match u8::try_from(c) {
        Ok(b) => b == b'#' || b == 0x85 || p.is_ctype(c, CTYPE_SPACE),
        Err(_) => (c | 1) == 0x200f || (c | 1) == 0x2029,
    }
}

/// The error for `\g` in a verb name, with `pos` after the `g`. It is never
/// valid there, but upstream's `check_escape()` reads the reference first,
/// which decides the error code and offset.
fn backslash_g_error<U: CodeUnit>(p: &Parser<'_, U>, pos: usize) -> ParseError
    requires
        pos <= p.pattern@.len(),
{
    let invalid = |at: usize| p.error(codes::ERROR_ESCAPE_INVALID_IN_VERB, at);
    let read = |at: usize| -> (r: (Number, usize))
        requires
            at <= p.pattern@.len(),
        {
        p.read_number(
            at,
            Some(p.capture_count),
            MAX_GROUP_NUMBER,
            codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG,
        )
    };
    let number_error = |n: u32, at: usize| {
        if n == 0 {
            p.error(codes::ERROR_BAD_SUBPATTERN_REFERENCE, at)
        } else {
            invalid(at)
        }
    };
    match p.at(pos) {
        None => p.error(codes::ERROR_BACKSLASH_G_SYNTAX, pos),
        // \g<name> and \g'name' are subroutine calls.
        Some(b'<' | b'\'') => invalid(pos),
        Some(b'{') => match read(p.skip_spaces(pos + 1)) {
            // \g{name} is a named reference.
            (Number::Missing, _) => invalid(pos),
            (Number::Error(e), _) => p.error(e, pos),
            (Number::Value(n), q) => {
                let q = p.skip_spaces(q);
                if p.at(q) != Some(b'}') {
                    return p.error(codes::ERROR_MISSING_NUMBER_TERMINATOR, q);
                }
                number_error(n, q + 1)
            }
        },
        Some(_) => match read(pos) {
            (Number::Missing, _) => p.error(codes::ERROR_BACKSLASH_G_SYNTAX, pos),
            (Number::Error(e), q) => p.error(e, q),
            (Number::Value(n), q) => number_error(n, q),
        },
    }
}

/// `(?C` at `start`, with the cursor at the `C`.
pub(crate) fn parse_callout<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        r is Ok ==> final(p).pos > old(p).pos,
{
    let mut ptr = p.pos + 1;
    if p.options.extra & xopt::NEVER_CALLOUT != 0 {
        return Err(p.error(codes::ERROR_CALLOUT_CALLER_DISABLED, ptr));
    }
    let Some(first) = p.at(ptr) else {
        return Err(p.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, ptr));
    };

    // A callout may come between (?( and an assertion condition. The count
    // goes down by one for each callout; the main loop checks it.
    p.expect_cond_assert = p.prev_expect_cond_assert.saturating_sub(1);

    let kind = if first != b')' && !is_digit(first) {
        let delimiter_start = ptr;
        // The delimiter pair `first` opens (`find`).
        let mut k: usize = 0;
        let mut found: Option<(u8, u8)> = None;
        while k < 8
            decreases 8 - k,
        {
            if CALLOUT_DELIMITERS[k].0 == first {
                found = Some(CALLOUT_DELIMITERS[k]);
                break;
            }
            k += 1;
        }
        let Some((open, close)) = found else {
            let offset = p.forward_char(ptr);
            return Err(p.error(codes::ERROR_CALLOUT_BAD_STRING_DELIMITER, offset));
        };
        // The text is code units, widened (design 4.9).
        let mut text: Vec<u32> = Vec::new();
        loop
            invariant_except_break
                ptr < p.pattern@.len(),
            invariant
                delimiter_start <= ptr <= p.pattern@.len(),
                p.inv(),
            ensures
                delimiter_start < ptr <= p.pattern@.len(),
            decreases p.pattern@.len() - ptr,
        {
            ptr += 1;
            let Some(u) = p.unit(ptr) else {
                return Err(p.error(codes::ERROR_CALLOUT_NO_STRING_DELIMITER, delimiter_start));
            };
            if u == u32::from(close) {
                ptr += 1;
                // A doubled closing delimiter stands for one.
                if p.at(ptr) != Some(close) {
                    break;
                }
            }
            if crate::room::reserve_one(&mut text).is_err() {
                return Err(p.error(codes::ERROR_HEAP_FAILED, ptr));
            }
            crate::room::push_within(&mut text, u);
        }
        // The string length, delimiters included, must fit the u32 that
        // upstream's parsed pattern keeps it in.
        if u32::try_from(ptr - delimiter_start).is_err() {
            return Err(p.error(codes::ERROR_CALLOUT_STRING_TOO_LONG, ptr));
        }
        let Some(text) = crate::room::try_boxed(text) else {
            return Err(p.error(codes::ERROR_HEAP_FAILED, ptr));
        };
        CalloutKind::String {
            delimiter: u32::from(open),
            text,
            offset: delimiter_start,
        }
    } else {
        // (?C) is callout 0. The number is bounded digit by digit.
        let mut n: u32 = 0;
        loop
            invariant
                p.pos < ptr <= p.pattern@.len(),
                n <= MAX_CALLOUT_NUMBER,
                p.inv(),
                p.moved_on(*old(p)),
            decreases p.pattern@.len() - ptr,
        {
            let Some(b) = p.at(ptr) else { break };
            if !is_digit(b) {
                break;
            }
            ptr += 1;
            n = n * 10 + u32::from(b - b'0');
            if n > MAX_CALLOUT_NUMBER {
                return Err(p.error(codes::ERROR_CALLOUT_NUMBER_TOO_BIG, ptr));
            }
        }
        CalloutKind::Number(n)
    };
    if p.at(ptr) != Some(b')') {
        return Err(p.error(codes::ERROR_MISSING_CALLOUT_CLOSING, ptr));
    }
    ptr += 1;
    p.pos = ptr;

    let callout = Callout {
        kind,
        pattern_position: ptr,
        next_item_length: 0,
    };
    // An automatic callout just before this one is replaced by it. It was
    // added (or moved forward) for this item, so it is the last item of the
    // current branch.
    let previous_auto = match p.verbs.previous_callout {
        Some(id) if is_auto(p, id) && p.options.compile & opt::AUTO_CALLOUT != 0 => Some(id),
        _ => None,
    };
    let id = match previous_auto {
        Some(id) => {
            let options = p.options;
            if let Some(node) = p.node_mut(id) {
                node.kind = NodeKind::Callout(Box::new(callout));
                node.span = Span::new(start, ptr);
                node.options = options;
            }
            id
        }
        None => p.push_item(NodeKind::Callout(Box::new(callout)), start)?,
    };
    p.verbs.previous_callout = Some(id);
    p.verbs.after_manual_callout = 1;
    Ok(())
}

/// Called where upstream's `manage_callouts()` runs: before each item that
/// is not a quantifier (`item_start` is its offset), before each literal in
/// `\Q...\E` and in `PCRE2_LITERAL` mode, and once at the end of the
/// pattern. Completes the previous callout's `next_item_length` and adds an
/// automatic callout under `PCRE2_AUTO_CALLOUT`.
pub(crate) fn auto_callout<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    item_start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).unmoved(*old(p)),
        final(p).stack@.len() == old(p).stack@.len(),
        old(p).verbs.quiet() && old(p).options.compile & opt::AUTO_CALLOUT == 0 ==> r is Ok && *final(p) == *old(p),
{
    // The item just after an explicit callout is skipped, so that the
    // callout's length covers it. The call at the end of the pattern is
    // never skipped.
    if item_start < p.pattern.len() {
        let skip = p.verbs.after_manual_callout > 0;
        p.verbs.after_manual_callout = (p.verbs.after_manual_callout - 1).max(0);
        if skip {
            return Ok(());
        }
    }

    let previous = p.verbs.previous_callout.take();
    if let Some(id) = previous {
        if let Some(node) = p.node_mut(id) {
            if let NodeKind::Callout(c) = &mut node.kind {
                c.next_item_length = item_start.saturating_sub(c.pattern_position);
            }
        }
    }
    if p.options.compile & opt::AUTO_CALLOUT == 0 {
        return Ok(());
    }

    // Move the previous automatic callout forward if nothing was emitted
    // after it, else add a new one. A moved callout starts with length 0,
    // as a new one does: libpcre2 keeps the old length, which at the
    // pattern's end reaches past it (ABI-054).
    let reusable = match previous {
        Some(id) if nothing_emitted_since(p, id) => Some(id),
        _ => None,
    };
    if let Some(id) = reusable {
        if let Some(node) = p.node_mut(id) {
            if let NodeKind::Callout(c) = &mut node.kind {
                c.pattern_position = item_start;
                c.next_item_length = 0;
                node.span = Span::new(item_start, item_start);
            }
        }
        p.verbs.previous_callout = Some(id);
        p.verbs.checked_nodes = p.nodes.len();
        return Ok(());
    }
    let callout = Callout {
        kind: CalloutKind::Auto,
        pattern_position: item_start,
        next_item_length: 0,
    };
    let id = p.add_node_span(
        NodeKind::Callout(Box::new(callout)),
        Span::new(item_start, item_start),
    )?;
    p.push_node(id, false)?;
    p.verbs.previous_callout = Some(id);
    p.verbs.checked_nodes = p.nodes.len();
    Ok(())
}

/// Is node `id` an automatic callout?
fn is_auto<U: CodeUnit>(p: &Parser<'_, U>, id: NodeId) -> bool {
    match p.node(id) {
        Some(n) => matches!(&n.kind, NodeKind::Callout(c) if c.kind == CalloutKind::Auto),
        None => false,
    }
}

/// Upstream reuses an automatic callout when nothing was added to the
/// parsed pattern after it. The only item that adds nothing there is an
/// option setting `(?flags)` that changes no option (comments and
/// extended-mode blanks never reach [`auto_callout`]). This checks that
/// every node added after the callout is such a setting's `SetOptions`
/// with the options in force (a quoted or `PCRE2_LITERAL` character adds
/// a literal; #1642), and that the item at the callout's position is such a
/// setting: `(?`, then option letters (not `P`, `R` or `C`, which start
/// other items), `^`, `-` (not before a digit) or `)`, up to a `)` rather
/// than a `:`, with the options in force unchanged since the callout. The
/// text check also rules out the items that add no node until later: `(`
/// openers, and `|` after a branch of one item.
fn nothing_emitted_since<U: CodeUnit>(p: &Parser<'_, U>, id: NodeId) -> bool {
    let Some(node) = p.node(id) else {
        return false;
    };
    let NodeKind::Callout(c) = &node.kind else {
        return false;
    };
    if c.kind != CalloutKind::Auto || node.options != p.options {
        return false;
    }
    // Every node added since is the `SetOptions` of such a setting, with
    // the options unchanged (upstream adds nothing for it). The nodes
    // below `checked_nodes` were checked when the callout was last added
    // or moved, against the callout's options, which equal `p.options`.
    let Some(next) = id.index().checked_add(1) else {
        return false;
    };
    let mut j = if p.verbs.checked_nodes > next {
        p.verbs.checked_nodes
    } else {
        next
    };
    while j < p.nodes.len()
        decreases p.nodes@.len() - j,
    {
        match &p.nodes[j].kind {
            NodeKind::SetOptions(o) if *o == p.options => {},
            _ => return false,
        }
        j += 1;
    }
    let at = c.pattern_position;
    if p.at(at) != Some(b'(') || p.at(at + 1) != Some(b'?') {
        return false;
    }
    let first_ok = match p.at(at + 2) {
        Some(b'^' | b')') => true,
        Some(b'-') => !matches!(p.at(at + 3), Some(b) if is_digit(b)),
        Some(b) => b.is_ascii_alphabetic() && !matches!(b, b'P' | b'R' | b'C'),
        None => false,
    };
    if !first_ok {
        return false;
    }
    let mut i = at + 2;
    loop
        invariant
            i <= p.pattern@.len(),
        decreases p.pattern@.len() - i,
    {
        let Some(b) = p.at(i) else { break };
        match b {
            b')' => return true,
            b':' => return false,
            _ => i += 1,
        }
    }
    false
}

} // verus!
