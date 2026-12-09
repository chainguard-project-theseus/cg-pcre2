//! The abstract syntax tree of a PCRE2 10.49 pattern (design 4.1).
//!
//! The parser (`crate::parse`) builds it in one pass. The IR is lowered from
//! it. This is a shared contract: later work only adds variants or fields.
//!
//! Nodes live in one arena, [`Ast::nodes`], and refer to their children by
//! [`NodeId`]. Nothing is boxed recursively, so building, dropping,
//! comparing and printing an AST never recurses, however deep the pattern
//! nests (design 6, rule 5).
//!
//! Every node keeps its pattern span in code units and the option bits in
//! force where it was parsed. Names and references are kept unresolved:
//! group numbering, name lookup and the other semantic checks belong to the
//! IR.

use crate::render::{
    Work, push_char, push_chars, push_close, push_dec, push_hex_prefixed, push_kid, push_signed,
    push_unit,
};
#[cfg(verus_keep_ghost)]
use crate::render::{kids_weight, lemma_push, stack_weight};
use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use vstd::prelude::*;

verus! {

/// The index of a node in [`Ast::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(usize);

impl NodeId {
    /// The index this id names, for specifications.
    pub closed spec fn spec_index(self) -> nat {
        self.0 as nat
    }

    /// An id's index fits a `usize`.
    pub proof fn lemma_index_max(a: NodeId)
        ensures
            a.spec_index() <= usize::MAX,
    {
    }

    /// Creates an id for index `index` of [`Ast::nodes`].
    pub const fn new(index: usize) -> (r: NodeId)
        ensures
            r.spec_index() == index,
    {
        NodeId(index)
    }

    /// The index of this node in [`Ast::nodes`].
    pub const fn index(self) -> (r: usize)
        ensures
            r == self.spec_index(),
    {
        self.0
    }
}

/// A half-open range of pattern code units, `start..end`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    /// Offset of the first code unit.
    pub start: usize,
    /// Offset one past the last code unit.
    pub end: usize,
}

impl Span {
    /// The span `start..end`.
    pub const fn new(start: usize, end: usize) -> (r: Span)
        ensures
            r == (Span { start, end }),
    {
        Span { start, end }
    }
}

/// Compile option bits: the `PCRE2_*` compile options and the
/// `PCRE2_EXTRA_*` extra options, with their `pcre2.h` values
/// (`crate::parse::opt` and `crate::parse::xopt`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct OptionBits {
    /// `PCRE2_*` compile options.
    pub compile: u32,
    /// `PCRE2_EXTRA_*` options.
    pub extra: u32,
}

/// A parsed pattern.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ast {
    /// The node arena. Children always have smaller indices than their
    /// parent, and the root is the last node.
    pub nodes: Vec<Node>,
    /// The top-level node: the whole pattern.
    pub root: NodeId,
    /// The pattern-level options: the caller's options plus those set by
    /// start-of-pattern items such as `(*UTF)`.
    pub options: OptionBits,
    /// The start-of-pattern items, in pattern order.
    pub start_items: Vec<StartItem>,
}

impl Ast {
    /// The node with id `id`, or `None` if `id` is not in this AST.
    pub fn get(&self, id: NodeId) -> (r: Option<&Node>)
        ensures
            r is Some <==> id.spec_index() < self.nodes@.len(),
            r matches Some(n) ==> *n == self.nodes@[id.spec_index() as int],
    {
        self.nodes.get(id.index())
    }

    /// The root node. `None` only for an AST built by hand without one.
    pub fn root_node(&self) -> Option<&Node> {
        self.get(self.root)
    }

    /// Group node `id`'s body is empty in upstream's parsed pattern:
    /// nothing, or only option settings that change no option, since
    /// upstream's parser records `META_OPTIONS` only for a change (white
    /// space, comments and `\Q\E` leave no node here either). Upstream's
    /// parser makes a negative lookahead with such a body and no
    /// quantifier `(*FAIL)`, so it compiles no group for it (#1761). Read
    /// by lowering (`ir::Lookaround::empty_body`) and by the compile
    /// driver's recursion-guard walk, so the two agree.
    pub fn empty_body(&self, id: NodeId) -> bool {
        let node = match self.get(id) {
            Some(n) => n,
            None => return false,
        };
        let group = match &node.kind {
            NodeKind::Group(g) => g,
            _ => return false,
        };
        let body = match self.get(group.child) {
            Some(b) => b,
            None => return false,
        };
        let start = node.options;
        match &body.kind {
            NodeKind::Empty => true,
            NodeKind::SetOptions(o) => o.compile == start.compile && o.extra == start.extra,
            NodeKind::Concat(items) => {
                let mut i = 0;
                while i < items.len()
                    invariant
                        i <= items@.len(),
                    decreases items@.len() - i,
                {
                    let same = match self.get(items[i]) {
                        Some(item) => match &item.kind {
                            NodeKind::SetOptions(o) => o.compile == start.compile && o.extra == start.extra,
                            _ => false,
                        },
                        None => false,
                    };
                    if !same {
                        return false;
                    }
                    i += 1;
                }
                true
            },
            _ => false,
        }
    }
}

/// One AST node.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    /// What the node is.
    pub kind: NodeKind,
    /// Where it is in the pattern, in code units.
    pub span: Span,
    /// The options in force where the node was parsed.
    pub options: OptionBits,
}

/// The kinds of node.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// The empty string: an empty pattern, branch or group body.
    Empty,
    /// A literal character: a code point in UTF mode, else a code unit.
    Literal(u32),
    /// `.`
    Dot,
    /// A character-type escape such as `\d` or `\R`.
    CharType(CharType),
    /// `\p{..}` or `\P{..}` outside a class.
    Property(Property),
    /// A bracketed class `[...]`.
    Class(Class),
    /// An operation on classes in extended class syntax
    /// (`PCRE2_ALT_EXTENDED_CLASS` or `(?[...])`).
    ClassSetOp(ClassSetOp),
    /// A zero-width assertion such as `^` or `\b`.
    Assertion(Assertion),
    /// `\K`: reset the reported match start.
    ResetMatchStart,
    /// A sequence of items.
    Concat(Vec<NodeId>),
    /// Alternatives separated by `|`.
    Alternation(Vec<NodeId>),
    /// A parenthesized group (boxed to keep nodes small).
    Group(Box<Group>),
    /// A quantified item.
    Repeat(Repeat),
    /// A backreference: `\1`, `\g{-1}`, `\k<name>`, `(?P=name)`, ...
    Backref(Reference),
    /// A recursion or subroutine call: `(?R)`, `(?1)`, `(?&name)`,
    /// `\g<name>`, ... (boxed to keep nodes small).
    Recurse(Box<Recurse>),
    /// A backtracking control verb such as `(*COMMIT)` or `(*MARK:name)`.
    Verb(Verb),
    /// A callout: `(?C)`, `(?Cn)`, `(?C"text")`, or an automatic callout
    /// (boxed to keep nodes small).
    Callout(Box<Callout>),
    /// An option setting that applies to the rest of the enclosing group,
    /// such as `(?i)`. Holds the option bits in force after it.
    SetOptions(OptionBits),
}

/// Character-type escapes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CharType {
    /// `\d`
    Digit,
    /// `\D`
    NotDigit,
    /// `\s`
    Space,
    /// `\S`
    NotSpace,
    /// `\w`
    Word,
    /// `\W`
    NotWord,
    /// `\h`
    HSpace,
    /// `\H`
    NotHSpace,
    /// `\v`
    VSpace,
    /// `\V`
    NotVSpace,
    /// `\R`: any newline sequence.
    Newline,
    /// `\N`: any character except a newline.
    NotNewline,
    /// `\X`: an extended grapheme cluster.
    ExtendedGrapheme,
    /// `\C`: one code unit.
    CodeUnit,
}

/// Zero-width assertions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Assertion {
    /// `^`
    StartLine,
    /// `$`
    EndLine,
    /// `\A`
    StartSubject,
    /// `\Z`: end of subject or before a final newline.
    EndSubjectOrNewline,
    /// `\z`
    EndSubject,
    /// `\b`
    WordBoundary,
    /// `\B`
    NotWordBoundary,
    /// `\G`: the start of the match attempt.
    StartMatch,
    /// `[[:<:]]`: start of word, as `\b(?=\w)`.
    PosixWordStart,
    /// `[[:>:]]`: end of word, as `\b(?<=\w)`.
    PosixWordEnd,
}

/// A Unicode property item, `\p{..}` or `\P{..}`, unresolved.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Property {
    /// True for `\P`, or for `\p{^..}`.
    pub negated: bool,
    /// The name as written, without braces or the `^`.
    pub name: Box<[u8]>,
}

/// A bracketed class.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Class {
    /// True for `[^...]`.
    pub negated: bool,
    /// The items, in pattern order.
    pub items: Vec<ClassItem>,
}

/// One item of a bracketed class.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClassItem {
    /// A single character.
    Literal(u32),
    /// A range `first-last`, inclusive.
    Range {
        /// The first character.
        first: u32,
        /// The last character.
        last: u32,
    },
    /// A character-type escape such as `\d` inside the class.
    CharType(CharType),
    /// A POSIX class such as `[:alpha:]` or `[:^digit:]`.
    Posix {
        /// True for `[:^name:]`.
        negated: bool,
        /// Which class.
        class: PosixClass,
    },
    /// `\p{..}` or `\P{..}`.
    Property(Property),
    /// A nested class or class operation (extended class syntax): a
    /// [`NodeKind::Class`] or [`NodeKind::ClassSetOp`] node.
    Nested(NodeId),
}

/// POSIX class names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PosixClass {
    /// `[:alpha:]`
    Alpha,
    /// `[:lower:]`
    Lower,
    /// `[:upper:]`
    Upper,
    /// `[:alnum:]`
    Alnum,
    /// `[:ascii:]`
    Ascii,
    /// `[:blank:]`
    Blank,
    /// `[:cntrl:]`
    Cntrl,
    /// `[:digit:]`
    Digit,
    /// `[:graph:]`
    Graph,
    /// `[:print:]`
    Print,
    /// `[:punct:]`
    Punct,
    /// `[:space:]`
    Space,
    /// `[:word:]`
    Word,
    /// `[:xdigit:]`
    Xdigit,
}

/// An operation in extended class syntax.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassSetOp {
    /// The operator.
    pub op: ClassOperator,
    /// The operands: [`NodeKind::Class`] or [`NodeKind::ClassSetOp`] nodes.
    /// One operand for [`ClassOperator::Not`], two or more otherwise.
    pub operands: Vec<NodeId>,
}

/// Extended class operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClassOperator {
    /// Union: Perl's `+` or `|`.
    Union,
    /// Intersection: `&&`, or Perl's `&`.
    Intersection,
    /// Difference: `--`, or Perl's `-`.
    Difference,
    /// Symmetric difference: `~~`, or Perl's `^`.
    SymmetricDifference,
    /// Complement: Perl's `!`.
    Not,
}

/// A parenthesized group.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// What kind of group.
    pub kind: GroupKind,
    /// The body: an [`NodeKind::Alternation`] when it has several branches.
    pub child: NodeId,
}

/// The kinds of group.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroupKind {
    /// `( )`, `(?<name> )`, `(?'name' )` or `(?P<name> )`. Numbering is the
    /// IR's job.
    Capture {
        /// The name, if any.
        name: Option<Name>,
    },
    /// `(?: )`, or `( )` under `PCRE2_NO_AUTO_CAPTURE`.
    NonCapture,
    /// `(?flags: )`: a non-capturing group whose body runs with these option
    /// bits (the values in force after the change).
    ScopedOptions(OptionBits),
    /// `(?> )` or `(*atomic: )`.
    Atomic,
    /// `(?| )`: each branch numbers its captures from the same start.
    BranchReset,
    /// A lookaround assertion: `(?= )`, `(?! )`, `(?<= )`, `(?<! )`, the
    /// non-atomic `(?* )` and `(?<* )`, and the alphabetic forms such as
    /// `(*pla: )` and `(*naplb: )`.
    Lookaround {
        /// Ahead or behind.
        direction: LookDirection,
        /// True for the negative forms.
        negated: bool,
        /// False for the non-atomic forms.
        atomic: bool,
    },
    /// `(*scan_substring:(grouplist) )` or `(*scs:(grouplist) )`.
    ScanSubstring {
        /// The groups whose captured substrings are scanned.
        groups: Vec<Reference>,
    },
    /// `(*script_run: )`/`(*sr: )`, or the atomic `(*atomic_script_run: )`/
    /// `(*asr: )`.
    ScriptRun {
        /// True for the atomic forms.
        atomic: bool,
    },
    /// A conditional group `(?(condition)yes|no)`. The body has one or two
    /// branches (more is a semantic error the IR reports).
    Conditional(Condition),
}

/// Lookaround direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LookDirection {
    /// Lookahead.
    Ahead,
    /// Lookbehind.
    Behind,
}

/// The condition of a conditional group.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    /// `(?(n)`, `(?(+n)`, `(?(-n)`, `(?(<name>)`, `(?('name')` or
    /// `(?(name)`: has the group been set?
    Group(Reference),
    /// `(?(R)` (`None`), `(?(Rn)` or `(?(R&name)`: is a recursion active?
    /// As upstream does, the IR first checks for a group actually named
    /// `R`/`Rn`.
    Recursion(Option<Reference>),
    /// `(?(DEFINE)`. As upstream does, the IR first checks for a group
    /// named `DEFINE`.
    Define,
    /// `(?(VERSION>=x.y)` or `(?(VERSION=x.y)`.
    Version {
        /// True for `>=`, false for `=`.
        at_least: bool,
        /// The major version.
        major: u32,
        /// The minor version (0 if omitted).
        minor: u32,
    },
    /// An assertion condition such as `(?(?=a)...)`: the assertion group
    /// node, possibly preceded by a callout node.
    Assertion {
        /// A callout written before the assertion, if any.
        callout: Option<NodeId>,
        /// The assertion: a [`GroupKind::Lookaround`] group node.
        assertion: NodeId,
    },
}

/// A group name as written in the pattern.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    /// The name's code units, widened to `u32` (design 4.9).
    pub text: Box<[u32]>,
    /// The offset of its first code unit.
    pub offset: usize,
}

/// A reference to a group, unresolved.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Reference {
    /// An absolute group number (0 is the whole pattern, as in `(?R)`).
    Number(u32),
    /// A relative number as written: `-1` is the most recently opened
    /// group, `+1` the next one.
    Relative(i32),
    /// A group name.
    Name(Name),
}

/// A recursion or subroutine call.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recurse {
    /// The called group.
    pub target: Reference,
    /// The 10.47 `(?1(grouplist))` form: the groups whose values are
    /// returned to the caller.
    pub returns: Option<Vec<Reference>>,
}

/// A quantified item.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repeat {
    /// The quantified item.
    pub child: NodeId,
    /// The minimum count.
    pub min: u32,
    /// The maximum count, `None` for unlimited.
    pub max: Option<u32>,
    /// Greedy, lazy or possessive, as written. `PCRE2_UNGREEDY` (in the
    /// node's options) swaps greedy and lazy.
    pub greed: Greed,
}

/// Quantifier greediness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Greed {
    /// No suffix.
    Greedy,
    /// A `?` suffix.
    Lazy,
    /// A `+` suffix.
    Possessive,
}

/// A backtracking control verb.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verb {
    /// Which verb.
    pub kind: VerbKind,
    /// The `:NAME` argument, as characters, if present.
    pub name: Option<Box<[u32]>>,
}

/// Backtracking control verbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VerbKind {
    /// `(*ACCEPT)`
    Accept,
    /// `(*FAIL)` or `(*F)`
    Fail,
    /// `(*COMMIT)`
    Commit,
    /// `(*PRUNE)`
    Prune,
    /// `(*SKIP)`
    Skip,
    /// `(*THEN)`
    Then,
    /// `(*MARK:NAME)` or `(*:NAME)`
    Mark,
}

/// A callout.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callout {
    /// The argument.
    pub kind: CalloutKind,
    /// The offset just after the callout item (`pattern_position` in the
    /// callout block).
    pub pattern_position: usize,
    /// The length of the next pattern item (`next_item_length`).
    pub next_item_length: usize,
}

/// Callout arguments.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CalloutKind {
    /// `(?C)` (0) or `(?Cn)`.
    Number(u32),
    /// `(?C"text")` and the other delimiters.
    String {
        /// The opening delimiter.
        delimiter: u32,
        /// The text with doubled delimiters undoubled, in code units
        /// widened to `u32` (design 4.9).
        text: Box<[u32]>,
        /// The offset of the opening delimiter.
        offset: usize,
    },
    /// An automatic callout (`PCRE2_AUTO_CALLOUT`), number 255.
    Auto,
}

/// A start-of-pattern item such as `(*UTF)`.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartItem {
    /// Which item.
    pub kind: StartItemKind,
    /// Where it is.
    pub span: Span,
}

/// Start-of-pattern items.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartItemKind {
    /// `(*UTF)`
    Utf,
    /// `(*UCP)`
    Ucp,
    /// `(*NOTEMPTY)`
    NotEmpty,
    /// `(*NOTEMPTY_ATSTART)`
    NotEmptyAtStart,
    /// `(*NO_AUTO_POSSESS)`
    NoAutoPossess,
    /// `(*NO_DOTSTAR_ANCHOR)`
    NoDotstarAnchor,
    /// `(*NO_JIT)`
    NoJit,
    /// `(*NO_START_OPT)`
    NoStartOpt,
    /// `(*CASELESS_RESTRICT)`
    CaselessRestrict,
    /// `(*TURKISH_CASING)`
    TurkishCasing,
    /// `(*CR)`, `(*LF)`, `(*CRLF)`, `(*ANY)`, `(*NUL)` or `(*ANYCRLF)`: a
    /// `PCRE2_NEWLINE_*` value.
    Newline(u32),
    /// `(*BSR_ANYCRLF)` or `(*BSR_UNICODE)`: a `PCRE2_BSR_*` value.
    Bsr(u32),
    /// `(*LIMIT_HEAP=n)`
    LimitHeap(u32),
    /// `(*LIMIT_MATCH=n)`
    LimitMatch(u32),
    /// `(*LIMIT_DEPTH=n)` or `(*LIMIT_RECURSION=n)`
    LimitDepth(u32),
}

// ---- Printing ----

/// A compact S-expression rendering of the tree, for tests and debugging.
/// Spans and options are not shown ([`Ast::render`]).
impl fmt::Display for Ast {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.render().as_str())
    }
}

/// The children the rendering prints after a node's head, in order.
pub(crate) open spec fn printed_kids(kind: &NodeKind) -> Seq<NodeId> {
    match kind {
        NodeKind::ClassSetOp(op) => op.operands@,
        NodeKind::Concat(items) => items@,
        NodeKind::Alternation(items) => items@,
        NodeKind::Group(g) => seq![g.child],
        NodeKind::Repeat(r) => seq![r.child],
        _ => Seq::empty(),
    }
}

/// [`printed_kids`] of every node of `nodes`, as indices: the `ch` of the
/// rendering's termination measure (`crate::render`).
pub(crate) open spec fn kid_indices(nodes: Seq<Node>) -> spec_fn(int) -> Seq<int> {
    |i: int| printed_kids(&nodes[i].kind).map_values(|c: NodeId| c.spec_index() as int)
}

impl Ast {
    /// The text `Display` prints. The walk uses an explicit stack. A child
    /// whose index is not below its parent's, as the arena's order
    /// requires, prints as `<bad node N>`, as does an index past the arena.
    // Verus does not support `while let`.
    #[allow(clippy::while_let_loop)]
    pub(crate) fn render(&self) -> String {
        let ghost ch = kid_indices(self.nodes@);
        let ghost n = self.nodes@.len() as int;
        let mut out = String::new();
        let mut stack: Vec<Work> = Vec::new();
        stack.push(Work::Node(self.root.index()));
        loop
            invariant
                ch == kid_indices(self.nodes@),
                n == self.nodes@.len(),
            decreases stack_weight(ch, n, stack@),
        {
            let ghost before = stack@;
            let work = match stack.pop() {
                Some(w) => w,
                None => break,
            };
            proof {
                lemma_push(ch, n, stack@, work);
                assert(stack@.push(work) =~= before);
            }
            match work {
                Work::Text(t) => out.push_str(t),
                Work::Bad(i) => push_bad(&mut out, i),
                Work::Node(i) => {
                    if i < self.nodes.len() {
                        let kind = &self.nodes[i].kind;
                        if push_head(&mut out, kind) {
                            push_close(&mut stack, Ghost(ch), Ghost(n));
                            push_kids(&mut stack, kind, i, Ghost(ch), Ghost(n));
                        }
                    } else {
                        push_bad(&mut out, i);
                    }
                },
            }
        }
        out
    }
}

/// Appends `<bad node N>`.
fn push_bad(out: &mut String, i: usize) {
    out.push_str("<bad node ");
    push_dec(out, i as u64);
    out.push('>');
}

/// Appends `<node N>`.
fn push_node_ref(out: &mut String, id: NodeId) {
    out.push_str("<node ");
    push_dec(out, id.index() as u64);
    out.push('>');
}

/// Pushes the children of node `parent`, whose kind is `kind`, in reverse,
/// each preceded by a space, so that they pop in order.
fn push_kids(
    stack: &mut Vec<Work>,
    kind: &NodeKind,
    parent: usize,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
)
    requires
        parent < n,
        ch(parent as int) == printed_kids(kind).map_values(|c: NodeId| c.spec_index() as int),
    ensures
        stack_weight(ch, n, final(stack)@) == stack_weight(ch, n, old(stack)@) + kids_weight(
            ch,
            parent as int,
            ch(parent as int).len() as int,
        ),
{
    match kind {
        NodeKind::ClassSetOp(op) => push_items(stack, op.operands.as_slice(), parent, Ghost(ch), Ghost(n)),
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            push_items(stack, items.as_slice(), parent, Ghost(ch), Ghost(n))
        },
        NodeKind::Group(g) => push_kid(stack, g.child.index(), parent, Ghost(ch), Ghost(n), Ghost(0)),
        NodeKind::Repeat(r) => push_kid(stack, r.child.index(), parent, Ghost(ch), Ghost(n), Ghost(0)),
        _ => {},
    }
}

/// [`push_kids`] for children held in a vector.
fn push_items(
    stack: &mut Vec<Work>,
    items: &[NodeId],
    parent: usize,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
)
    requires
        parent < n,
        ch(parent as int) == items@.map_values(|c: NodeId| c.spec_index() as int),
    ensures
        stack_weight(ch, n, final(stack)@) == stack_weight(ch, n, old(stack)@) + kids_weight(
            ch,
            parent as int,
            items@.len() as int,
        ),
{
    let mut k = items.len();
    while k > 0
        invariant
            parent < n,
            k <= items@.len(),
            ch(parent as int) == items@.map_values(|c: NodeId| c.spec_index() as int),
            stack_weight(ch, n, stack@) + kids_weight(ch, parent as int, k as int) == stack_weight(
                ch,
                n,
                old(stack)@,
            ) + kids_weight(ch, parent as int, items@.len() as int),
        decreases k,
    {
        k -= 1;
        push_kid(stack, items[k].index(), parent, Ghost(ch), Ghost(n), Ghost(k as int));
    }
}

/// Appends a node's text up to its children. Returns true if it opened a
/// "(" that the caller closes after the children.
fn push_head(out: &mut String, kind: &NodeKind) -> bool {
    match kind {
        NodeKind::Empty => out.push_str("empty"),
        NodeKind::Literal(c) => push_char(out, *c),
        NodeKind::Dot => out.push_str("dot"),
        NodeKind::CharType(t) => out.push_str(char_type_text(*t)),
        NodeKind::Property(p) => push_property(out, p),
        NodeKind::Class(c) => {
            out.push_str(if c.negated { "[^" } else { "[" });
            let mut i: usize = 0;
            while i < c.items.len()
                decreases c.items@.len() - i,
            {
                if i > 0 {
                    out.push(' ');
                }
                push_class_item(out, &c.items[i]);
                i += 1;
            }
            out.push(']');
        },
        NodeKind::ClassSetOp(op) => {
            out.push('(');
            out.push_str(operator_text(op.op));
            return true;
        },
        NodeKind::Assertion(a) => out.push_str(assertion_text(*a)),
        NodeKind::ResetMatchStart => out.push_str("\\K"),
        NodeKind::Concat(_) => {
            out.push_str("(cat");
            return true;
        },
        NodeKind::Alternation(_) => {
            out.push_str("(alt");
            return true;
        },
        NodeKind::Group(g) => {
            out.push('(');
            push_group_kind(out, &g.kind);
            return true;
        },
        NodeKind::Repeat(r) => {
            out.push_str("(repeat {");
            push_dec(out, r.min as u64);
            out.push(',');
            if let Some(max) = r.max {
                push_dec(out, max as u64);
            }
            out.push_str(greed_text(r.greed));
            return true;
        },
        NodeKind::Backref(r) => {
            out.push_str("(backref ");
            push_reference(out, r);
            out.push(')');
        },
        NodeKind::Recurse(r) => {
            out.push_str("(recurse ");
            push_reference(out, &r.target);
            if let Some(list) = &r.returns {
                out.push_str(" returns");
                push_references(out, list.as_slice());
            }
            out.push(')');
        },
        NodeKind::Verb(v) => {
            out.push_str("(*");
            out.push_str(verb_text(v.kind));
            if let Some(name) = &v.name {
                out.push(':');
                push_chars(out, name);
            }
            out.push(')');
        },
        NodeKind::Callout(c) => match &c.kind {
            CalloutKind::Number(n) => {
                out.push_str("(callout ");
                push_dec(out, *n as u64);
                out.push(')');
            },
            CalloutKind::Auto => out.push_str("(callout auto)"),
            CalloutKind::String { text, .. } => {
                out.push_str("(callout \"");
                push_chars(out, text);
                out.push_str("\")");
            },
        },
        NodeKind::SetOptions(o) => {
            out.push_str("(options ");
            push_hex_prefixed(out, o.compile);
            out.push(' ');
            push_hex_prefixed(out, o.extra);
            out.push(')');
        },
    }
    false
}

/// Appends each of `refs`, each preceded by a space.
fn push_references(out: &mut String, refs: &[Reference]) {
    let mut i: usize = 0;
    while i < refs.len()
        decreases refs@.len() - i,
    {
        out.push(' ');
        push_reference(out, &refs[i]);
        i += 1;
    }
}

/// A quantifier's closing text: `}`, then `?` if lazy, `+` if possessive.
pub(crate) fn greed_text(g: Greed) -> &'static str {
    match g {
        Greed::Greedy => "}",
        Greed::Lazy => "}?",
        Greed::Possessive => "}+",
    }
}

/// A verb's name as `{:?}` prints it.
pub(crate) fn verb_text(v: VerbKind) -> &'static str {
    match v {
        VerbKind::Accept => "Accept",
        VerbKind::Fail => "Fail",
        VerbKind::Commit => "Commit",
        VerbKind::Prune => "Prune",
        VerbKind::Skip => "Skip",
        VerbKind::Then => "Then",
        VerbKind::Mark => "Mark",
    }
}

/// An operator's name as `{:?}` prints it.
fn operator_text(op: ClassOperator) -> &'static str {
    match op {
        ClassOperator::Union => "Union",
        ClassOperator::Intersection => "Intersection",
        ClassOperator::Difference => "Difference",
        ClassOperator::SymmetricDifference => "SymmetricDifference",
        ClassOperator::Not => "Not",
    }
}

/// A POSIX class's name as `{:?}` prints it.
fn posix_text(c: PosixClass) -> &'static str {
    match c {
        PosixClass::Alpha => "Alpha",
        PosixClass::Lower => "Lower",
        PosixClass::Upper => "Upper",
        PosixClass::Alnum => "Alnum",
        PosixClass::Ascii => "Ascii",
        PosixClass::Blank => "Blank",
        PosixClass::Cntrl => "Cntrl",
        PosixClass::Digit => "Digit",
        PosixClass::Graph => "Graph",
        PosixClass::Print => "Print",
        PosixClass::Punct => "Punct",
        PosixClass::Space => "Space",
        PosixClass::Word => "Word",
        PosixClass::Xdigit => "Xdigit",
    }
}

fn char_type_text(t: CharType) -> &'static str {
    match t {
        CharType::Digit => "\\d",
        CharType::NotDigit => "\\D",
        CharType::Space => "\\s",
        CharType::NotSpace => "\\S",
        CharType::Word => "\\w",
        CharType::NotWord => "\\W",
        CharType::HSpace => "\\h",
        CharType::NotHSpace => "\\H",
        CharType::VSpace => "\\v",
        CharType::NotVSpace => "\\V",
        CharType::Newline => "\\R",
        CharType::NotNewline => "\\N",
        CharType::ExtendedGrapheme => "\\X",
        CharType::CodeUnit => "\\C",
    }
}

fn assertion_text(a: Assertion) -> &'static str {
    match a {
        Assertion::StartLine => "^",
        Assertion::EndLine => "$",
        Assertion::StartSubject => "\\A",
        Assertion::EndSubjectOrNewline => "\\Z",
        Assertion::EndSubject => "\\z",
        Assertion::WordBoundary => "\\b",
        Assertion::NotWordBoundary => "\\B",
        Assertion::StartMatch => "\\G",
        Assertion::PosixWordStart => "[[:<:]]",
        Assertion::PosixWordEnd => "[[:>:]]",
    }
}

fn push_property(out: &mut String, p: &Property) {
    out.push_str(if p.negated { "\\P{" } else { "\\p{" });
    let mut i: usize = 0;
    while i < p.name.len()
        decreases p.name@.len() - i,
    {
        push_unit(out, p.name[i] as u32);
        i += 1;
    }
    out.push('}');
}

fn push_class_item(out: &mut String, item: &ClassItem) {
    match item {
        ClassItem::Literal(c) => push_char(out, *c),
        ClassItem::Range { first, last } => {
            push_char(out, *first);
            out.push('-');
            push_char(out, *last);
        },
        ClassItem::CharType(t) => out.push_str(char_type_text(*t)),
        ClassItem::Posix { negated, class } => {
            out.push_str(if *negated { "[:^" } else { "[:" });
            out.push_str(posix_text(*class));
            out.push_str(":]");
        },
        ClassItem::Property(p) => push_property(out, p),
        ClassItem::Nested(id) => push_node_ref(out, *id),
    }
}

fn push_name(out: &mut String, name: &Name) {
    out.push('<');
    let mut i: usize = 0;
    while i < name.text.len()
        decreases name.text@.len() - i,
    {
        push_unit(out, name.text[i]);
        i += 1;
    }
    out.push('>');
}

fn push_reference(out: &mut String, r: &Reference) {
    match r {
        Reference::Number(n) => push_dec(out, *n as u64),
        Reference::Relative(n) => push_signed(out, *n),
        Reference::Name(name) => push_name(out, name),
    }
}

fn push_group_kind(out: &mut String, kind: &GroupKind) {
    match kind {
        GroupKind::Capture { name: None } => out.push_str("capture"),
        GroupKind::Capture { name: Some(name) } => {
            out.push_str("capture ");
            push_name(out, name);
        },
        GroupKind::NonCapture => out.push_str("group"),
        GroupKind::ScopedOptions(o) => {
            out.push_str("group options ");
            push_hex_prefixed(out, o.compile);
            out.push(' ');
            push_hex_prefixed(out, o.extra);
        },
        GroupKind::Atomic => out.push_str("atomic"),
        GroupKind::BranchReset => out.push_str("branch-reset"),
        GroupKind::Lookaround { direction, negated, atomic } => {
            out.push_str(
                match direction {
                    LookDirection::Ahead => "lookahead",
                    LookDirection::Behind => "lookbehind",
                },
            );
            if *negated {
                out.push_str(" negative");
            }
            if !*atomic {
                out.push_str(" non-atomic");
            }
        },
        GroupKind::ScanSubstring { groups } => {
            out.push_str("scan-substring");
            push_references(out, groups.as_slice());
        },
        GroupKind::ScriptRun { atomic } => out.push_str(
            if *atomic {
                "atomic-script-run"
            } else {
                "script-run"
            },
        ),
        GroupKind::Conditional(c) => {
            out.push_str("cond ");
            match c {
                Condition::Group(r) => push_reference(out, r),
                Condition::Recursion(None) => out.push('R'),
                Condition::Recursion(Some(r)) => {
                    out.push('R');
                    push_reference(out, r);
                },
                Condition::Define => out.push_str("DEFINE"),
                Condition::Version { at_least, major, minor } => {
                    out.push_str(if *at_least { "VERSION>=" } else { "VERSION=" });
                    push_dec(out, *major as u64);
                    out.push('.');
                    push_dec(out, *minor as u64);
                },
                Condition::Assertion { callout, assertion } => {
                    if let Some(c) = callout {
                        push_node_ref(out, *c);
                        out.push(' ');
                    }
                    push_node_ref(out, *assertion);
                },
            }
        },
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, vec};

    /// The names the rendering prints are the variants' `Debug` names.
    #[test]
    fn names_are_debug_names() {
        use ClassOperator as O;
        for op in [
            O::Union,
            O::Intersection,
            O::Difference,
            O::SymmetricDifference,
            O::Not,
        ] {
            assert_eq!(operator_text(op), format!("{op:?}"));
        }
        use VerbKind as V;
        for v in [
            V::Accept,
            V::Fail,
            V::Commit,
            V::Prune,
            V::Skip,
            V::Then,
            V::Mark,
        ] {
            assert_eq!(verb_text(v), format!("{v:?}"));
        }
        use PosixClass as P;
        for c in [
            P::Alpha,
            P::Lower,
            P::Upper,
            P::Alnum,
            P::Ascii,
            P::Blank,
            P::Cntrl,
            P::Digit,
            P::Graph,
            P::Print,
            P::Punct,
            P::Space,
            P::Word,
            P::Xdigit,
        ] {
            assert_eq!(posix_text(c), format!("{c:?}"));
        }
    }

    /// An index past the arena, and a child that is not below its parent
    /// (here a cycle), print as `<bad node N>`.
    #[test]
    fn bad_nodes() {
        let node = |kind| Node {
            kind,
            span: Span::new(0, 0),
            options: OptionBits::default(),
        };
        let ast = |nodes, root| Ast {
            nodes,
            root: NodeId::new(root),
            options: OptionBits::default(),
            start_items: Vec::new(),
        };
        assert_eq!(format!("{}", ast(Vec::new(), 3)), "<bad node 3>");
        let cycle = ast(
            vec![
                node(NodeKind::Concat(vec![NodeId::new(1), NodeId::new(0)])),
                node(NodeKind::Dot),
            ],
            0,
        );
        assert_eq!(format!("{cycle}"), "(cat <bad node 1> <bad node 0>)");
    }
}
