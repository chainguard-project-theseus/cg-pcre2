//! The VM instruction set and the program that holds it (design 4.3). This
//! is a shared contract: later issues change it only additively.
//!
//! Jumps are indices into [`Program::insts`]. Side tables (classes,
//! literals, lists, names, callouts) are referred to by index too. Nothing
//! is a byte offset, and every index is inside the program before it can
//! run: by proof for the compiler's programs (T3), by [`super::verify()`]'s
//! checks for a hand-built one.
//!
//! Characters and code units: [`Inst::Char`], [`Inst::NotChar`],
//! [`Inst::Class`] and friends match one *character*, which is one code
//! unit outside UTF mode and one decoded character in UTF mode.
//! [`Inst::Literal`] and [`Inst::AnyUnit`] match code units in both modes,
//! so a compiler emits multi-unit UTF characters as literals.
//!
//! Captures: [`Inst::Save`] writes one slot; [`Inst::Capture`] closes a
//! group from a start position kept in a register, which gives PCRE's
//! "a group is set when it closes" semantics (a backreference inside the
//! group still sees the previous iteration). Slot `2n` and `2n + 1` are
//! group `n`'s start and end; group 0 is the whole match, which the VM
//! fills itself at [`Inst::Match`].
//!
//! Registers ([`Program::regs`] of them) hold loop counters and saved
//! positions. Every register and slot write is undone on backtracking.

use std::fmt;

use crate::tables::Tables;
use vstd::prelude::*;

verus! {

/// `PCRE2_NEWLINE_*`: what a newline is, for `.`, `^`, `$`, `\Z` and `\N`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Newline {
    /// `PCRE2_NEWLINE_CR` (1)
    Cr = 1,
    /// `PCRE2_NEWLINE_LF` (2), the default
    #[default]
    Lf = 2,
    /// `PCRE2_NEWLINE_CRLF` (3)
    CrLf = 3,
    /// `PCRE2_NEWLINE_ANY` (4): LF, VT, FF, CR, CRLF, NEL, LS, PS
    Any = 4,
    /// `PCRE2_NEWLINE_ANYCRLF` (5): CR, LF, CRLF
    AnyCrLf = 5,
    /// `PCRE2_NEWLINE_NUL` (6)
    Nul = 6,
}

impl Newline {
    /// The convention for a `PCRE2_NEWLINE_*` value.
    pub fn from_pcre2(value: u32) -> (r: Option<Newline>)
        ensures
            r is None <==> !(1 <= value <= 6),
            r matches Some(n) ==> n as u32 == value,
    {
        Some(match value {
            1 => Newline::Cr,
            2 => Newline::Lf,
            3 => Newline::CrLf,
            4 => Newline::Any,
            5 => Newline::AnyCrLf,
            6 => Newline::Nul,
            _ => return None,
        })
    }
}

/// `PCRE2_BSR_*`: what `\R` matches.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Bsr {
    /// `PCRE2_BSR_UNICODE` (1), the default
    #[default]
    Unicode = 1,
    /// `PCRE2_BSR_ANYCRLF` (2)
    AnyCrLf = 2,
}

/// Zero-width position assertions that need no lookaround.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anchor {
    /// `\A`: the start of the subject (`PCRE2_NOTBOL` does not apply).
    SubjectStart,
    /// `\z`: the end of the subject.
    SubjectEnd,
    /// `\Z`: the end of the subject, or before a newline that ends it.
    SubjectEndOrNewline,
    /// `^` without multiline: the start of the subject, unless
    /// `PCRE2_NOTBOL`.
    Circ,
    /// `^` with `PCRE2_MULTILINE`: the start of the subject (unless
    /// `NOTBOL`) or after a newline; after a newline that ends the subject
    /// only with `PCRE2_ALT_CIRCUMFLEX`.
    CircMultiline {
        /// `PCRE2_ALT_CIRCUMFLEX`
        alt_circumflex: bool,
    },
    /// `$` without multiline: like `\Z` (or `\z` with
    /// `PCRE2_DOLLAR_ENDONLY`), and never with `PCRE2_NOTEOL`.
    Dollar {
        /// `PCRE2_DOLLAR_ENDONLY`
        endonly: bool,
    },
    /// `$` with `PCRE2_MULTILINE`: before any newline, or at the end of
    /// the subject unless `NOTEOL`.
    DollarMultiline,
    /// `\G`: the caller's start offset.
    MatchStart,
}

/// What kind of Unicode property a [`Property`] tests. The meaning of
/// [`Property::value`] depends on the kind; the Unicode tables (#6) define
/// the numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropKind {
    /// `\p{Any}`
    Any,
    /// `\p{L&}` (`Lu`, `Ll` or `Lt`)
    LetterCased,
    /// A general category (`L`, `N`, ...): `value` is the category group.
    GeneralCategory,
    /// A particular category (`Lu`, `Nd`, ...).
    Category,
    /// A script (`Script` only).
    Script,
    /// A script, with Script_Extensions semantics (`\p{Greek}`).
    ScriptExtensions,
    /// A bidi class (`\p{Bidi_Class=...}`).
    BidiClass,
    /// A binary property (`\p{Alphabetic}`, ...).
    Binary,
    /// `\p{Xan}`: alphanumeric.
    Xan,
    /// `\p{Xps}`: POSIX space.
    Xps,
    /// `\p{Xsp}`: Perl space.
    Xsp,
    /// `\p{Xwd}`: word character.
    Xwd,
    /// `\p{Xuc}`: a character that can be written as a universal character
    /// name.
    Xuc,
}

/// A Unicode property test (`\p{...}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Property {
    /// The kind of property.
    pub kind: PropKind,
    /// The property value within its kind.
    pub value: u16,
}

/// A property item inside a class (`[\p{L}\d]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassProp {
    /// The property.
    pub prop: Property,
    /// `\P{...}` or `[:^...:]`-style negation of this item.
    pub negated: bool,
}

/// A character class.
///
/// A character `c` is in the class when `c < 256` and its bit is set in
/// `bits`, or `c` is in one of `ranges`, or `c` has one of `props`; the
/// result is inverted when `negated`. Compilers put everything below 256
/// in the bitmap and use `ranges` and `props` for the rest (`props` also
/// apply below 256 in UCP mode).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Class {
    /// Code points 0..=255: bit `c & 7` of byte `c >> 3` (upstream's
    /// layout).
    pub bits: [u8; 32],
    /// Inclusive code point ranges, `lo <= hi`.
    pub ranges: Vec<(u32, u32)>,
    /// Unicode property items (need the Unicode tables, #27).
    pub props: Vec<ClassProp>,
    /// `[^...]`
    pub negated: bool,
    /// Where upstream's repeat of the class tests a character without
    /// moving past it, for the recursion loop check (#430).
    pub in_place: InPlace,
    /// Upstream compiles the class to a class opcode (`OP_CLASS`,
    /// `OP_NCLASS`, `OP_XCLASS` or `OP_ECLASS`), not to a character, a
    /// negated character or a type. Its greedy repeat makes one `match()`
    /// call more than theirs, at the minimum count, and the VM charges it
    /// (#417). It is set for a class of every code unit of the 8-bit
    /// library too, which upstream folds to `OP_ALLANY`; the VM leaves
    /// that one uncharged from the class itself (`any_unit_item`).
    pub class_op: bool,
}

/// Where upstream's repeat of a class tests a failing character in place
/// rather than moving past it first. A failure that moved past the
/// character counts it as used for the recursion loop check (#430).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InPlace {
    /// Nowhere: upstream's class repeats (`OP_CLASS`, `OP_XCLASS`, ...)
    /// move past the character in the minimum and in a lazy step.
    #[default]
    Never,
    /// In the minimum: `\d`, `\s`, `\w` and their negations outside a
    /// class without `PCRE2_UCP` (`OP_DIGIT` and friends), except `\D` in
    /// UTF mode.
    Minimum,
    /// In the minimum and in a lazy step: a class upstream compiles to a
    /// caseless character (`[aA]`, `OP_CHARI`), or outside UTF mode to a
    /// negated one (`(?i)[^a]`, `OP_NOTI`).
    Always,
}

impl Class {
    /// Whether the bitmap has `c`'s bit: bit `c & 7` of byte `c >> 3`, for
    /// `c` below 256.
    pub open spec fn has_bit(&self, c: u32) -> bool {
        c < 256 && self.bits[(c >> 3) as int] & (1u8 << (c & 7)) != 0
    }

    /// An empty class.
    pub fn new() -> Class {
        Class::default()
    }

    /// Adds the code points `lo..=hi`: to the bitmap below 256, to
    /// `ranges` above.
    pub fn add_range(&mut self, lo: u32, hi: u32)
        ensures
            hi >= 256 ==> final(self).ranges@ == old(self).ranges@.push((if lo > 256 { lo } else { 256 }, hi)),
            hi < 256 ==> final(self).ranges@ == old(self).ranges@,
            final(self).props@ == old(self).props@,
            final(self).negated == old(self).negated,
    {
        let mut c = lo;
        while c <= hi && c < 256
            invariant
                self.ranges@ == old(self).ranges@,
                self.props@ == old(self).props@,
                self.negated == old(self).negated,
            decreases 256 - c,
        {
            self.set_bit(c);
            c += 1;
        }
        if hi >= 256 {
            self.ranges.push((lo.max(256), hi));
        }
    }

    // Nested `if let`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    fn set_bit(&mut self, c: u32)
        ensures
            final(self).ranges@ == old(self).ranges@,
            final(self).props@ == old(self).props@,
            final(self).negated == old(self).negated,
            forall|j: int| 0 <= j < 32 && j != (c >> 3) ==> #[trigger] final(self).bits[j] == old(self).bits[j],
            c < 256 ==> final(self).bits[(c >> 3) as int] == old(self).bits[(c >> 3) as int] | (1u8 << (c & 7)),
            c < 256 ==> final(self).has_bit(c),
    {
        proof {
            assert((c & 7u32) < 8u32) by (bit_vector);
            assert(c < 256u32 ==> (c >> 3u32) < 32u32) by (bit_vector);
        }
        if let Ok(i) = usize::try_from(c >> 3) {
            if let Some(byte) = self.bits.get_mut(i) {
                *byte |= 1 << (c & 7);
                proof {
                    let s = c & 7;
                    let b = old(self).bits[i as int];
                    assert(s < 8u32 ==> (b | (1u8 << s)) & (1u8 << s) != 0u8) by (bit_vector);
                }
            }
        }
    }

    /// True if `c` (below 256) has its bit set.
    pub fn bit(&self, c: u32) -> (r: bool)
        ensures
            r == self.has_bit(c),
    {
        proof {
            assert(c < 256u32 <==> (c >> 3u32) < 32u32) by (bit_vector);
        }
        usize::try_from(c >> 3)
            .ok()
            .and_then(|i: usize| -> (r: Option<&u8>)
                ensures
                    r == (if i < 32 { Some(&self.bits[i as int]) } else { None::<&u8> }),
                { self.bits.get(i) })
            .is_some_and(|byte: &u8| -> (r: bool)
                ensures
                    r == (*byte & (1u8 << (c & 7)) != 0),
                {
                    proof {
                        assert((c & 7u32) < 8u32) by (bit_vector);
                    }
                    *byte & (1 << (c & 7)) != 0
                })
    }
}

/// The kind of a lookaround.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum LookKind {
    /// `(?=...)`, `(?!...)`
    Ahead,
    /// `(?<=...)`, `(?<!...)`: the body matches `min..=max` characters
    /// ending at the current position (fixed length when `min == max`).
    Behind {
        /// Shortest body length, in characters.
        min: u32,
        /// Longest body length, in characters.
        max: u32,
    },
    /// `(*scan_substring:(list)...)`: the body runs over the substring of
    /// the first set group in list `list` ([`Program::lists`]).
    ScanSubstring {
        /// Index into [`Program::lists`].
        list: u32,
    },
}

/// A lookaround assertion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Look {
    /// Ahead, behind or scan-substring.
    pub kind: LookKind,
    /// A negative assertion.
    pub negated: bool,
    /// Atomic (the usual case); `(*napla:...)` and friends are not.
    pub atomic: bool,
}

/// The condition of a conditional group, other than an assertion (an
/// assertion condition is a [`Inst::LookStart`] with `cond_no` set).
/// `(?(DEFINE)...)` and `(?(VERSION...)...)` are resolved by the compiler.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Condition {
    /// `(?(n)...)`: group `n` is set.
    Group(u32),
    /// `(?(<name>)...)` with a duplicated name: any group in the list is
    /// set.
    GroupList(u32),
    /// `(?(R)...)`: inside any recursion.
    Recursion,
    /// `(?(Rn)...)`: the innermost recursion is into group `n`.
    RecursionGroup(u32),
    /// `(?(R&name)...)` with a duplicated name: the innermost recursion is
    /// into a group in the list.
    RecursionList(u32),
}

/// A backtracking control verb. `vm/verbs.rs` documents the semantics
/// and what the compiler emits around each verb (design 4.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verb {
    /// `(*ACCEPT)`. The compiler emits an [`Inst::Capture`] for each
    /// capture group open at the verb first (upstream's `OP_CLOSE`).
    Accept,
    /// `(*COMMIT)`
    Commit,
    /// `(*PRUNE)`
    Prune,
    /// `(*SKIP)`, or `(*SKIP:NAME)` with a name
    Skip,
    /// `(*THEN)`
    Then,
    /// `(*MARK:NAME)`
    Mark,
    /// Starts one alternative of a group whose alternatives contain a
    /// `(*THEN)` (not counting `(*THEN)`s inside a nested group that has
    /// alternatives of its own). It scopes those `(*THEN)`s: backtracking
    /// into one of them goes on with the group's next alternative.
    ThenBranch,
    /// Ends a group whose alternatives start with [`Verb::ThenBranch`]:
    /// the group's alternatives jump here after their last item.
    ThenGroupEnd,
}

/// How an [`Inst::RepeatOne`] chooses its count.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum RepeatMode {
    /// As many as possible, giving back one at a time on backtracking.
    Greedy,
    /// As few as possible, taking one more at a time on backtracking.
    Lazy,
    /// As many as possible, never giving any back.
    Possessive,
}

/// One VM instruction. `u32` operands named `target`, `exit`, `first`,
/// `second`, `end` or `no` are instruction indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inst {
    // ---- characters (exec.rs) ----
    /// One character equal to the value.
    Char(u32),
    /// One character equal to either value (a two-way caseless pair; the
    /// compiler computes the other case).
    CharCaseless(u32, u32),
    /// One character not equal to the value.
    NotChar(u32),
    /// One character equal to neither value.
    NotCharCaseless(u32, u32),
    /// The code units of literal `n` ([`Program::literals`]).
    Literal(u32),
    /// Any one character, newlines included.
    Any,
    /// Any one code unit, even in UTF mode (`\C`).
    AnyUnit,
    /// Any one character that does not start a newline (`.`, `\N`).
    AnyNotNewline,
    /// One character in class `n` ([`Program::classes`]).
    Class(u32),

    // ---- Unicode (unicode.rs, #27) ----
    /// `\p{...}` / `\P{...}`
    Prop {
        /// The property.
        prop: Property,
        /// `\P`
        negated: bool,
    },
    /// One character in caseless set `n` ([`Program::sets`]).
    CaselessSet(u32),
    /// `\X`
    ExtGrapheme,
    /// `\R`, per [`Program::bsr`].
    AnyNewline,
    /// `\h` / `\H`
    HSpace {
        /// `\H`
        negated: bool,
    },
    /// `\v` / `\V`
    VSpace {
        /// `\V`
        negated: bool,
    },
    /// `\b` / `\B` with `PCRE2_UCP`.
    UcpWordBoundary {
        /// `\B`
        negated: bool,
    },

    // ---- anchors (exec.rs) ----
    /// A zero-width position assertion.
    Assert(Anchor),
    /// `\b` / `\B` from the character tables.
    WordBoundary {
        /// `\B`
        negated: bool,
    },

    // ---- control (exec.rs) ----
    /// Try `first`; on backtracking, try `second`.
    Split {
        /// The preferred branch.
        first: u32,
        /// The alternative.
        second: u32,
    },
    /// Continue at the target.
    Jump(u32),
    /// Set a register to a constant (a loop counter's start).
    RegSet {
        /// Register index.
        reg: u32,
        /// The value.
        value: u32,
    },
    /// Add one to a register.
    RegIncr {
        /// Register index.
        reg: u32,
    },
    /// Save the current position in a register.
    RegSavePos {
        /// Register index.
        reg: u32,
    },
    /// The head of a counted loop. With `n` in the register: below `min`,
    /// continue into the body (the next instruction, normally
    /// [`Inst::RegIncr`]); at `max` (`u32::MAX` is unbounded), go to
    /// `exit`; in between, greedy enters the body and lazy goes to `exit`,
    /// with the other choice on the backtrack stack.
    Repeat {
        /// The counter register.
        reg: u32,
        /// Minimum iterations.
        min: u32,
        /// Maximum iterations; `u32::MAX` is unbounded.
        max: u32,
        /// Greedy or lazy.
        greedy: bool,
        /// Where the loop exits.
        exit: u32,
    },
    /// Empty-iteration check for an unbounded loop: if the position equals
    /// the register (saved at the start of the iteration), go to `exit`.
    NullCheck {
        /// Register holding the iteration's start position.
        reg: u32,
        /// Where the loop exits.
        exit: u32,
    },
    /// Write the current position to a capture slot.
    Save(u32),
    /// Close group `group`: its start comes from register `reg`, its end
    /// is the current position.
    Capture {
        /// Group number, 1..=captures.
        group: u32,
        /// Register holding the group's start position.
        reg: u32,
    },
    /// `\K`: the reported match start becomes the current position.
    SetStart,
    /// The whole pattern matched.
    Match,
    /// Backtrack (`(*FAIL)`, or an impossible branch).
    Fail,
    /// A repeated one-character item (upstream's `OP_STAR`, `OP_TYPEPLUS`,
    /// `OP_CLASS` with a repeat, ...): the item is the next instruction,
    /// which must be [`Inst::Char`], [`Inst::CharCaseless`],
    /// [`Inst::NotChar`], [`Inst::NotCharCaseless`], [`Inst::Literal`],
    /// [`Inst::Any`], [`Inst::AnyUnit`], [`Inst::AnyNotNewline`],
    /// [`Inst::Class`], [`Inst::Prop`], [`Inst::CaselessSet`],
    /// [`Inst::HSpace`], [`Inst::VSpace`], [`Inst::AnyNewline`] or
    /// [`Inst::ExtGrapheme`], and matching goes on after it (two
    /// instructions on). The run is consumed in one step; at most one
    /// backtrack frame stands for all the counts not yet tried (design
    /// 4.3).
    RepeatOne {
        /// Minimum count.
        min: u32,
        /// Maximum count; `u32::MAX` is unbounded.
        max: u32,
        /// Greedy, lazy or possessive.
        mode: RepeatMode,
    },

    // ---- backreferences, atomic groups, lookaround (assert.rs, #16) ----
    /// `\n`: the text of group `group`.
    Backref {
        /// Group number.
        group: u32,
        /// Caseless comparison.
        caseless: bool,
    },
    /// `\k<name>` for a duplicated name: the first set group in the list.
    BackrefList {
        /// Index into [`Program::lists`].
        list: u32,
        /// Caseless comparison.
        caseless: bool,
    },
    /// Start of an atomic group (or possessive quantifier).
    AtomicStart,
    /// End of an atomic group: discards the choices made inside it.
    AtomicEnd,
    /// Start of a lookaround; `end` is its [`Inst::LookEnd`].
    LookStart {
        /// The assertion.
        look: Look,
        /// Index of the matching [`Inst::LookEnd`].
        end: u32,
        /// For an assertion condition `(?(?=...)yes|no)`: where `no`
        /// starts. A failed condition goes there instead of backtracking.
        cond_no: Option<u32>,
    },
    /// End of a lookaround body.
    LookEnd,

    // ---- recursion and conditionals (recurse.rs, #17) ----
    /// `(?n)`, `(?R)`, `(?&name)`: run group `group`, whose code starts at
    /// `target`, as a subroutine.
    Recurse {
        /// The group called (0 for the whole pattern).
        group: u32,
        /// Index of the group's first instruction.
        target: u32,
        /// The 10.47 `(?n(grouplist))` form: groups whose values are kept
        /// on return ([`Program::lists`] index).
        returns: Option<u32>,
    },
    /// The end of group `group`'s code, emitted for groups that are
    /// recursion targets: returns from a recursion into that group.
    GroupEnd {
        /// The group.
        group: u32,
    },
    /// A conditional group: if the condition fails, go to `no`.
    Cond {
        /// The condition.
        cond: Condition,
        /// Index of the "no" branch.
        no: u32,
    },

    // ---- verbs (verbs.rs, #18) ----
    /// A backtracking control verb, with its optional name
    /// ([`Program::verb_names`] index).
    Verb {
        /// The verb.
        verb: Verb,
        /// `(*VERB:NAME)`
        name: Option<u32>,
    },

    // ---- callouts (callout.rs, #40) ----
    /// Callout point `n` ([`Program::callouts`]).
    Callout(u32),

    // ---- caseless backreferences with their own case options (assert.rs, #114) ----
    /// A caseless `\n` written under other case options than the
    /// program's (an inline `(?r)`): `extra` holds the
    /// `PCRE2_EXTRA_CASELESS_RESTRICT` and `PCRE2_EXTRA_TURKISH_CASING`
    /// bits in force at the reference, as upstream's `OP_REFI` flags do.
    BackrefCaseless {
        /// Group number.
        group: u32,
        /// The extra option bits in force.
        extra: u32,
    },
    /// [`Inst::BackrefCaseless`] for a duplicated name: the first set
    /// group in the list.
    BackrefListCaseless {
        /// Index into [`Program::lists`].
        list: u32,
        /// The extra option bits in force.
        extra: u32,
    },

    // ---- script runs (script_run.rs, #107) ----
    /// The end of a `(*script_run:...)` group (upstream's `OP_KET` after
    /// `OP_SCRIPT_RUN`): the characters from the position saved in
    /// register `reg` (the group's start) to the current position must
    /// form a script run, or the VM backtracks.
    ScriptRun {
        /// Register holding the group's start position.
        reg: u32,
    },

    // ---- the native code's view (W-a, #1825) ----
    /// The first of literals `first..first + count` ([`Program::literals`])
    /// whose code units are a prefix of the subject at the position, in
    /// either mode; it moves the position past it. If none is, the item
    /// fails. The compiler never emits it and [`super::verify`] refuses it:
    /// it exists for the native code's view of a program (W-a, #1825).
    /// It is last so the other variants keep their discriminants.
    LiteralAlt {
        /// The first literal's index.
        first: u32,
        /// How many literals, from `first`.
        count: u32,
    },
    /// A caseless `\n` that compares characters up to Unicode case folding
    /// in either mode, as a caseless backreference does in UTF mode under
    /// the case options of `extra`. The compiler never emits it and
    /// [`super::verify`] refuses it: it exists for the native code's view
    /// of a program (BT-refu-wide, #1825). Literals `first..first + count`
    /// ([`Program::literals`]) are the native compare's table, the UTF-8
    /// encodings of the wide characters it compares without bailing; the
    /// step does not read them. It is last so the other variants keep
    /// their discriminants.
    BackrefWide {
        /// Group number.
        group: u32,
        /// The table's first literal.
        first: u32,
        /// How many literals, from `first`.
        count: u32,
        /// The extra option bits whose case options it compares under
        /// (`PCRE2_EXTRA_CASELESS_RESTRICT`, `PCRE2_EXTRA_TURKISH_CASING`):
        /// the program's over a caseless `Backref`, a
        /// [`Inst::BackrefCaseless`]'s own over one (BT-refc, #2201).
        extra: u32,
    },
    /// `.` as in UTF mode, in either mode: any one character, its
    /// continuation units included, and with `nl` set
    /// ([`Inst::AnyNotNewline`]'s form) not one that starts a newline.
    /// The compiler never emits it and [`super::verify`] refuses it: it
    /// exists for the native code's view of a program (VS-wany, #1971),
    /// whose code runs outside UTF mode (`btsim::nonutf`). It is last so
    /// the other variants keep their discriminants.
    AnyWide {
        /// Whether a newline fails it (`AnyNotNewline`'s form).
        nl: bool,
    },
    /// `\p{..}` or `\P{..}` as in UTF mode, in either mode: the one
    /// character at the position (its UTF-8 decoding) passes the property,
    /// inverted when `negated`. The compiler never emits it and
    /// [`super::verify`] refuses it: it exists for the native code's view
    /// of a program (VS-propw, #2094), whose code runs outside UTF mode
    /// (`btsim::nonutf`). It is last so the other variants keep their
    /// discriminants.
    PropWide {
        /// The property.
        prop: Property,
        /// `\P` rather than `\p`.
        negated: bool,
    },
    /// `\R` as in UTF mode, in either mode, per [`Program::bsr`]: the
    /// newline that starts at the position, read as UTF-8 (so NEL, LS and
    /// PS in their two- and three-unit forms under `PCRE2_BSR_UNICODE`).
    /// The compiler never emits it and [`super::verify`] refuses it: it
    /// exists for the native code's view of a program (VS-nlw, #2132),
    /// whose code runs outside UTF mode (`btsim::nonutf`). It is last so
    /// the other variants keep their discriminants.
    NlWide,
}

impl Inst {
    /// The items an [`Inst::RepeatOne`] repeats, as its documentation lists
    /// them, but `\X` ([`Inst::repeatable_possessive`]).
    pub open spec fn repeatable(&self) -> bool {
        ||| self is Char
        ||| self is CharCaseless
        ||| self is NotChar
        ||| self is NotCharCaseless
        ||| self is Literal
        ||| self is Any
        ||| self is AnyUnit
        ||| self is AnyNotNewline
        ||| self is Class
        ||| self is Prop
        ||| self is CaselessSet
        ||| self is HSpace
        ||| self is VSpace
        ||| self is AnyNewline
    }

    /// The items an [`Inst::RepeatOne`] repeats: [`Inst::repeatable`]'s
    /// and `\X`, which matches a cluster of one or more characters.
    pub open spec fn repeatable_possessive(&self) -> bool {
        self.repeatable() || self is ExtGrapheme
    }

    /// True if this instruction can be the item of an [`Inst::RepeatOne`]:
    /// it matches one character (or one code unit, or one literal run) and
    /// does nothing else.
    pub fn is_repeatable(&self) -> (r: bool)
        ensures
            r == self.repeatable(),
    {
        matches!(
            self,
            Inst::Char(_)
                | Inst::CharCaseless(..)
                | Inst::NotChar(_)
                | Inst::NotCharCaseless(..)
                | Inst::Literal(_)
                | Inst::Any
                | Inst::AnyUnit
                | Inst::AnyNotNewline
                | Inst::Class(_)
                | Inst::Prop { .. }
                | Inst::CaselessSet(_)
                | Inst::HSpace { .. }
                | Inst::VSpace { .. }
                | Inst::AnyNewline
        )
    }

    /// True if this instruction can be the item of an
    /// [`Inst::RepeatOne`]: a [repeatable](Inst::is_repeatable) item, or
    /// `\X`, which matches a variable number of characters but never
    /// backtracks. A possessive run never gives one back (#240); a greedy
    /// one gives back one cluster, to the boundary its forward walk found
    /// (#1332). `\R` likewise gives back one newline, CRLF as one, as
    /// upstream's `OP_ANYNL` repeats do (#281).
    pub fn is_repeatable_possessive(&self) -> (r: bool)
        ensures
            r == self.repeatable_possessive(),
    {
        self.is_repeatable() || matches!(self, Inst::ExtGrapheme)
    }
}

/// A named group (one entry per name and group; duplicate names allowed).
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct GroupName<U> {
    /// The name, in code units.
    pub name: Vec<U>,
    /// The group number.
    pub group: u32,
}

/// What a callout instruction needs to build a callout block (#40).
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CalloutPoint<U> {
    /// `(?Cn)`: the callout number (0 for string callouts).
    pub number: u32,
    /// `(?C"text")`: the string, in code units.
    pub string: Option<Vec<U>>,
    /// Offset of the string in the pattern.
    pub string_offset: usize,
    /// Offset of the next item in the pattern.
    pub pattern_position: usize,
    /// Length of the next item in the pattern.
    pub next_item_length: usize,
}

/// A compiled VM program. Built by the compiler (or by hand in tests) and
/// made runnable by [`super::verify`].
#[derive(Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Program<U> {
    /// The instructions; execution starts at index 0.
    pub insts: Vec<Inst>,
    /// Number of capture groups, not counting group 0.
    pub captures: u32,
    /// Number of registers.
    pub regs: u32,
    /// Named groups.
    pub names: Vec<GroupName<U>>,
    /// Character classes.
    pub classes: Vec<Class>,
    /// Literal runs, in code units.
    pub literals: Vec<Vec<U>>,
    /// Group lists: duplicate-name sets, recursion return lists,
    /// scan-substring lists.
    pub lists: Vec<Vec<u32>>,
    /// Caseless character sets (UTF caseless matching, #27).
    pub sets: Vec<Vec<u32>>,
    /// Verb names, in code units.
    pub verb_names: Vec<Vec<U>>,
    /// Callout points.
    pub callouts: Vec<CalloutPoint<U>>,
    /// UTF mode.
    pub utf: bool,
    /// UCP mode.
    pub ucp: bool,
    /// The newline convention.
    pub newline: Newline,
    /// What `\R` matches.
    pub bsr: Bsr,
    /// The compile options (`PCRE2_*` bits), for instructions whose
    /// behaviour depends on them (for example `PCRE2_MATCH_UNSET_BACKREF`).
    pub compile_options: u32,
    /// The extra compile options (`PCRE2_EXTRA_*` bits).
    pub extra_options: u32,
    /// The character tables.
    pub tables: Tables,
}

/// `2 * (captures + 1)`, or `usize::MAX` when that does not fit.
pub open spec fn spec_slot_count(captures: u32) -> usize {
    if 2 * (captures + 1) <= usize::MAX {
        (2 * (captures + 1)) as usize
    } else {
        usize::MAX
    }
}

impl<U> Program<U> {
    /// Number of capture slots: `2 * (captures + 1)`.
    pub fn slot_count(&self) -> (r: usize)
        ensures
            r == spec_slot_count(self.captures),
    {
        usize::try_from(self.captures)
            .ok()
            .and_then(|c: usize| -> (r: Option<usize>)
                ensures
                    r == (if c < usize::MAX { Some((c + 1) as usize) } else { None::<usize> }),
                { c.checked_add(1) })
            .and_then(|c: usize| -> (r: Option<usize>)
                ensures
                    r == (if c * 2 <= usize::MAX { Some((c * 2) as usize) } else { None::<usize> }),
                { c.checked_mul(2) })
            .unwrap_or(usize::MAX)
    }
}

impl<U> Program<U> {
    /// A program with the given instructions and capture count, and
    /// defaults for everything else.
    pub fn new(insts: Vec<Inst>, captures: u32) -> (r: Program<U>)
        ensures
            r.insts@ == insts@,
            r.captures == captures,
            r.regs == 0,
            r.classes@.len() == 0,
            r.lists@.len() == 0,
            r.names@.len() == 0,
            r.literals@.len() == 0,
            r.sets@.len() == 0,
            r.verb_names@.len() == 0,
            r.callouts@.len() == 0,
    {
        Program {
            insts,
            captures,
            regs: 0,
            names: Vec::new(),
            classes: Vec::new(),
            literals: Vec::new(),
            lists: Vec::new(),
            sets: Vec::new(),
            verb_names: Vec::new(),
            callouts: Vec::new(),
            utf: false,
            ucp: false,
            newline: Newline::default(),
            bsr: Bsr::default(),
            compile_options: 0,
            extra_options: 0,
            tables: Tables::default(),
        }
    }
}

} // verus!

impl<U> fmt::Debug for Program<U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Program")
            .field("insts", &self.insts)
            .field("captures", &self.captures)
            .field("regs", &self.regs)
            .field("classes", &self.classes.len())
            .field("literals", &self.literals.len())
            .field("utf", &self.utf)
            .field("newline", &self.newline)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn class_ranges() {
        let mut c = Class::new();
        c.add_range(u32::from(b'a'), u32::from(b'c'));
        c.add_range(250, 300);
        assert!(c.bit(u32::from(b'b')));
        assert!(!c.bit(u32::from(b'd')));
        assert!(c.bit(255));
        assert_eq!(c.ranges, [(256, 300)]);
    }

    #[test]
    fn inst_is_small() {
        assert!(std::mem::size_of::<Inst>() <= 32);
    }

    #[test]
    fn newline_values() {
        for v in 1..=6 {
            assert_eq!(Newline::from_pcre2(v).map(|n| n as u32), Some(v));
        }
        assert_eq!(Newline::from_pcre2(0), None);
        assert_eq!(Newline::from_pcre2(7), None);
    }
}
