//! Compile and match options of the safe API, and the pattern facts
//! `pcre2_pattern_info` reports (design 4.1, 5.3).
//!
//! The option bits are PCRE2's own values from `pcre2.h` (design 3.3), so the
//! C ABI layer passes caller words through unchanged. The structs carry what
//! the compile and match contexts carry; a NULL context is
//! [`CompileOptions::default`] / [`MatchOptions::default`].

use std::fmt;
use std::sync::Arc;

use crate::CompileError;
use crate::codes;
use crate::defaults;
use vstd::prelude::*;

// The compile options, the extra compile options and their PUBLIC masks are
// cg-pcre2-syntax's (the parser reads them), and so are the newline and `\R`
// conventions. They are re-exported here under their PCRE2 names so each
// value has one copy.
pub use cg_pcre2_syntax::parse::opt::{
    ALLOW_EMPTY_CLASS, ALT_BSUX, ALT_CIRCUMFLEX, ALT_EXTENDED_CLASS, ALT_VERBNAMES, ANCHORED,
    AUTO_CALLOUT, CASELESS, DOLLAR_ENDONLY, DOTALL, DUPNAMES, ENDANCHORED, EXTENDED, EXTENDED_MORE,
    FIRSTLINE, LITERAL, MATCH_INVALID_UTF, MATCH_UNSET_BACKREF, MULTILINE, NEVER_BACKSLASH_C,
    NEVER_UCP, NEVER_UTF, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_DOTSTAR_ANCHOR, NO_START_OPTIMIZE,
    NO_UTF_CHECK, PUBLIC as PUBLIC_COMPILE_OPTIONS,
    PUBLIC_LITERAL as PUBLIC_LITERAL_COMPILE_OPTIONS, UCP, UNGREEDY, USE_OFFSET_LIMIT, UTF,
};
pub use cg_pcre2_syntax::parse::options::{
    BSR_ANYCRLF, BSR_UNICODE, NEWLINE_ANY, NEWLINE_ANYCRLF, NEWLINE_CR, NEWLINE_CRLF, NEWLINE_LF,
    NEWLINE_NUL,
};
pub use cg_pcre2_syntax::parse::xopt::{
    ALLOW_LOOKAROUND_BSK as EXTRA_ALLOW_LOOKAROUND_BSK,
    ALLOW_SURROGATE_ESCAPES as EXTRA_ALLOW_SURROGATE_ESCAPES, ALT_BSUX as EXTRA_ALT_BSUX,
    ASCII_BSD as EXTRA_ASCII_BSD, ASCII_BSS as EXTRA_ASCII_BSS, ASCII_BSW as EXTRA_ASCII_BSW,
    ASCII_DIGIT as EXTRA_ASCII_DIGIT, ASCII_POSIX as EXTRA_ASCII_POSIX,
    BAD_ESCAPE_IS_LITERAL as EXTRA_BAD_ESCAPE_IS_LITERAL,
    CASELESS_RESTRICT as EXTRA_CASELESS_RESTRICT, ESCAPED_CR_IS_LF as EXTRA_ESCAPED_CR_IS_LF,
    MATCH_LINE as EXTRA_MATCH_LINE, MATCH_WORD as EXTRA_MATCH_WORD,
    NEVER_CALLOUT as EXTRA_NEVER_CALLOUT, NO_BS0 as EXTRA_NO_BS0,
    PUBLIC as PUBLIC_COMPILE_EXTRA_OPTIONS, PUBLIC_LITERAL as PUBLIC_LITERAL_COMPILE_EXTRA_OPTIONS,
    PYTHON_OCTAL as EXTRA_PYTHON_OCTAL, TURKISH_CASING as EXTRA_TURKISH_CASING,
};

verus! {

/// `PCRE2_SIZE` "unset" / "no limit" value (`PCRE2_UNSET`).
pub const UNSET: usize = usize::MAX;

/// Length of the character tables block (`PCRE2_CONFIG_TABLES_LENGTH`).
pub const TABLES_LENGTH: usize = crate::tables::TABLES_LENGTH;

/// `CG_PCRE2_EXTRA_NO_LINEAR`, cg-pcre2's own extra option (the `cg-pcre2 additions`
/// block of `pcre2.h`): run the pattern on the backtracking VM only, never
/// on the linear-time engine (design 4.4).
pub const CG_PCRE2_EXTRA_NO_LINEAR: u32 = 0x4000_0000;

// Match-time options (pcre2_match() and friends).

/// `PCRE2_NOTBOL`
pub const NOTBOL: u32 = 0x0000_0001;
/// `PCRE2_NOTEOL`
pub const NOTEOL: u32 = 0x0000_0002;
/// `PCRE2_NOTEMPTY`
pub const NOTEMPTY: u32 = 0x0000_0004;
/// `PCRE2_NOTEMPTY_ATSTART`
pub const NOTEMPTY_ATSTART: u32 = 0x0000_0008;
/// `PCRE2_PARTIAL_SOFT`
pub const PARTIAL_SOFT: u32 = 0x0000_0010;
/// `PCRE2_PARTIAL_HARD`
pub const PARTIAL_HARD: u32 = 0x0000_0020;
/// `PCRE2_NO_JIT`
pub const NO_JIT: u32 = 0x0000_2000;
/// `PCRE2_COPY_MATCHED_SUBJECT`
pub const COPY_MATCHED_SUBJECT: u32 = 0x0000_4000;
/// `PCRE2_DISABLE_RECURSELOOP_CHECK`
pub const DISABLE_RECURSELOOP_CHECK: u32 = 0x0004_0000;

/// Upstream's `PUBLIC_MATCH_OPTIONS`: the options `pcre2_match` accepts.
pub const PUBLIC_MATCH_OPTIONS: u32 = ANCHORED
    | ENDANCHORED
    | NOTBOL
    | NOTEOL
    | NOTEMPTY
    | NOTEMPTY_ATSTART
    | NO_UTF_CHECK
    | PARTIAL_HARD
    | PARTIAL_SOFT
    | NO_JIT
    | COPY_MATCHED_SUBJECT
    | DISABLE_RECURSELOOP_CHECK;

/// Upstream's `PUBLIC_JIT_MATCH_OPTIONS`: the options `pcre2_jit_match`
/// accepts.
pub const PUBLIC_JIT_MATCH_OPTIONS: u32 = NO_UTF_CHECK
    | NOTBOL
    | NOTEOL
    | NOTEMPTY
    | NOTEMPTY_ATSTART
    | PARTIAL_SOFT
    | PARTIAL_HARD
    | COPY_MATCHED_SUBJECT;

/// Upstream's private `PCRE2_OPTIM_AUTO_POSSESS` optimization flag.
pub const OPTIM_AUTO_POSSESS: u32 = 0x1;
/// Upstream's private `PCRE2_OPTIM_DOTSTAR_ANCHOR` optimization flag.
pub const OPTIM_DOTSTAR_ANCHOR: u32 = 0x2;
/// Upstream's private `PCRE2_OPTIM_START_OPTIMIZE` optimization flag.
pub const OPTIM_START_OPTIMIZE: u32 = 0x4;
/// Upstream's `PCRE2_OPTIMIZATION_ALL`: the default optimization flags.
pub const OPTIMIZATION_ALL: u32 = OPTIM_AUTO_POSSESS | OPTIM_DOTSTAR_ANCHOR | OPTIM_START_OPTIMIZE;

/// Everything that shapes a compile: the `pcre2_compile` options word plus
/// the compile context's settings. `Default` is a NULL compile context with
/// no options.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CompileOptions {
    /// `PCRE2_*` compile option bits.
    pub options: u32,
    /// `PCRE2_EXTRA_*` option bits (`pcre2_set_compile_extra_options`).
    pub extra_options: u32,
    /// `PCRE2_NEWLINE_*` (`pcre2_set_newline`).
    pub newline: u32,
    /// `PCRE2_BSR_*` (`pcre2_set_bsr`).
    pub bsr: u32,
    /// `pcre2_set_parens_nest_limit`.
    pub parens_nest_limit: u32,
    /// `pcre2_set_max_pattern_length`, in code units ([`UNSET`]: none).
    pub max_pattern_length: usize,
    /// `pcre2_set_max_pattern_compiled_length` ([`UNSET`]: none).
    pub max_pattern_compiled_length: usize,
    /// `pcre2_set_max_varlookbehind`.
    pub max_varlookbehind: u32,
    /// `PCRE2_OPTIM_*` flags (`pcre2_set_optimize`).
    pub optimization_flags: u32,
    /// Character tables (`pcre2_set_character_tables`), copied in; `None`
    /// means the built-in C-locale tables.
    pub tables: Option<Arc<[u8; TABLES_LENGTH]>>,
    /// `pcre2_set_compile_recursion_guard`; `None` means no guard.
    pub recursion_guard: Option<RecursionGuard>,
}

/// The compile recursion guard (`pcre2_set_compile_recursion_guard`).
///
/// Upstream calls it as each group's code is compiled, with the group
/// nesting depth (0 for the whole pattern); a `true` answer fails the
/// compile with error 133 (`PCRE2_ERROR_PARENTHESES_STACK_CHECK`) at offset
/// 0. The compiler (`compile/mod.rs`) calls [`RecursionGuard::check`] that way,
/// once per group.
///
/// It is used only during compile. Two guards are equal when they are the
/// same function object.
#[derive(Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct RecursionGuard(Arc<dyn Guard>);

/// What a [`RecursionGuard`] holds. The caller's function is behind a
/// trait of cg-pcre2's own, whose object type names one trait: Verus does
/// not support `dyn Fn(u32) -> bool + Send + Sync`.
trait Guard: Send + Sync {
    /// The caller's answer for nesting depth `depth`.
    fn check(&self, depth: u32) -> bool;
}

/// The caller's function as a [`Guard`].
struct FnGuard<F>(F);

impl<F: Fn(u32) -> bool + Send + Sync> Guard for FnGuard<F> {
    /// Trusted (verus/theorems/TS2.md, S-ts20): the call of the caller's
    /// function, which returns some `bool`, not necessarily the same for
    /// the same depth twice. The seam assumes the call returns, as
    /// upstream assumes of its guard.
    #[verifier::external_body]
    fn check(&self, depth: u32) -> bool {
        (self.0)(depth)
    }
}

impl RecursionGuard {
    /// A guard that runs `f` with the nesting depth; `true` means stop.
    pub fn new(f: impl Fn(u32) -> bool + Send + Sync + 'static) -> Self {
        RecursionGuard(Arc::new(FnGuard(f)))
    }

    /// Asks the guard about nesting depth `depth`: `true` means fail the
    /// compile with error 133. The answer is the caller's function's
    /// ([`FnGuard`]'s `check`).
    pub fn check(&self, depth: u32) -> bool {
        self.0.check(depth)
    }
}

impl PartialEq for RecursionGuard {
    // The same function object (verus/theorems/TS2.md, S-ts24).
    #[verifier::external_body]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for RecursionGuard {}

impl fmt::Debug for RecursionGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("RecursionGuard(..)")
    }
}

// The two `Default` impls take the build defaults from `crate::defaults`.
impl Default for CompileOptions {
    fn default() -> (r: Self)
        ensures
            r.options == 0,
            r.extra_options == 0,
            r.max_pattern_length == UNSET,
            r.max_pattern_compiled_length == UNSET,
            r.optimization_flags == OPTIMIZATION_ALL,
            r.tables is None,
            r.recursion_guard is None,
    {
        CompileOptions {
            options: 0,
            extra_options: 0,
            newline: defaults::NEWLINE,
            bsr: defaults::BSR,
            parens_nest_limit: defaults::PARENS_NEST_LIMIT,
            max_pattern_length: UNSET,
            max_pattern_compiled_length: UNSET,
            max_varlookbehind: defaults::MAX_VARLOOKBEHIND,
            optimization_flags: OPTIMIZATION_ALL,
            tables: None,
            recursion_guard: None,
        }
    }
}

impl CompileOptions {
    /// The options word as upstream records it ([`effective_options`](Self::effective_options)).
    pub open spec fn spec_effective_options(&self) -> u32 {
        if self.options & MATCH_INVALID_UTF != 0 {
            self.options | UTF
        } else {
            self.options
        }
    }

    /// Upstream's first check: no undefined option or extra bit
    /// (`CG_PCRE2_EXTRA_NO_LINEAR` is defined).
    pub open spec fn spec_bits_defined(&self) -> bool {
        &&& self.spec_effective_options() & !PUBLIC_COMPILE_OPTIONS == 0
        &&& (self.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR) & !PUBLIC_COMPILE_EXTRA_OPTIONS == 0
    }

    /// Upstream's second check: `PCRE2_LITERAL` only with the options it
    /// allows.
    pub open spec fn spec_literal_ok(&self) -> bool {
        self.spec_effective_options() & LITERAL != 0 ==> {
            &&& self.spec_effective_options() & !PUBLIC_LITERAL_COMPILE_OPTIONS == 0
            &&& (self.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR) & !PUBLIC_LITERAL_COMPILE_EXTRA_OPTIONS
                == 0
        }
    }

    /// The defaults with the `PCRE2_*` option bits `options`.
    pub fn with_options(options: u32) -> (r: Self)
        ensures
            r.options == options,
            r.extra_options == 0,
            r.max_pattern_length == UNSET,
            r.tables is None,
            r.recursion_guard is None,
    {
        CompileOptions {
            options,
            ..CompileOptions::default()
        }
    }

    /// Upstream's option-word checks, in upstream's order, which run before
    /// the pattern is looked at: undefined option or extra bits are error
    /// 117, and `PCRE2_LITERAL` with an option it does not allow is error
    /// 192. The offset is always 0.
    pub fn check_bits(&self) -> (r: Result<(), CompileError>)
        ensures
            r is Ok <==> self.spec_bits_defined() && self.spec_literal_ok(),
            r matches Err(e) ==> e.offset == 0 && e.code == if !self.spec_bits_defined() {
                codes::ERROR_BAD_OPTIONS
            } else {
                codes::ERROR_BAD_LITERAL_OPTIONS
            },
    {
        let fail = |code: i32| -> (r: Result<(), CompileError>)
            ensures
                r == Err::<(), CompileError>(CompileError { code, offset: 0 }),
            { Err(CompileError { code, offset: 0 }) };
        // PCRE2_MATCH_INVALID_UTF implies PCRE2_UTF, which LITERAL allows.
        let options = self.effective_options();
        let extra = self.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR;
        if options & !PUBLIC_COMPILE_OPTIONS != 0 || extra & !PUBLIC_COMPILE_EXTRA_OPTIONS != 0 {
            return fail(codes::ERROR_BAD_OPTIONS);
        }
        if options & LITERAL != 0
            && (options & !PUBLIC_LITERAL_COMPILE_OPTIONS != 0
                || extra & !PUBLIC_LITERAL_COMPILE_EXTRA_OPTIONS != 0)
        {
            return fail(codes::ERROR_BAD_LITERAL_OPTIONS);
        }
        Ok(())
    }

    /// The pattern-length check that follows [`check_bits`](Self::check_bits)
    /// upstream: a pattern longer than `max_pattern_length` is error 188.
    pub fn check_length(&self, len: usize) -> (r: Result<(), CompileError>)
        ensures
            r is Ok <==> len <= self.max_pattern_length,
            r matches Err(e) ==> e == (CompileError { code: codes::ERROR_PATTERN_STRING_TOO_LONG, offset: 0 }),
    {
        if len > self.max_pattern_length {
            return Err(CompileError {
                code: codes::ERROR_PATTERN_STRING_TOO_LONG,
                offset: 0,
            });
        }
        Ok(())
    }

    /// The options word as upstream records it: `PCRE2_MATCH_INVALID_UTF`
    /// implies `PCRE2_UTF`.
    pub fn effective_options(&self) -> (r: u32)
        ensures
            r == self.spec_effective_options(),
    {
        if self.options & MATCH_INVALID_UTF != 0 {
            self.options | UTF
        } else {
            self.options
        }
    }

    /// The caller's character tables, or the built-in block.
    pub(crate) fn tables_or_default(&self) -> (r: &[u8; TABLES_LENGTH])
        ensures
            r@ == match self.tables {
                Some(t) => (*t)@,
                None => crate::tables::default_block(),
            },
    {
        match &self.tables {
            Some(t) => t,
            None => crate::tables::default_tables(),
        }
    }
}

/// The match context's limits. `Default` is upstream's build defaults
/// (design 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchLimits {
    /// `pcre2_set_match_limit`.
    pub match_limit: u32,
    /// `pcre2_set_depth_limit`.
    pub depth_limit: u32,
    /// `pcre2_set_heap_limit`, in KiB.
    pub heap_limit: u32,
    /// `pcre2_set_offset_limit` ([`UNSET`]: none). Setting it requires the
    /// pattern to be compiled with [`USE_OFFSET_LIMIT`].
    pub offset_limit: usize,
}

impl Default for MatchLimits {
    fn default() -> (r: Self)
        ensures
            r.offset_limit == UNSET,
    {
        MatchLimits {
            match_limit: defaults::MATCH_LIMIT,
            depth_limit: defaults::DEPTH_LIMIT,
            heap_limit: defaults::HEAP_LIMIT,
            offset_limit: UNSET,
        }
    }
}

/// Everything that shapes one match: the `pcre2_match` options word plus
/// the match context's settings. `Default` is a NULL match context with no
/// options.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MatchOptions {
    /// `PCRE2_*` match option bits.
    pub options: u32,
    /// Limits from the match context.
    pub limits: MatchLimits,
}

impl MatchOptions {
    /// The defaults with the `PCRE2_*` option bits `options`.
    pub fn with_options(options: u32) -> (r: Self)
        ensures
            r.options == options,
    {
        MatchOptions {
            options,
            ..MatchOptions::default()
        }
    }
}

/// `PCRE2_INFO_FIRSTCODETYPE` / `PCRE2_INFO_LASTCODETYPE` values.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CodeUnitKind {
    /// 0: no first (or last) code unit is known.
    #[default]
    None,
    /// 1: a fixed code unit.
    Fixed,
    /// 2: first only: the match starts at the start of the subject or after
    /// a newline.
    StartOfLine,
}

/// The facts `pcre2_pattern_info` reports. Compile fills the basics from
/// the IR; the study (`analysis/study.rs`) fills the start-of-match facts.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Info {
    /// `PCRE2_INFO_ALLOPTIONS`: the compile options after start-of-pattern
    /// items such as `(*UTF)`.
    pub all_options: u32,
    /// `PCRE2_INFO_ARGOPTIONS`: the options passed to compile.
    pub arg_options: u32,
    /// `PCRE2_INFO_EXTRAOPTIONS`.
    pub extra_options: u32,
    /// `PCRE2_INFO_BACKREFMAX`.
    pub backref_max: u32,
    /// `PCRE2_INFO_BSR`.
    pub bsr: u32,
    /// `PCRE2_INFO_CAPTURECOUNT`.
    pub capture_count: u32,
    /// `PCRE2_INFO_FIRSTCODETYPE`.
    pub first_code_type: CodeUnitKind,
    /// `PCRE2_INFO_FIRSTCODEUNIT` (when the type is `Fixed`).
    pub first_code_unit: u32,
    /// The first code unit is matched caselessly (upstream's private
    /// `PCRE2_FIRSTCASELESS` flag; no `pcre2_pattern_info` key reports it).
    pub first_code_caseless: bool,
    /// `PCRE2_INFO_FIRSTBITMAP`: the 256-bit start bitmap, if any.
    pub first_bitmap: Option<[u8; 32]>,
    /// `PCRE2_INFO_HASCRORLF`.
    pub has_cr_or_lf: bool,
    /// `PCRE2_INFO_JCHANGED`.
    pub jchanged: bool,
    /// `PCRE2_INFO_LASTCODETYPE` (`StartOfLine` never occurs).
    pub last_code_type: CodeUnitKind,
    /// `PCRE2_INFO_LASTCODEUNIT` (when the type is `Fixed`).
    pub last_code_unit: u32,
    /// The last code unit is matched caselessly (upstream's private
    /// `PCRE2_LASTCASELESS` flag).
    pub last_code_caseless: bool,
    /// `PCRE2_INFO_MATCHEMPTY`.
    pub match_empty: bool,
    /// `PCRE2_INFO_MATCHLIMIT` from `(*LIMIT_MATCH=)`, if set.
    pub match_limit: Option<u32>,
    /// `PCRE2_INFO_DEPTHLIMIT` from `(*LIMIT_DEPTH=)`, if set.
    pub depth_limit: Option<u32>,
    /// `PCRE2_INFO_HEAPLIMIT` from `(*LIMIT_HEAP=)`, if set.
    pub heap_limit: Option<u32>,
    /// `PCRE2_INFO_MAXLOOKBEHIND`.
    pub max_lookbehind: u32,
    /// `PCRE2_INFO_MINLENGTH`.
    pub min_length: u32,
    /// `PCRE2_INFO_NAMECOUNT`.
    pub name_count: u32,
    /// `PCRE2_INFO_NAMEENTRYSIZE`, in code units.
    pub name_entry_size: u32,
    /// `PCRE2_INFO_NEWLINE`.
    pub newline: u32,
    /// `PCRE2_INFO_HASBACKSLASHC`.
    pub has_backslash_c: bool,
    /// The pattern starts with `(*NO_JIT)` (upstream's private
    /// `PCRE2_NOJIT` flag; no `pcre2_pattern_info` key reports it), so
    /// `pcre2_jit_compile` compiles no mode for it.
    pub no_jit: bool,
    /// `PCRE2_INFO_FRAMESIZE`.
    pub frame_size: usize,
    /// `PCRE2_INFO_SIZE`.
    pub size: usize,
    /// cg-pcre2's own literal facts for its prefilters (design 4.1
    /// "Literals"); no `pcre2_pattern_info` key reports them. Empty for a
    /// pattern with a linear program, which leaves them to its prefilter's
    /// build: [`crate::Regex::literals`] reports them for every pattern.
    pub literals: crate::analysis::literals::Literals,
    /// The study's anchoring, start-of-line or asserted first code unit
    /// scan read the second branch of a group repeated `{0}`, as upstream's
    /// `first_significant_code()` does (#272). Those facts then restrict
    /// matches beyond what the pattern's items say (`(?:a|^b){0}c` is
    /// anchored), so the linear engine, which matches the items alone, is
    /// not used. No `pcre2_pattern_info` key reports it.
    pub skip_zero_branch: bool,
}

impl Info {
    /// [`Info::default`]'s value.
    pub open spec fn spec_default() -> Info {
        Info {
            all_options: 0,
            arg_options: 0,
            extra_options: 0,
            backref_max: 0,
            bsr: crate::defaults::BSR,
            capture_count: 0,
            first_code_type: CodeUnitKind::None,
            first_code_unit: 0,
            first_code_caseless: false,
            first_bitmap: None,
            has_cr_or_lf: false,
            jchanged: false,
            last_code_type: CodeUnitKind::None,
            last_code_unit: 0,
            last_code_caseless: false,
            match_empty: false,
            match_limit: None,
            depth_limit: None,
            heap_limit: None,
            max_lookbehind: 0,
            min_length: 0,
            name_count: 0,
            name_entry_size: 0,
            newline: crate::defaults::NEWLINE,
            has_backslash_c: false,
            no_jit: false,
            frame_size: 0,
            size: 0,
            literals: crate::analysis::literals::Literals { prefixes: None, required: None, behind: None },
            skip_zero_branch: false,
        }
    }
}

impl Default for Info {
    fn default() -> (r: Self)
        ensures
            r == Info::spec_default(),
            r.all_options == 0,
            r.capture_count == 0,
            r.first_bitmap is None,
            r.literals.prefixes is None,
            r.literals.required is None,
            r.literals.behind is None,
            !r.skip_zero_branch,
            !r.match_empty,
    {
        Info {
            all_options: 0,
            arg_options: 0,
            extra_options: 0,
            backref_max: 0,
            bsr: defaults::BSR,
            capture_count: 0,
            first_code_type: CodeUnitKind::None,
            first_code_unit: 0,
            first_code_caseless: false,
            first_bitmap: None,
            has_cr_or_lf: false,
            jchanged: false,
            last_code_type: CodeUnitKind::None,
            last_code_unit: 0,
            last_code_caseless: false,
            match_empty: false,
            match_limit: None,
            depth_limit: None,
            heap_limit: None,
            max_lookbehind: 0,
            min_length: 0,
            name_count: 0,
            name_entry_size: 0,
            newline: defaults::NEWLINE,
            has_backslash_c: false,
            no_jit: false,
            frame_size: 0,
            size: 0,
            // The derived `Literals::default()`.
            literals: crate::analysis::literals::Literals { prefixes: None, required: None, behind: None },
            skip_zero_branch: false,
        }
    }
}


/// What a compile reads of its [`CompileOptions`] (verus/theorems/CD1.md):
/// every field, with the character tables by their contents. The recursion
/// guard is not in it: a guarded compile is never compared
/// ([`CompileOptions::same_key`]).
///
/// For cg-pcre2-capi's compile cache (CK1.md), not part of the API.
#[doc(hidden)]
#[allow(missing_debug_implementations)]
pub ghost struct CompileKey {
    pub options: u32,
    pub extra_options: u32,
    pub newline: u32,
    pub bsr: u32,
    pub parens_nest_limit: u32,
    pub max_pattern_length: usize,
    pub max_pattern_compiled_length: usize,
    pub max_varlookbehind: u32,
    pub optimization_flags: u32,
    pub tables: Option<Seq<u8>>,
}

impl CompileOptions {
    /// The options' key. An inherent function, not `View`: a `View` would
    /// bring `CompileKey` into every proof that names `CompileOptions`
    /// (`serialize::encode_as` among them), where it is only needed by the
    /// cache's. Closed: other modules compare keys ([`Self::same_key`],
    /// [`Self::unguarded_copy`]).
    pub closed spec fn key(&self) -> CompileKey {
        CompileKey {
            options: self.options,
            extra_options: self.extra_options,
            newline: self.newline,
            bsr: self.bsr,
            parens_nest_limit: self.parens_nest_limit,
            max_pattern_length: self.max_pattern_length,
            max_pattern_compiled_length: self.max_pattern_compiled_length,
            max_varlookbehind: self.max_varlookbehind,
            optimization_flags: self.optimization_flags,
            tables: match self.tables {
                Some(t) => Some(t@),
                None => None,
            },
        }
    }
}

/// Whether two character tables hold the same bytes (`a == b`, against
/// vstd's contract for `==` on arrays).
fn same_tables(a: &[u8; TABLES_LENGTH], b: &[u8; TABLES_LENGTH]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    let r = a == b;
    proof {
        if r {
            assert(a@ =~= b@);
        }
    }
    r
}

impl CompileOptions {
    /// A copy of these options without the recursion guard, with the same
    /// key: what a cache keeps of a compile's options.
    ///
    /// For cg-pcre2-capi's compile cache (CK1.md), not part of the API.
    #[doc(hidden)]
    pub fn unguarded_copy(&self) -> (r: CompileOptions)
        ensures
            r.key() == self.key(),
            r.recursion_guard is None,
    {
        CompileOptions {
            options: self.options,
            extra_options: self.extra_options,
            newline: self.newline,
            bsr: self.bsr,
            parens_nest_limit: self.parens_nest_limit,
            max_pattern_length: self.max_pattern_length,
            max_pattern_compiled_length: self.max_pattern_compiled_length,
            max_varlookbehind: self.max_varlookbehind,
            optimization_flags: self.optimization_flags,
            tables: match &self.tables {
                Some(t) => Some(Arc::clone(t)),
                None => None,
            },
            recursion_guard: None,
        }
    }
}

impl CompileOptions {
    /// Whether a compile with these options reads the same as one with
    /// `other`: neither has a recursion guard, and their keys
    /// ([`CompileKey`], [`Self::key`]) are equal. Every field is named (no `..`), so a
    /// field added to `CompileOptions` does not compile here until it is
    /// compared or left out on purpose.
    ///
    /// For cg-pcre2-capi's compile cache (CK1.md), not part of the API.
    #[doc(hidden)]
    #[allow(non_shorthand_field_patterns)] // verus! expands the pattern's shorthand.
    pub fn same_key(&self, other: &CompileOptions) -> (r: bool)
        ensures
            r == (self.recursion_guard is None && other.recursion_guard is None && self.key() == other.key()),
    {
        let CompileOptions {
            options,
            extra_options,
            newline,
            bsr,
            parens_nest_limit,
            max_pattern_length,
            max_pattern_compiled_length,
            max_varlookbehind,
            optimization_flags,
            tables,
            recursion_guard,
        } = self;
        if recursion_guard.is_some() || other.recursion_guard.is_some() {
            return false;
        }
        if *options != other.options
            || *extra_options != other.extra_options
            || *newline != other.newline
            || *bsr != other.bsr
            || *parens_nest_limit != other.parens_nest_limit
            || *max_pattern_length != other.max_pattern_length
            || *max_pattern_compiled_length != other.max_pattern_compiled_length
            || *max_varlookbehind != other.max_varlookbehind
            || *optimization_flags != other.optimization_flags
        {
            return false;
        }
        match (tables, &other.tables) {
            (None, None) => true,
            (Some(a), Some(b)) => same_tables(a, b),
            _ => false,
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::substitute as sub;

    /// The value of `#define <name> 0x...u` (or a decimal value) in the
    /// shipped header. `name` is a full macro name (`CG_PCRE2_...`) or the
    /// part after `PCRE2_`.
    fn header_value(name: &str) -> u32 {
        const HEADER: &str = include_str!("../../../include/pcre2.h");
        let want = if name.starts_with("CG_PCRE2_") {
            name.to_string()
        } else {
            format!("PCRE2_{name}")
        };
        for line in HEADER.lines() {
            let mut words = line.split_whitespace();
            if words.next() == Some("#define") && words.next() == Some(want.as_str()) {
                let v = words.next().unwrap_or_default();
                let parsed = match v.strip_prefix("0x") {
                    Some(hex) => u32::from_str_radix(hex.trim_end_matches('u'), 16),
                    None => v.parse(),
                };
                return parsed.unwrap_or_else(|_| panic!("{want} = {v}"));
            }
        }
        panic!("{want} not in pcre2.h");
    }

    #[test]
    fn option_bits_match_the_header() {
        let cases: &[(&str, u32)] = &[
            ("ANCHORED", ANCHORED),
            ("NO_UTF_CHECK", NO_UTF_CHECK),
            ("ENDANCHORED", ENDANCHORED),
            ("ALLOW_EMPTY_CLASS", ALLOW_EMPTY_CLASS),
            ("ALT_BSUX", ALT_BSUX),
            ("AUTO_CALLOUT", AUTO_CALLOUT),
            ("CASELESS", CASELESS),
            ("DOLLAR_ENDONLY", DOLLAR_ENDONLY),
            ("DOTALL", DOTALL),
            ("DUPNAMES", DUPNAMES),
            ("EXTENDED", EXTENDED),
            ("FIRSTLINE", FIRSTLINE),
            ("MATCH_UNSET_BACKREF", MATCH_UNSET_BACKREF),
            ("MULTILINE", MULTILINE),
            ("NEVER_UCP", NEVER_UCP),
            ("NEVER_UTF", NEVER_UTF),
            ("NO_AUTO_CAPTURE", NO_AUTO_CAPTURE),
            ("NO_AUTO_POSSESS", NO_AUTO_POSSESS),
            ("NO_DOTSTAR_ANCHOR", NO_DOTSTAR_ANCHOR),
            ("NO_START_OPTIMIZE", NO_START_OPTIMIZE),
            ("UCP", UCP),
            ("UNGREEDY", UNGREEDY),
            ("UTF", UTF),
            ("NEVER_BACKSLASH_C", NEVER_BACKSLASH_C),
            ("ALT_CIRCUMFLEX", ALT_CIRCUMFLEX),
            ("ALT_VERBNAMES", ALT_VERBNAMES),
            ("USE_OFFSET_LIMIT", USE_OFFSET_LIMIT),
            ("EXTENDED_MORE", EXTENDED_MORE),
            ("LITERAL", LITERAL),
            ("MATCH_INVALID_UTF", MATCH_INVALID_UTF),
            ("ALT_EXTENDED_CLASS", ALT_EXTENDED_CLASS),
            (
                "EXTRA_ALLOW_SURROGATE_ESCAPES",
                EXTRA_ALLOW_SURROGATE_ESCAPES,
            ),
            ("EXTRA_BAD_ESCAPE_IS_LITERAL", EXTRA_BAD_ESCAPE_IS_LITERAL),
            ("EXTRA_MATCH_WORD", EXTRA_MATCH_WORD),
            ("EXTRA_MATCH_LINE", EXTRA_MATCH_LINE),
            ("EXTRA_ESCAPED_CR_IS_LF", EXTRA_ESCAPED_CR_IS_LF),
            ("EXTRA_ALT_BSUX", EXTRA_ALT_BSUX),
            ("EXTRA_ALLOW_LOOKAROUND_BSK", EXTRA_ALLOW_LOOKAROUND_BSK),
            ("EXTRA_CASELESS_RESTRICT", EXTRA_CASELESS_RESTRICT),
            ("EXTRA_ASCII_BSD", EXTRA_ASCII_BSD),
            ("EXTRA_ASCII_BSS", EXTRA_ASCII_BSS),
            ("EXTRA_ASCII_BSW", EXTRA_ASCII_BSW),
            ("EXTRA_ASCII_POSIX", EXTRA_ASCII_POSIX),
            ("EXTRA_ASCII_DIGIT", EXTRA_ASCII_DIGIT),
            ("EXTRA_PYTHON_OCTAL", EXTRA_PYTHON_OCTAL),
            ("EXTRA_NO_BS0", EXTRA_NO_BS0),
            ("EXTRA_NEVER_CALLOUT", EXTRA_NEVER_CALLOUT),
            ("EXTRA_TURKISH_CASING", EXTRA_TURKISH_CASING),
            ("NOTBOL", NOTBOL),
            ("NOTEOL", NOTEOL),
            ("NOTEMPTY", NOTEMPTY),
            ("NOTEMPTY_ATSTART", NOTEMPTY_ATSTART),
            ("PARTIAL_SOFT", PARTIAL_SOFT),
            ("PARTIAL_HARD", PARTIAL_HARD),
            ("NO_JIT", NO_JIT),
            ("COPY_MATCHED_SUBJECT", COPY_MATCHED_SUBJECT),
            ("DISABLE_RECURSELOOP_CHECK", DISABLE_RECURSELOOP_CHECK),
            ("DFA_RESTART", crate::dfa::DFA_RESTART),
            ("DFA_SHORTEST", crate::dfa::DFA_SHORTEST),
            ("SUBSTITUTE_GLOBAL", sub::SUBSTITUTE_GLOBAL),
            ("SUBSTITUTE_EXTENDED", sub::SUBSTITUTE_EXTENDED),
            ("SUBSTITUTE_UNSET_EMPTY", sub::SUBSTITUTE_UNSET_EMPTY),
            ("SUBSTITUTE_UNKNOWN_UNSET", sub::SUBSTITUTE_UNKNOWN_UNSET),
            (
                "SUBSTITUTE_OVERFLOW_LENGTH",
                sub::SUBSTITUTE_OVERFLOW_LENGTH,
            ),
            ("SUBSTITUTE_LITERAL", sub::SUBSTITUTE_LITERAL),
            ("SUBSTITUTE_MATCHED", sub::SUBSTITUTE_MATCHED),
            (
                "SUBSTITUTE_REPLACEMENT_ONLY",
                sub::SUBSTITUTE_REPLACEMENT_ONLY,
            ),
            ("SUBSTITUTE_CASE_LOWER", sub::CASE_LOWER as u32),
            ("SUBSTITUTE_CASE_UPPER", sub::CASE_UPPER as u32),
            ("SUBSTITUTE_CASE_TITLE_FIRST", sub::CASE_TITLE_FIRST as u32),
            ("NEWLINE_CR", NEWLINE_CR),
            ("NEWLINE_LF", NEWLINE_LF),
            ("NEWLINE_CRLF", NEWLINE_CRLF),
            ("NEWLINE_ANY", NEWLINE_ANY),
            ("NEWLINE_ANYCRLF", NEWLINE_ANYCRLF),
            ("NEWLINE_NUL", NEWLINE_NUL),
            ("BSR_UNICODE", BSR_UNICODE),
            ("BSR_ANYCRLF", BSR_ANYCRLF),
            ("CG_PCRE2_EXTRA_NO_LINEAR", CG_PCRE2_EXTRA_NO_LINEAR),
        ];
        for &(name, value) in cases {
            assert_eq!(header_value(name), value, "{name}");
        }
    }

    #[test]
    fn defaults_are_upstreams() {
        let c = CompileOptions::default();
        assert_eq!((c.newline, c.bsr), (2, 1));
        assert_eq!((c.parens_nest_limit, c.max_varlookbehind), (250, 255));
        assert_eq!(c.max_pattern_length, UNSET);
        assert_eq!(c.optimization_flags, 7);
        assert_eq!(c.recursion_guard, None);
        let m = MatchLimits::default();
        // The hardened profile lowers it (design 7, tests/hardened.rs).
        #[cfg(not(feature = "hardened"))]
        assert_eq!(m.match_limit, 10_000_000);
        assert_eq!(m.offset_limit, UNSET);
    }

    #[test]
    fn recursion_guard_calls_through() {
        let guard = RecursionGuard::new(|depth| depth > 2);
        assert!(!guard.check(2));
        assert!(guard.check(3));
        assert_eq!(guard.clone(), guard);
        assert_ne!(RecursionGuard::new(|_| false), guard);
        assert_eq!(format!("{guard:?}"), "RecursionGuard(..)");
    }

    // Negative: undefined bits, LITERAL with a disallowed option, and an
    // over-long pattern are refused with upstream's codes at offset 0.
    #[test]
    fn option_checks() {
        let err = |code| Err(CompileError { code, offset: 0 });
        assert_eq!(
            CompileOptions::with_options(UTF | CASELESS).check_bits(),
            Ok(())
        );
        assert_eq!(
            CompileOptions::with_options(0x1000_0000).check_bits(),
            err(codes::ERROR_BAD_OPTIONS)
        );
        let extra = CompileOptions {
            extra_options: 0x8000_0000,
            ..CompileOptions::default()
        };
        assert_eq!(extra.check_bits(), err(codes::ERROR_BAD_OPTIONS));
        assert_eq!(
            CompileOptions::with_options(LITERAL | MATCH_INVALID_UTF).check_bits(),
            Ok(())
        );
        assert_eq!(
            CompileOptions::with_options(LITERAL | EXTENDED).check_bits(),
            err(codes::ERROR_BAD_LITERAL_OPTIONS)
        );
        let literal_extra = CompileOptions {
            options: LITERAL,
            extra_options: EXTRA_ALT_BSUX,
            ..CompileOptions::default()
        };
        assert_eq!(
            literal_extra.check_bits(),
            err(codes::ERROR_BAD_LITERAL_OPTIONS)
        );
        let short = CompileOptions {
            max_pattern_length: 3,
            ..CompileOptions::default()
        };
        assert_eq!(short.check_length(3), Ok(()));
        assert_eq!(
            short.check_length(4),
            err(codes::ERROR_PATTERN_STRING_TOO_LONG)
        );
        assert_eq!(
            CompileOptions::with_options(MATCH_INVALID_UTF).effective_options(),
            MATCH_INVALID_UTF | UTF
        );
    }
}
