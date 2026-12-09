//! The option tables and option builders shared by the VM differential
//! tests (`crates/cg-pcre2/tests/linear.rs`, `vm_memo.rs` and
//! `analysis_literals.rs`; `prefilter.rs` takes [`MATCH_BITS`]).
//!
//! They model a subset of pcre2test's modifiers, smaller than [`crate::run`]'s
//! tables: a block or subject that uses anything else is skipped.

use cg_pcre2::options::*;
use cg_pcre2::{CompileOptions, MatchOptions};

use crate::{Block, EXTRA_BITS, Modifier, bit};

/// The compile option modifiers the differential tests model.
pub const COMPILE_BITS: &[(&str, u32)] = &[
    ("allow_empty_class", ALLOW_EMPTY_CLASS),
    ("alt_bsux", ALT_BSUX),
    ("alt_circumflex", ALT_CIRCUMFLEX),
    ("alt_extended_class", ALT_EXTENDED_CLASS),
    ("alt_verbnames", ALT_VERBNAMES),
    ("anchored", ANCHORED),
    ("caseless", CASELESS),
    ("dollar_endonly", DOLLAR_ENDONLY),
    ("dotall", DOTALL),
    ("dupnames", DUPNAMES),
    ("endanchored", ENDANCHORED),
    ("extended", EXTENDED),
    ("extended_more", EXTENDED_MORE),
    ("firstline", FIRSTLINE),
    ("literal", LITERAL),
    ("match_invalid_utf", MATCH_INVALID_UTF),
    ("match_unset_backref", MATCH_UNSET_BACKREF),
    ("multiline", MULTILINE),
    ("never_backslash_c", NEVER_BACKSLASH_C),
    ("never_ucp", NEVER_UCP),
    ("never_utf", NEVER_UTF),
    ("no_auto_capture", NO_AUTO_CAPTURE),
    ("no_auto_possess", NO_AUTO_POSSESS),
    ("no_dotstar_anchor", NO_DOTSTAR_ANCHOR),
    ("no_start_optimize", NO_START_OPTIMIZE),
    ("ucp", UCP),
    ("ungreedy", UNGREEDY),
    ("use_offset_limit", USE_OFFSET_LIMIT),
    ("utf", UTF),
];

/// The match option modifiers the differential tests model.
pub const MATCH_BITS: &[(&str, u32)] = &[
    ("anchored", ANCHORED),
    ("endanchored", ENDANCHORED),
    ("no_utf_check", NO_UTF_CHECK),
    ("notbol", NOTBOL),
    ("notempty", NOTEMPTY),
    ("notempty_atstart", NOTEMPTY_ATSTART),
    ("noteol", NOTEOL),
    ("partial_hard", PARTIAL_HARD),
    ("partial_soft", PARTIAL_SOFT),
    ("ph", PARTIAL_HARD),
    ("ps", PARTIAL_SOFT),
];

/// Modifiers that do not change how a pattern matches.
pub const NO_EFFECT: &[&str] = &[
    "aftertext",
    "allaftertext",
    "allcaptures",
    "allusedtext",
    "altglobal",
    "bincode",
    "callout_info",
    "debug",
    "expand",
    "framesize",
    "fullbincode",
    "global",
    "hex",
    "info",
    "jitstack",
    "mark",
    "no_jit",
    "startchar",
    "subject_literal",
    "use_length",
    "copy_matched_subject",
    "callout_none",
    "zero_terminate",
];

/// The compile options a block asks for, or `None` if it uses a modifier
/// these tests do not model.
pub fn compile_options(block: &Block, mods: &[Modifier]) -> Option<CompileOptions> {
    let mut co = CompileOptions::default();
    let mut newline_set = false;
    for m in mods {
        if let Some(b) = bit(COMPILE_BITS, m.name) {
            if m.name == "extended" && m.short && co.options & EXTENDED != 0 {
                co.options = (co.options & !EXTENDED) | EXTENDED_MORE;
            } else if m.off {
                co.options &= !b;
            } else {
                co.options |= b;
            }
        } else if let Some(b) = bit(EXTRA_BITS, m.name) {
            if m.off {
                co.extra_options &= !b;
            } else {
                co.extra_options |= b;
            }
        } else if m.name == "newline" {
            let names = ["default", "cr", "lf", "crlf", "any", "anycrlf", "nul"];
            let value = m.value.as_deref()?;
            let nl = names.iter().position(|n| n.eq_ignore_ascii_case(value))?;
            newline_set = nl != 0;
            co.newline = if nl == 0 { 2 } else { u32::try_from(nl).ok()? };
        } else if m.name == "bsr" {
            let value = m.value.as_deref()?;
            co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                2
            } else {
                1
            };
        } else if !NO_EFFECT.contains(&m.name) {
            return None;
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    Some(co)
}

/// The match options, starting from `mo`, and the start offset of a
/// subject, or `None` if it uses a modifier these tests do not model (the
/// limits among them: the engines differ there by design, ABI-013).
/// `ovector` is accepted: each test chooses its own ovector sizes.
pub fn match_options_from<'a>(
    mut mo: MatchOptions,
    mods: impl Iterator<Item = &'a Modifier>,
) -> Option<(MatchOptions, usize)> {
    let mut offset = 0;
    for m in mods {
        if let Some(b) = bit(MATCH_BITS, m.name) {
            if m.off {
                mo.options &= !b;
            } else {
                mo.options |= b;
            }
        } else if m.name == "offset" || m.name == "startoffset" {
            offset = usize::try_from(m.number()?).ok()?;
        } else if m.name == "offset_limit" {
            mo.limits.offset_limit = usize::try_from(m.number()?).ok()?;
        } else if m.name == "ovector" {
        } else if !NO_EFFECT.contains(&m.name) {
            return None;
        }
    }
    Some((mo, offset))
}
