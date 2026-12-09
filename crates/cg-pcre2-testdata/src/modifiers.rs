//! Modifier lists on pattern and subject lines, parsed as `pcre2test`'s
//! `decode_modifiers` does (10.49 `src/pcre2test_inc.h`).
//!
//! The parser knows every modifier name and which ones take a value, so it
//! can tell a full name from a group of one-letter modifiers. It does not
//! check where a modifier may appear: pcre2test reports that with a `** `
//! line in the expected output, and the runner skips such items.

/// What follows a modifier name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arg {
    /// An on/off modifier (`MOD_CTL`, `MOD_OPT`, `MOD_OPTMZ`); `-name`
    /// turns it off.
    Flag,
    /// `=` and an unsigned 32-bit integer (`MOD_INT`).
    Int,
    /// `=` and an unsigned size (`MOD_SIZ`).
    Size,
    /// `=` and a signed 32-bit integer (`MOD_INS`).
    SignedInt,
    /// `=` and one or two unsigned integers, `n` or `n:m` (`MOD_IN2`).
    Int2,
    /// `=` and a newline name (`MOD_NL`).
    Newline,
    /// `=` and a `\R` convention name (`MOD_BSR`).
    Bsr,
    /// An integer that defaults when `=` is absent (`MOD_IND`).
    OptionalInt,
    /// `=` and any text up to the next comma (`MOD_STR`, `MOD_NN`,
    /// `MOD_CHR`, `MOD_CON`).
    Text,
}

/// Every long modifier name in pcre2test 10.49's `modlist`, in its order.
const MODIFIERS: &[(&str, Arg)] = &[
    ("aftertext", Arg::Flag),
    ("allaftertext", Arg::Flag),
    ("allcaptures", Arg::Flag),
    ("allow_empty_class", Arg::Flag),
    ("allow_lookaround_bsk", Arg::Flag),
    ("allow_surrogate_escapes", Arg::Flag),
    ("allusedtext", Arg::Flag),
    ("allvector", Arg::Flag),
    ("alt_bsux", Arg::Flag),
    ("alt_circumflex", Arg::Flag),
    ("alt_extended_class", Arg::Flag),
    ("alt_verbnames", Arg::Flag),
    ("altglobal", Arg::Flag),
    ("anchored", Arg::Flag),
    ("ascii_all", Arg::Flag),
    ("ascii_bsd", Arg::Flag),
    ("ascii_bss", Arg::Flag),
    ("ascii_bsw", Arg::Flag),
    ("ascii_digit", Arg::Flag),
    ("ascii_posix", Arg::Flag),
    ("auto_callout", Arg::Flag),
    ("auto_possess", Arg::Flag),
    ("auto_possess_off", Arg::Flag),
    ("bad_escape_is_literal", Arg::Flag),
    ("bincode", Arg::Flag),
    ("bsr", Arg::Bsr),
    ("callout_capture", Arg::Flag),
    ("callout_data", Arg::SignedInt),
    ("callout_error", Arg::Int2),
    ("callout_extra", Arg::Flag),
    ("callout_fail", Arg::Int2),
    ("callout_info", Arg::Flag),
    ("callout_no_where", Arg::Flag),
    ("callout_none", Arg::Flag),
    ("caseless", Arg::Flag),
    ("caseless_restrict", Arg::Flag),
    ("convert", Arg::Text),
    ("convert_glob_escape", Arg::Text),
    ("convert_glob_separator", Arg::Text),
    ("convert_length", Arg::Int),
    ("copy", Arg::Text),
    ("copy_matched_subject", Arg::Flag),
    ("debug", Arg::Flag),
    ("depth_limit", Arg::Int),
    ("dfa", Arg::Flag),
    ("dfa_restart", Arg::Flag),
    ("dfa_shortest", Arg::Flag),
    ("disable_recurseloop_check", Arg::Flag),
    ("dollar_endonly", Arg::Flag),
    ("dotall", Arg::Flag),
    ("dotstar_anchor", Arg::Flag),
    ("dotstar_anchor_off", Arg::Flag),
    ("dupnames", Arg::Flag),
    ("endanchored", Arg::Flag),
    ("escaped_cr_is_lf", Arg::Flag),
    ("expand", Arg::Flag),
    ("extended", Arg::Flag),
    ("extended_more", Arg::Flag),
    ("extra_alt_bsux", Arg::Flag),
    ("find_limits", Arg::Flag),
    ("find_limits_noheap", Arg::Flag),
    ("firstline", Arg::Flag),
    ("framesize", Arg::Flag),
    ("fullbincode", Arg::Flag),
    ("get", Arg::Text),
    ("getall", Arg::Flag),
    ("global", Arg::Flag),
    ("heap_limit", Arg::Int),
    ("heapframes_size", Arg::Flag),
    ("hex", Arg::Flag),
    ("info", Arg::Flag),
    ("jit", Arg::OptionalInt),
    ("jitfast", Arg::Flag),
    ("jitstack", Arg::Int),
    ("jitverify", Arg::Flag),
    ("literal", Arg::Flag),
    ("locale", Arg::Text),
    ("mark", Arg::Flag),
    ("match_invalid_utf", Arg::Flag),
    ("match_limit", Arg::Int),
    ("match_line", Arg::Flag),
    ("match_unset_backref", Arg::Flag),
    ("match_word", Arg::Flag),
    ("max_pattern_compiled_length", Arg::Size),
    ("max_pattern_length", Arg::Size),
    ("max_varlookbehind", Arg::Int),
    ("memory", Arg::Flag),
    ("multiline", Arg::Flag),
    ("never_backslash_c", Arg::Flag),
    ("never_callout", Arg::Flag),
    ("never_ucp", Arg::Flag),
    ("never_utf", Arg::Flag),
    ("newline", Arg::Newline),
    ("no_auto_capture", Arg::Flag),
    ("no_auto_possess", Arg::Flag),
    ("no_bs0", Arg::Flag),
    ("no_dotstar_anchor", Arg::Flag),
    ("no_jit", Arg::Flag),
    ("no_start_optimize", Arg::Flag),
    ("no_utf_check", Arg::Flag),
    ("notbol", Arg::Flag),
    ("notempty", Arg::Flag),
    ("notempty_atstart", Arg::Flag),
    ("noteol", Arg::Flag),
    ("null_context", Arg::Flag),
    ("null_pattern", Arg::Flag),
    ("null_replacement", Arg::Flag),
    ("null_subject", Arg::Flag),
    ("null_substitute_match_data", Arg::Flag),
    ("offset", Arg::Size),
    ("offset_limit", Arg::Size),
    ("optimization_full", Arg::Flag),
    ("optimization_none", Arg::Flag),
    ("ovector", Arg::Int),
    ("parens_nest_limit", Arg::Int),
    ("partial_hard", Arg::Flag),
    ("partial_soft", Arg::Flag),
    ("ph", Arg::Flag),
    ("posix", Arg::Flag),
    ("posix_nosub", Arg::Flag),
    ("posix_startend", Arg::Int2),
    ("ps", Arg::Flag),
    ("push", Arg::Flag),
    ("pushcopy", Arg::Flag),
    ("pushtablescopy", Arg::Flag),
    ("python_octal", Arg::Flag),
    ("recursion_limit", Arg::Int),
    ("regerror_buffsize", Arg::SignedInt),
    ("replace", Arg::Text),
    ("stackguard", Arg::Int),
    ("start_optimize", Arg::Flag),
    ("start_optimize_off", Arg::Flag),
    ("startchar", Arg::Flag),
    ("startoffset", Arg::Size),
    ("subject_literal", Arg::Flag),
    ("substitute_callout", Arg::Flag),
    ("substitute_case_callout", Arg::Flag),
    ("substitute_extended", Arg::Flag),
    ("substitute_literal", Arg::Flag),
    ("substitute_matched", Arg::Flag),
    ("substitute_overflow_length", Arg::Flag),
    ("substitute_replacement_only", Arg::Flag),
    ("substitute_skip", Arg::Int),
    ("substitute_stop", Arg::Int),
    ("substitute_subject", Arg::Text),
    ("substitute_unknown_unset", Arg::Flag),
    ("substitute_unset_empty", Arg::Flag),
    ("tables", Arg::Int),
    ("turkish_casing", Arg::Flag),
    ("ucp", Arg::Flag),
    ("ungreedy", Arg::Flag),
    ("use_length", Arg::Flag),
    ("use_offset_limit", Arg::Flag),
    ("utf", Arg::Flag),
    ("utf8_input", Arg::Flag),
    ("zero_terminate", Arg::Flag),
];

/// pcre2test's one-letter abbreviations (`c1modlist`).
const SHORT: &[(u8, &str)] = &[
    (b'B', "bincode"),
    (b'I', "info"),
    (b'a', "ascii_all"),
    (b'g', "global"),
    (b'i', "caseless"),
    (b'm', "multiline"),
    (b'n', "no_auto_capture"),
    (b'r', "caseless_restrict"),
    (b's', "dotall"),
    (b'x', "extended"),
];

/// The newline names `newline=` accepts, at their `PCRE2_NEWLINE_*` value
/// (0 is "the library default").
pub(crate) const NEWLINES: &[&str] = &["default", "cr", "lf", "crlf", "any", "anycrlf", "nul"];

/// One parsed modifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Modifier {
    /// The full modifier name (one-letter forms are expanded).
    pub name: &'static str,
    /// `-name`: turn the flag off.
    pub off: bool,
    /// The text after `=`, for modifiers that take a value.
    pub value: Option<String>,
    /// Set from a one-letter group. Matters for `x`: a second `x` turns
    /// `PCRE2_EXTENDED` into `PCRE2_EXTENDED_MORE`.
    pub short: bool,
}

impl Modifier {
    /// The value as an unsigned number (pcre2test's `strtoul` after its
    /// leading-digit check).
    pub fn number(&self) -> Option<u64> {
        leading_number(self.value.as_deref()?.as_bytes()).map(|(n, _)| n)
    }
}

fn lookup(name: &[u8]) -> Option<(&'static str, Arg)> {
    MODIFIERS
        .iter()
        .find(|(n, _)| n.as_bytes() == name)
        .copied()
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

/// Leading decimal digits as a number, and the rest. `None` when there is
/// no digit or the number overflows `u64`.
fn leading_number(s: &[u8]) -> Option<(u64, &[u8])> {
    let digits = s.iter().take_while(|b| b.is_ascii_digit()).count();
    if digits == 0 {
        return None;
    }
    let mut n: u64 = 0;
    for &b in s.get(..digits)? {
        n = n.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some((n, s.get(digits..)?))
}

/// What may follow a value: pcre2test wants a comma, a space or the end.
fn value_end_ok(rest: &[u8]) -> bool {
    rest.first().is_none_or(|&b| b == b',' || is_space(b))
}

/// An unsigned number up to `max` at the start of `v`, and the rest.
fn unsigned(v: &[u8], max: u64) -> Result<&[u8], ()> {
    match leading_number(v) {
        Some((n, rest)) if n <= max => Ok(rest),
        _ => Err(()),
    }
}

fn check_value(name: &str, arg: Arg, value: &[u8]) -> Result<(), String> {
    let bad = || Err(format!("invalid value in \"{name}={}\"", lossy(value)));
    let ok = match arg {
        Arg::Flag | Arg::Text => true,
        Arg::Int => unsigned(value, u64::from(u32::MAX)).is_ok_and(value_end_ok),
        Arg::OptionalInt => {
            value.is_empty() || unsigned(value, u64::from(u32::MAX)).is_ok_and(value_end_ok)
        }
        Arg::Size => unsigned(value, u64::MAX - 1).is_ok_and(value_end_ok),
        Arg::SignedInt => {
            let (neg, digits) = match value.split_first() {
                Some((b'-', rest)) => (true, rest),
                _ => (false, value),
            };
            let max = if neg { 1u64 << 31 } else { (1u64 << 31) - 1 };
            unsigned(digits, max).is_ok_and(value_end_ok)
        }
        Arg::Int2 => match unsigned(value, u64::from(u32::MAX)) {
            Ok(rest) => match rest.split_first() {
                Some((b':', second)) => {
                    unsigned(second, u64::from(u32::MAX)).is_ok_and(value_end_ok)
                }
                _ => value_end_ok(rest),
            },
            Err(()) => false,
        },
        Arg::Newline => NEWLINES
            .iter()
            .any(|n| value.eq_ignore_ascii_case(n.as_bytes())),
        Arg::Bsr => [&b"default"[..], b"anycrlf", b"unicode"]
            .iter()
            .any(|n| value.eq_ignore_ascii_case(n)),
    };
    if ok { Ok(()) } else { bad() }
}

pub(crate) fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// Parses a modifier list (the text after a pattern's closing delimiter, or
/// after `\=` on a subject line). An error is the problem pcre2test would
/// report with a `** ` line.
pub fn parse_modifiers(text: &[u8]) -> Result<Vec<Modifier>, String> {
    let mut out = Vec::new();
    let mut first = true;
    let mut p = 0;
    loop {
        while text.get(p).is_some_and(|&b| is_space(b) || b == b',') {
            p += 1;
        }
        if p >= text.len() {
            break;
        }
        let mut ep = text
            .get(p..)
            .and_then(|t| t.iter().position(|&b| b == b','))
            .map_or(text.len(), |i| p + i);
        if ep == text.len() {
            while ep > p && text.get(ep - 1).is_some_and(|&b| is_space(b)) {
                ep -= 1;
            }
        }
        let item = text.get(p..ep).unwrap_or_default();
        let (off, item) = match item.split_first() {
            Some((b'-', rest)) => (true, rest),
            _ => (false, item),
        };
        let eq = item.iter().position(|&b| b == b'=');
        let name = item.get(..eq.unwrap_or(item.len())).unwrap_or_default();
        match lookup(name) {
            Some((full, arg)) => {
                let value = eq.and_then(|i| item.get(i + 1..));
                let takes_value = !matches!(arg, Arg::Flag)
                    && (!matches!(arg, Arg::OptionalInt) || value.is_some());
                let value = if takes_value {
                    let Some(value) = value else {
                        return Err(format!("'=' expected after \"{full}\""));
                    };
                    if off {
                        return Err(format!("'-' is not valid for \"{full}\""));
                    }
                    check_value(full, arg, value)?;
                    Some(lossy(value))
                } else if eq.is_some() {
                    return Err(format!("unrecognized modifier '{}'", lossy(item)));
                } else {
                    None
                };
                out.push(Modifier {
                    name: full,
                    off,
                    value,
                    short: false,
                });
            }
            None => {
                // Only one group of one-letter modifiers is allowed, and
                // pcre2test ignores a leading '-' on it.
                if !first {
                    return Err(format!("unrecognized modifier \"{}\"", lossy(item)));
                }
                first = false;
                for &c in item {
                    if c == b'\n' {
                        break;
                    }
                    let Some(&(_, full)) = SHORT.iter().find(|(s, _)| *s == c) else {
                        return Err(format!(
                            "unrecognized modifier '{}' in modifier string \"{}\"",
                            char::from(c),
                            lossy(item)
                        ));
                    };
                    out.push(Modifier {
                        name: full,
                        off: false,
                        value: None,
                        short: true,
                    });
                }
            }
        }
        p = ep;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(text: &str) -> Vec<(&'static str, bool, Option<String>)> {
        parse_modifiers(text.as_bytes())
            .unwrap()
            .into_iter()
            .map(|m| (m.name, m.off, m.value))
            .collect()
    }

    #[test]
    fn table_is_sorted_and_complete() {
        assert!(MODIFIERS.windows(2).all(|w| w[0].0 < w[1].0));
        assert_eq!(MODIFIERS.len(), 156);
        for (_, full) in SHORT {
            assert!(lookup(full.as_bytes()).is_some(), "{full}");
        }
    }

    #[test]
    fn full_names_values_and_letters() {
        assert_eq!(
            names("Ii,aftertext, -mark,newline=CRLF, ovector=3\n"),
            vec![
                ("info", false, None),
                ("caseless", false, None),
                ("aftertext", false, None),
                ("mark", true, None),
                ("newline", false, Some("CRLF".into())),
                ("ovector", false, Some("3".into())),
            ]
        );
        // One letter group may follow full names.
        assert_eq!(names("dotall,g").len(), 2);
        assert_eq!(names("jit").len(), 1);
        assert_eq!(names("jit=3")[0].2.as_deref(), Some("3"));
        assert_eq!(names("replace=a b").len(), 1);
        assert!(parse_modifiers(b"").unwrap().is_empty());
        let xx = parse_modifiers(b"xx").unwrap();
        assert!(xx.iter().all(|m| m.short && m.name == "extended"));
    }

    // Negative: the errors pcre2test reports with a `** ` line.
    #[test]
    fn rejects_what_pcre2test_rejects() {
        for bad in [
            "i,sr",
            "y_)/debug",
            "ovector=7777777777",
            "ovector=11000000000",
            "offset=-4",
            "offset_limit=1100000000000000000000",
            "newline=bad",
            "callout_fail=1:11000000000",
            "callout_data=-11000000000",
            "ovector",
            "-ovector=1",
            "mark=1",
            "ovector=5x",
        ] {
            assert!(parse_modifiers(bad.as_bytes()).is_err(), "{bad}");
        }
        assert!(parse_modifiers(b"sr").is_ok());
        assert!(parse_modifiers(b"callout_data=-5").is_ok());
        assert!(parse_modifiers(b"callout_fail=1:2").is_ok());
    }
}
