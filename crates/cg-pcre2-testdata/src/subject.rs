//! Subject lines: pcre2test's data escapes, the encoding of the subject in
//! UTF or non-UTF mode, and its way of printing strings (10.49
//! `process_data`, `pchars`, `utf8_to_ord`, `ord_to_utf8`).
//!
//! A line is parsed into [`Piece`]s once; it is encoded when the runner
//! knows whether the compiled pattern is in UTF mode, because pcre2test
//! decides that from the compiled code (a `(*UTF)` in the pattern counts).

use crate::modifiers::{Modifier, parse_modifiers};

/// The largest subject the runner builds from `\[...]{n}` repeats.
const MAX_SUBJECT: usize = 1 << 26;

/// How an escaped character value is stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    /// One byte, whatever the mode (`\xhh` in UTF mode).
    Raw,
    /// UTF-8, whatever the mode (`\N{U+hh}`).
    Utf,
    /// UTF-8 in UTF mode, else one byte.
    Mode,
    /// An octal escape: UTF-8 in UTF mode when above 255, else one byte.
    Octal,
}

/// One element of a subject line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    /// A byte copied from the line.
    Byte(u8),
    /// An escaped character value.
    Char(u32, Encoding),
    /// `\[...]{count}`.
    Repeat(Vec<Piece>, u32),
}

/// A parsed subject line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubjectLine {
    /// The subject, before encoding.
    pub pieces: Vec<Piece>,
    /// The modifiers after `\=`.
    pub modifiers: Vec<Modifier>,
    /// Whether the trimmed line is valid UTF-8 by pcre2test's check. In UTF
    /// mode an invalid line is refused before any escape is read.
    pub utf8_ok: bool,
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

/// Parses a subject line. `literal` is the `subject_literal` modifier: no
/// escapes, no modifiers. An error is the problem pcre2test reports with a
/// `** ` line.
pub fn parse_subject(line: &[u8], literal: bool) -> Result<SubjectLine, String> {
    let start = line
        .iter()
        .position(|&b| !is_space(b))
        .unwrap_or(line.len());
    let end = line
        .iter()
        .rposition(|&b| !is_space(b))
        .map_or(start, |i| i + 1);
    let text = line.get(start..end.max(start)).unwrap_or_default();
    let utf8_ok = valid_utf8_prefix(text);

    let mut stack: Vec<Vec<Piece>> = vec![Vec::new()];
    let mut modifiers = Vec::new();
    let mut p = 0;
    let at = |i: usize| text.get(i).copied();
    while let Some(c) = at(p).filter(|&c| c != 0) {
        p += 1;
        let top = stack.len();
        if c == b']' && top > 1 {
            if at(p) != Some(b'{') {
                return Err("expected '{' after \\[....]".into());
            }
            let digits = text.get(p + 1..).unwrap_or_default();
            let (neg, digits) = match digits.split_first() {
                Some((b'-', rest)) => (true, rest),
                _ => (false, digits),
            };
            let n = digits.iter().take_while(|b| b.is_ascii_digit()).count();
            let mut count: i64 = 0;
            for &d in digits.get(..n).unwrap_or_default() {
                count = count.saturating_mul(10).saturating_add(i64::from(d - b'0'));
            }
            if count > i64::from(i32::MAX) {
                return Err("repeat count too large".into());
            }
            p += 1 + usize::from(neg) + n;
            if at(p) != Some(b'}') {
                return Err("expected '}' after \\[...]{...".into());
            }
            p += 1;
            let count = u32::try_from(count).unwrap_or(0);
            if neg || count == 0 {
                return Err("zero or negative repeat not allowed".into());
            }
            let body = stack.pop().unwrap_or_default();
            if let Some(outer) = stack.last_mut() {
                outer.push(Piece::Repeat(body, count));
            }
            continue;
        }
        let piece = if c != b'\\' || literal {
            Piece::Byte(c)
        } else {
            let Some(e) = at(p) else {
                // A backslash at the end allows an empty line.
                continue;
            };
            p += 1;
            match e {
                b'\\' => Piece::Char(u32::from(b'\\'), Encoding::Mode),
                b'a' => Piece::Char(7, Encoding::Mode),
                b'b' => Piece::Char(8, Encoding::Mode),
                b'e' => Piece::Char(0x1b, Encoding::Mode),
                b'f' => Piece::Char(0x0c, Encoding::Mode),
                b'n' => Piece::Char(0x0a, Encoding::Mode),
                b'r' => Piece::Char(0x0d, Encoding::Mode),
                b't' => Piece::Char(0x09, Encoding::Mode),
                b'v' => Piece::Char(0x0b, Encoding::Mode),
                b'0'..=b'7' => {
                    let mut v = u32::from(e - b'0');
                    for _ in 0..2 {
                        match at(p) {
                            Some(d @ b'0'..=b'7') => {
                                v = v * 8 + u32::from(d - b'0');
                                p += 1;
                            }
                            _ => break,
                        }
                    }
                    Piece::Char(v, Encoding::Octal)
                }
                b'o' if at(p) == Some(b'{') => {
                    let mut v: u32 = 0;
                    let mut q = p + 1;
                    while let Some(d @ b'0'..=b'7') = at(q) {
                        if v >= 0x2000_0000 {
                            return Err("\\o{ escape too large".into());
                        }
                        v = v * 8 + u32::from(d - b'0');
                        q += 1;
                    }
                    if q == p + 1 || at(q) != Some(b'}') {
                        return Err("malformed \\o{ escape".into());
                    }
                    p = q + 1;
                    Piece::Char(v, Encoding::Mode)
                }
                b'o' => Piece::Char(u32::from(b'o'), Encoding::Mode),
                b'x' if at(p) == Some(b'{') => {
                    // Only the first eight digits count (pcre2test warns).
                    let mut v: u32 = 0;
                    let mut q = p + 1;
                    let mut n = 0;
                    while let Some(d) = at(q).filter(u8::is_ascii_hexdigit) {
                        if n < 8 {
                            v = (v << 4) | hex_value(d);
                        }
                        n += 1;
                        q += 1;
                    }
                    if n == 0 || at(q) != Some(b'}') {
                        return Err("malformed \\x{ escape".into());
                    }
                    p = q + 1;
                    Piece::Char(v, Encoding::Mode)
                }
                b'x' => {
                    let mut v = 0;
                    for _ in 0..2 {
                        match at(p).filter(u8::is_ascii_hexdigit) {
                            Some(d) => {
                                v = (v << 4) | hex_value(d);
                                p += 1;
                            }
                            None => break,
                        }
                    }
                    Piece::Char(v, Encoding::Raw)
                }
                b'N' => {
                    let rest = text.get(p..).unwrap_or_default();
                    let digits = rest.get(3..).unwrap_or_default();
                    let n = digits.iter().take_while(|b| b.is_ascii_hexdigit()).count();
                    let mut v: u64 = 0;
                    for &d in digits.get(..n).unwrap_or_default() {
                        v = v.saturating_mul(16).saturating_add(u64::from(hex_value(d)));
                    }
                    if !rest.starts_with(b"{U+")
                        || n == 0
                        || digits.get(n) != Some(&b'}')
                        || v > u64::from(u32::MAX)
                    {
                        return Err("malformed \\N{U+ escape".into());
                    }
                    p += 3 + n + 1;
                    Piece::Char(u32::try_from(v).unwrap_or(0), Encoding::Utf)
                }
                b'=' => {
                    modifiers = parse_modifiers(text.get(p..).unwrap_or_default())?;
                    break;
                }
                b'[' => {
                    if top > 1 {
                        return Err("nested replication is not supported".into());
                    }
                    stack.push(Vec::new());
                    continue;
                }
                e if e.is_ascii_alphanumeric() => {
                    return Err(format!(
                        "unrecognized escape sequence \"\\{}\"",
                        char::from(e)
                    ));
                }
                e => Piece::Char(u32::from(e), Encoding::Mode),
            }
        };
        if let Some(top) = stack.last_mut() {
            top.push(piece);
        }
    }
    // An unterminated `\[` is kept as written: pcre2test copies the bytes.
    while stack.len() > 1 {
        let body = stack.pop().unwrap_or_default();
        if let Some(outer) = stack.last_mut() {
            outer.extend(body);
        }
    }
    Ok(SubjectLine {
        pieces: stack.pop().unwrap_or_default(),
        modifiers,
        utf8_ok,
    })
}

fn hex_value(d: u8) -> u32 {
    u32::from(match d {
        b'0'..=b'9' => d - b'0',
        b'a'..=b'f' => d - b'a' + 10,
        _ => d.wrapping_sub(b'A').wrapping_add(10),
    })
}

impl SubjectLine {
    /// The subject's code units, in UTF mode or not. An error is the
    /// problem pcre2test reports with a `** ` line.
    pub fn encode(&self, utf: bool) -> Result<Vec<u8>, String> {
        if utf && !self.utf8_ok {
            return Err("invalid UTF-8 string cannot be used as input in UTF mode".into());
        }
        let mut out = Vec::new();
        encode_into(&self.pieces, utf, &mut out)?;
        Ok(out)
    }
}

fn encode_into(pieces: &[Piece], utf: bool, out: &mut Vec<u8>) -> Result<(), String> {
    for piece in pieces {
        match piece {
            Piece::Byte(b) => push(out, &[*b])?,
            &Piece::Char(c, enc) => {
                let as_utf = match enc {
                    Encoding::Raw => false,
                    Encoding::Utf => true,
                    Encoding::Mode => utf,
                    Encoding::Octal => utf && c > 0xff,
                };
                if as_utf {
                    let mut buf = [0u8; 6];
                    let n = ord_to_utf8(c, &mut buf)
                        .ok_or_else(|| format!("character \\N{{U+{c:x}}} cannot be UTF-8"))?;
                    push(out, buf.get(..n).unwrap_or_default())?;
                } else if c > 0xff {
                    return Err(format!("character \\x{{{c:x}}} is greater than 255"));
                } else {
                    push(out, &[c.to_le_bytes()[0]])?;
                }
            }
            Piece::Repeat(body, count) => {
                let mut once = Vec::new();
                encode_into(body, utf, &mut once)?;
                let total = usize::try_from(*count)
                    .ok()
                    .and_then(|n| n.checked_mul(once.len()))
                    .filter(|&t| t <= MAX_SUBJECT.saturating_sub(out.len()))
                    .ok_or("expanded content too large")?;
                out.try_reserve(total).map_err(|_| "out of memory")?;
                for _ in 0..*count {
                    out.extend_from_slice(&once);
                }
            }
        }
    }
    Ok(())
}

fn push(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), String> {
    if out.len().saturating_add(bytes.len()) > MAX_SUBJECT {
        return Err("expanded content too large".into());
    }
    out.extend_from_slice(bytes);
    Ok(())
}

/// pcre2test's `ord_to_utf8`: up to six bytes, so values above U+10FFFF
/// (up to 0x7fffffff) encode too. `None` above that.
pub(crate) fn ord_to_utf8(c: u32, buf: &mut [u8; 6]) -> Option<usize> {
    const LIMITS: [u32; 6] = [0x7f, 0x7ff, 0xffff, 0x1f_ffff, 0x3ff_ffff, 0x7fff_ffff];
    const LEAD: [u8; 6] = [0, 0xc0, 0xe0, 0xf0, 0xf8, 0xfc];
    let extra = LIMITS.iter().position(|&l| c <= l)?;
    let mut v = c;
    for j in (1..=extra).rev() {
        *buf.get_mut(j)? = 0x80 | (v & 0x3f).to_le_bytes()[0];
        v >>= 6;
    }
    *buf.get_mut(0)? = LEAD.get(extra)? | v.to_le_bytes()[0];
    Some(extra + 1)
}

/// pcre2test's `utf8_to_ord`: the character at the start of `s` and its
/// length. It accepts surrogates and values up to 0x7fffffff but checks
/// that the encoding is the shortest one. `None` for invalid UTF-8.
pub(crate) fn utf8_to_ord(s: &[u8]) -> Option<(u32, usize)> {
    const MASK: [u8; 6] = [0xff, 0x1f, 0x0f, 0x07, 0x03, 0x01];
    const LIMITS: [u32; 6] = [0x7f, 0x7ff, 0xffff, 0x1f_ffff, 0x3ff_ffff, 0x7fff_ffff];
    let &c = s.first()?;
    let extra = usize::try_from(c.leading_ones()).ok()?;
    if extra == 0 {
        return Some((u32::from(c), 1));
    }
    let extra = extra - 1;
    if extra == 0 || extra >= 6 {
        return None;
    }
    let mut d = u32::from(c & MASK.get(extra)?);
    for j in 1..=extra {
        let &b = s.get(j)?;
        if b & 0xc0 != 0x80 {
            return None;
        }
        d = (d << 6) | u32::from(b & 0x3f);
    }
    if LIMITS.iter().position(|&l| d <= l)? != extra {
        return None;
    }
    Some((d, extra + 1))
}

/// A whole string decoded as RFC 2279 UTF-8: up to six bytes, surrogates
/// allowed. `None` for a malformed sequence. Unlike `utf8_to_ord` (and
/// pcre2test), it does not reject overlong encodings: `\xc0\x80` decodes
/// to `[0]`.
pub fn utf8_values(s: &[u8]) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&b) = s.get(i) {
        let (extra, init) = match b {
            0x00..=0x7f => (0, u32::from(b)),
            0xc0..=0xdf => (1, u32::from(b & 0x1f)),
            0xe0..=0xef => (2, u32::from(b & 0x0f)),
            0xf0..=0xf7 => (3, u32::from(b & 0x07)),
            0xf8..=0xfb => (4, u32::from(b & 0x03)),
            0xfc..=0xfd => (5, u32::from(b & 0x01)),
            _ => return None,
        };
        let mut c = init;
        for k in 1..=extra {
            let t = *s.get(i + k)?;
            if t & 0xc0 != 0x80 {
                return None;
            }
            c = (c << 6) | u32::from(t & 0x3f);
        }
        out.push(c);
        i += extra + 1;
    }
    Some(out)
}

/// pcre2test's UTF-8 check of a subject line, which stops at a NUL.
fn valid_utf8_prefix(s: &[u8]) -> bool {
    let mut i = 0;
    while let Some(&b) = s.get(i) {
        if b == 0 {
            break;
        }
        match utf8_to_ord(s.get(i..).unwrap_or_default()) {
            Some((_, n)) => i += n,
            None => return false,
        }
    }
    true
}

/// pcre2test's `pchar`: printable ASCII as itself, anything else as a hex
/// escape. Returns the number of characters printed.
fn pchar(out: &mut Vec<u8>, c: u32, utf: bool) -> usize {
    let before = out.len();
    if (32..127).contains(&c) {
        out.push(c.to_le_bytes()[0]);
    } else if c < 0x100 && !utf {
        out.extend_from_slice(format!("\\x{c:02x}").as_bytes());
    } else {
        out.extend_from_slice(format!("\\x{{{c:02x}}}").as_bytes());
    }
    out.len() - before
}

/// pcre2test's `pchars`: prints `s`, decoding UTF-8 in UTF mode (bytes that
/// do not decode print one by one). Returns the number of characters
/// printed.
pub(crate) fn pchars(out: &mut Vec<u8>, s: &[u8], utf: bool) -> usize {
    let mut n = 0;
    let mut i = 0;
    while let Some(&b) = s.get(i) {
        if utf && let Some((c, len)) = utf8_to_ord(s.get(i..).unwrap_or_default()) {
            n += pchar(out, c, utf);
            i += len;
            continue;
        }
        n += pchar(out, u32::from(b), utf);
        i += 1;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enc(line: &str, utf: bool) -> Vec<u8> {
        parse_subject(line.as_bytes(), false)
            .unwrap()
            .encode(utf)
            .unwrap()
    }

    #[test]
    fn escapes() {
        assert_eq!(enc("    abc  ", false), b"abc");
        assert_eq!(
            enc(r"abcd\t\n\r\f\a\e9;\$\\?caxyz", false),
            b"abcd\t\n\r\x0c\x07\x1b9;$\\?caxyz"
        );
        assert_eq!(enc(r"\0\101\1234", false), b"\0AS4");
        assert_eq!(enc(r"\x41\x4g\x", false), b"A\x04g\0");
        assert_eq!(enc(r"\o{101}\o", false), b"Ao");
        assert_eq!(enc(r"a\[bc]{3}d", false), b"abcbcbcd");
        assert_eq!(enc("ab\\", false), b"ab");
        assert_eq!(enc(r"a]b", false), b"a]b");
        // UTF mode: \x{} is UTF-8, \xhh one byte, octal above 255 UTF-8.
        assert_eq!(
            enc(r"\x{e9}\xe9\351\401", true),
            b"\xc3\xa9\xe9\xe9\xc4\x81"
        );
        assert_eq!(enc(r"\N{U+e9}", false), b"\xc3\xa9");
        assert_eq!(enc("\u{e9}", true), "\u{e9}".as_bytes());
        let line = parse_subject(br"abc\=ps,offset=1", false).unwrap();
        assert_eq!(line.modifiers.len(), 2);
        let lit = parse_subject(br"a\tb\=ps", true).unwrap();
        assert!(lit.modifiers.is_empty());
        assert_eq!(lit.encode(false).unwrap(), br"a\tb\=ps");
    }

    // Negative: malformed escapes, oversized values and runaway repeats are
    // refused, as pcre2test refuses them.
    #[test]
    fn refused() {
        for bad in [
            r"\q",
            r"\x{zz}",
            r"\x{41",
            r"\o{8}",
            r"\o{77777777777}",
            r"\N{U+}",
            r"\N{U+41",
            r"\[a]x",
            r"\[a]{0}",
            r"\[a]{-1}",
            r"\[a]{99999999999}",
            r"\[a\[b]{2}]{2}",
            r"x\=sr,i",
        ] {
            assert!(parse_subject(bad.as_bytes(), false).is_err(), "{bad}");
        }
        let big = parse_subject(br"\[abcd]{2000000000}", false).unwrap();
        assert!(big.encode(false).is_err());
        let wide = parse_subject(br"\x{100}", false).unwrap();
        assert!(wide.encode(false).is_err());
        assert!(wide.encode(true).is_ok());
        let invalid = parse_subject(b"a\xffb", false).unwrap();
        assert!(invalid.encode(true).is_err());
        assert_eq!(invalid.encode(false).unwrap(), b"a\xffb");
    }

    #[test]
    fn utf8_helpers() {
        let mut buf = [0u8; 6];
        for c in [
            0,
            0x7f,
            0x80,
            0x7ff,
            0x800,
            0xd800,
            0xffff,
            0x10ffff,
            0x7fff_ffff,
        ] {
            let n = ord_to_utf8(c, &mut buf).unwrap();
            assert_eq!(utf8_to_ord(&buf[..n]), Some((c, n)), "{c:x}");
        }
        assert_eq!(ord_to_utf8(0x8000_0000, &mut buf), None);
        // Overlong, truncated and stray continuation bytes.
        assert_eq!(utf8_to_ord(b"\xc0\x80"), None);
        assert_eq!(utf8_to_ord(b"\xe0\x80"), None);
        assert_eq!(utf8_to_ord(b"\x80"), None);
        assert_eq!(utf8_to_ord(b"\xfe"), None);
    }

    #[test]
    fn printing() {
        let show = |s: &[u8], utf| {
            let mut out = Vec::new();
            let n = pchars(&mut out, s, utf);
            (String::from_utf8(out).unwrap(), n)
        };
        assert_eq!(show(b"ab\n", false), (r"ab\x0a".into(), 6));
        assert_eq!(show(b"ab\n", true), (r"ab\x{0a}".into(), 8));
        assert_eq!(
            show("\u{e9}\u{100}".as_bytes(), true),
            (r"\x{e9}\x{100}".into(), 13)
        );
        assert_eq!(show(b"\xc3\xa9", false), (r"\xc3\xa9".into(), 8));
        assert_eq!(show(b"\xff", true), (r"\x{ff}".into(), 6));
    }
}
