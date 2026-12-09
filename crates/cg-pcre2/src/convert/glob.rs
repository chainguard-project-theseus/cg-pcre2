//! Upstream's `convert_glob()`: Bash-style globs to PCRE2 syntax, step for
//! step, quirks included (`pcre2convert.3`).
//!
//! The output starts with `(?s)`, then `\A` unless the glob starts with a
//! wildcard that can match from anywhere, and ends with `\z` unless it
//! ends with one that can match to the end. With the convert context's
//! separator `S` (`/`, `\` or `.`, escaped when it is a metacharacter) and
//! escape character `E` (0 for none):
//!
//! - `?` is `[^S]`, and `*` is `[^S]*?` (`[^S]*+` at the end), after a
//!   `(*COMMIT)` unless it starts the glob (`(?>` ... `)` instead after a
//!   `**`). With `PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR` they are `.` and
//!   `.*?`, and a leading or trailing `*` is dropped.
//! - Two or more `*` are `**`, which crosses separators: `(?:\AS)` at the
//!   start (or nothing), `(*COMMIT)(?:.*?S)??` between separators,
//!   `(*COMMIT).*?` elsewhere, and nothing at the end. Under
//!   `PCRE2_CONVERT_GLOB_NO_STARSTAR` they are one `*`.
//! - `[...]`, `[!...]` and `[^...]` are bracket expressions. A negated one
//!   never matches `S` (it gains `S`); a positive one that could match `S`
//!   gains `(?<!S)` after it. `[:name:]` is kept, `]` first is a member, and
//!   `[ ] \ -` are escaped. `E` escapes the next character, also inside a
//!   bracket. A missing `]` is `PCRE2_ERROR_MISSING_SQUARE_BRACKET`; a range
//!   that runs backwards or ends in a POSIX class is
//!   `PCRE2_ERROR_CONVERT_SYNTAX`. Without wild separators a negated
//!   bracket gains a stale unit of upstream's fragment buffer (a quirk,
//!   kept: `[!a]` at the start is `[^sa]`).
//! - `E` at the end is `PCRE2_ERROR_CONVERT_SYNTAX`; any other character is
//!   copied, escaped if it is one of `\ ? * + | . ^ $ { } [ ] ( )` or NUL.
//!
//! Errors report the offset upstream reports: where the scan stopped. The
//! main loop reads code units (`S` and `E` are ASCII, so a UTF character's
//! units are copied as they come); a bracket expression reads characters,
//! as upstream's `GETCHARINCTEST` does.
//!
//! Upstream counts its output while writing what fits in the caller's
//! buffer and reports a short buffer only at the end, so a syntax error
//! later in the pattern wins; the converter does the same: past the
//! buffer it stops storing units, not scanning. Output per pattern unit is
//! bounded by a constant (at most 21 units for `**S`), and every scan moves
//! forward, so conversion is linear in the pattern.

use cg_pcre2_syntax::{Width, codes};

use super::{ConvertError, GLOB, GLOB_NO_STARSTAR, GLOB_NO_WILD_SEPARATOR, Settings, Writer};
use vstd::prelude::*;

verus! {

/// Upstream's `pcre2_escaped_literals`.
// Verus needs the lifetime spelled out.
#[allow(clippy::redundant_static_lifetimes)]
exec const ESCAPED_LITERALS: &'static [u8] = b"\\?*+|.^${}[]()";

/// Upstream's `posix_classes`, in its order: a class's index is its
/// position plus one.
#[allow(clippy::redundant_static_lifetimes)]
exec const POSIX_CLASSES: [&'static [u8]; 14] = [
    b"alpha", b"lower", b"upper", b"alnum", b"ascii", b"blank", b"cntrl", b"digit", b"graph",
    b"print", b"punct", b"space", b"word", b"xdigit",
];

const fn ch(b: u8) -> u32 {
    b as u32
}

/// `strchr(pcre2_escaped_literals, c) != NULL` for `c < 255`. `strchr`
/// finds the terminator, so NUL is in the set.
fn is_escaped_literal(c: u32) -> bool {
    c < 255 && (c == 0 || u8::try_from(c).is_ok_and(|b| ESCAPED_LITERALS.contains(&b)))
}

/// Upstream's `convert_glob_char_in_class` on the default (C locale)
/// character tables: whether `c` is in the POSIX class `class_index`.
fn char_in_class(class_index: usize, c: u32) -> bool {
    // The default tables give nothing above ASCII a class.
    let Ok(b) = u8::try_from(c) else {
        return false;
    };
    if !b.is_ascii() {
        return false;
    }
    match class_index {
        1 => b.is_ascii_alphabetic(),
        2 => b.is_ascii_lowercase(),
        3 => b.is_ascii_uppercase(),
        4 => b.is_ascii_alphanumeric(),
        5 => true,
        6 => b == b' ' || b == b'\t',
        7 => b.is_ascii_control(),
        8 => b.is_ascii_digit(),
        9 => b.is_ascii_graphic(),
        10 => b.is_ascii_graphic() || b == b' ',
        11 => b.is_ascii_punctuation(),
        // isspace(): space, \t, \n, \v, \f, \r.
        12 => b == b' ' || (0x09..=0x0d).contains(&b),
        13 => b.is_ascii_alphanumeric() || b == b'_',
        14 => b.is_ascii_hexdigit(),
        _ => false,
    }
}

/// The output: upstream's `pcre2_output_context`. Units past the caller's
/// buffer are counted (as `overflow`), not stored.
#[derive(Debug)]
struct Out<'w, 'a> {
    w: &'w mut Writer<'a>,
    overflow: bool,
    /// `out_str[2]`: the third unit of the last fragment of three or more
    /// that upstream staged in its fragment buffer (see `parse_range`).
    stale: u32,
}

impl Out<'_, '_> {
    /// Units stored so far.
    spec fn len(&self) -> int {
        self.w.out@.len() as int
    }

    /// At most `n` units were stored since `old`, and none past a limit
    /// the output was within.
    spec fn grew(&self, old: &Self, n: int) -> bool {
        &&& self.w.limit == old.w.limit
        &&& old.len() <= self.len() <= old.len() + n
        &&& (old.w.limit matches Some(l) ==> old.len() <= l ==> self.len() <= l)
    }

    /// `convert_glob_write`.
    fn put(&mut self, unit: u32) -> (r: Result<(), ConvertError>)
        ensures
            final(self).grew(old(self), 1),
    {
        if !self.w.fits(1) {
            self.overflow = true;
            return Ok(());
        }
        if crate::budget::reserve_one(self.w.out).is_err() {
            return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
        }
        crate::budget::push_within(self.w.out, unit);
        Ok(())
    }

    /// `convert_glob_write_str`, staging `text` as upstream does.
    fn ascii(&mut self, text: &[u8]) -> (r: Result<(), ConvertError>)
        ensures
            final(self).grew(old(self), text@.len() as int),
    {
        if let Some(&b) = text.get(2) {
            self.stale = u32::from(b);
        }
        // Each byte in turn (a `text.iter().try_for_each(..)`).
        let mut k = 0;
        while k < text.len()
            invariant
                k <= text@.len(),
                self.grew(old(self), k as int),
            decreases text@.len() - k,
        {
            self.put(u32::from(text[k]))?;
            k += 1;
        }
        Ok(())
    }

    /// Copies pattern units.
    fn units(&mut self, units: &[u32]) -> (r: Result<(), ConvertError>)
        ensures
            final(self).grew(old(self), units@.len() as int),
    {
        // Each unit in turn (a `units.iter().try_for_each(..)`).
        let mut k = 0;
        while k < units.len()
            invariant
                k <= units@.len(),
                self.grew(old(self), k as int),
            decreases units@.len() - k,
        {
            self.put(units[k])?;
            k += 1;
        }
        Ok(())
    }
}

/// One glob conversion: the pattern, the options and the context's
/// characters.
#[derive(Debug)]
struct Glob<'p, 'w, 'a> {
    pattern: &'p [u32],
    utf: bool,
    width: Width,
    separator: u32,
    escape: u32,
    with_escape: bool,
    no_wildsep: bool,
    out: Out<'w, 'a>,
}

impl Glob<'_, '_, '_> {
    /// The settings and pattern are those of `old`: only the output
    /// changes.
    spec fn keeps(&self, old: &Self) -> bool {
        &&& self.pattern == old.pattern
        &&& self.utf == old.utf
        &&& self.width == old.width
        &&& self.separator == old.separator
        &&& self.escape == old.escape
        &&& self.with_escape == old.with_escape
        &&& self.no_wildsep == old.no_wildsep
    }

    /// The unit at `i`, or 0 past the end (only read where upstream knows
    /// it is inside the pattern).
    fn at(&self, i: usize) -> (r: u32)
        ensures
            r == if i < self.pattern@.len() { self.pattern@[i as int] } else { 0 },
    {
        self.pattern.get(i).copied().unwrap_or(0)
    }

    /// `convert_glob_print_separator`.
    fn separator(&mut self) -> (r: Result<(), ConvertError>)
        ensures
            final(self).keeps(old(self)),
            final(self).out.grew(&old(self).out, 2),
    {
        if self.with_escape {
            self.out.put(ch(b'\\'))?;
        }
        self.out.put(self.separator)
    }

    /// `convert_glob_print_wildcard`: `[^S]`.
    fn wildcard(&mut self) -> (r: Result<(), ConvertError>)
        ensures
            final(self).keeps(old(self)),
            final(self).out.grew(&old(self).out, 5),
    {
        self.out.ascii(b"[^")?;
        self.separator()?;
        self.out.put(ch(b']'))
    }

    /// `?`, or one unit of `*`: `[^S]`, or `.` without wild separators.
    fn any(&mut self) -> (r: Result<(), ConvertError>)
        ensures
            final(self).keeps(old(self)),
            final(self).out.grew(&old(self).out, 5),
    {
        if self.no_wildsep {
            self.out.put(ch(b'.'))
        } else {
            self.wildcard()
        }
    }

    /// `GETCHARINCTEST`: the character at `i < len` and its length in
    /// units, cut at the end of the pattern (missing units read as 0).
    fn char_at(&self, i: usize) -> (r: (u32, usize))
        requires
            i < self.pattern.len(),
        ensures
            1 <= r.1 <= self.pattern@.len() - i,
    {
        let c = self.at(i);
        let left = self.pattern.len().saturating_sub(i);
        let (extra, bits) = match self.width {
            _ if !self.utf => (0, 0),
            Width::W8 if c >= 0xc0 => {
                // Upstream's GETUTF8INC: the lead byte's bits, then six
                // bits from each following byte.
                match c {
                    0xc0..=0xdf => (1, c & 0x1f),
                    0xe0..=0xef => (2, c & 0x0f),
                    0xf0..=0xf7 => (3, c & 0x07),
                    0xf8..=0xfb => (4, c & 0x03),
                    _ => (5, c & 0x01),
                }
            }
            Width::W16 if c & 0xfc00 == 0xd800 => {
                let lo = self.at(i + 1) & 0x3ff;
                let ghost v: u32 = if i + 1 < self.pattern@.len() {
                    self.pattern@[i + 1]
                } else {
                    0
                };
                assert(((c & 0x3ff) << 10) | (v & 0x3ff) <= 0xfffff) by (bit_vector);
                let cp = (((c & 0x3ff) << 10) | lo) + 0x1_0000;
                return (cp, super::cut_len(2, left));
            }
            _ => (0, 0),
        };
        if extra == 0 {
            return (c, 1);
        }
        let mut cp = bits;
        super::units_len_bound(self.pattern);
        // Each following unit (a `for k in 1..=extra` loop).
        let mut k: usize = 1;
        while k <= extra
            invariant
                1 <= k <= extra + 1,
                extra <= 5,
                i < self.pattern@.len() <= isize::MAX / 4,
            decreases extra + 1 - k,
        {
            cp = (cp << 6) | (self.at(i + k) & 0x3f);
            k += 1;
        }
        (cp, super::cut_len(extra + 1, left))
    }

    /// `convert_glob_parse_class`: `i` is at the `:` after a `[`. A known
    /// `[:name:]` is copied and gives its class index and the offset after
    /// it; anything else is `None`, with nothing written.
    fn parse_class(&mut self, i: usize) -> (r: Result<Option<(usize, usize)>, ConvertError>)
        requires
            1 <= i < old(self).pattern.len(),
        ensures
            final(self).keeps(old(self)),
            r matches Ok(Some((_, next))) ==> i < next <= old(self).pattern.len(),
            final(self).out.grew(&old(self).out, old(self).pattern@.len() - i + 1),
            r matches Ok(Some((_, next))) ==> final(self).out.grew(&old(self).out, next - i + 1),
            r matches Ok(None) ==> final(self).out.grew(&old(self).out, 0),
    {
        let start = i + 1;
        let mut q = start;
        // The first unit after the name (a `break c` loop).
        let c;
        loop
            invariant
                start <= q <= self.pattern.len(),
                start == i + 1,
            decreases self.pattern@.len() - q,
        {
            let Some(&u) = self.pattern.get(q) else {
                return Ok(None);
            };
            q += 1;
            if !(ch(b'a')..=ch(b'z')).contains(&u) {
                c = u;
                break;
            }
        }
        if c != ch(b':') || self.pattern.get(q) != Some(&ch(b']')) {
            return Ok(None);
        }
        let name = self.pattern.get(start..q - 1).unwrap_or_default();
        // The first class named `name` (a `position` over `zip` and `all`).
        let mut found: Option<usize> = None;
        let mut k = 0;
        while k < POSIX_CLASSES.len()
            invariant_except_break
                found is None,
            invariant
                k <= 14,
            ensures
                found matches Some(x) ==> x < 14,
            decreases 14 - k,
        {
            let cls = POSIX_CLASSES[k];
            let mut same = cls.len() == name.len();
            let mut j = 0;
            while same && j < cls.len() && j < name.len()
                invariant
                    j <= cls@.len(),
                decreases cls@.len() - j,
            {
                same = ch(cls[j]) == name[j];
                j += 1;
            }
            if same {
                found = Some(k);
                break;
            }
            k += 1;
        }
        let Some(pos) = found else {
            return Ok(None);
        };
        // Copy `[:name:]`, from the `[` before `i` to the `]` at `q`.
        let class = self.pattern.get(i - 1..q + 1).unwrap_or_default();
        self.out.units(class)?;
        Ok(Some((pos + 1, q + 1)))
    }

    /// `convert_glob_parse_range`: `*from` is after the `[`; on success it
    /// moves past the `]`. Errors carry upstream's offset.
    #[verifier::spinoff_prover]
    fn parse_range(&mut self, from: &mut usize) -> (r: Result<(), ConvertError>)
        requires
            *old(from) <= old(self).pattern@.len(),
        ensures
            final(self).keeps(old(self)),
            r is Ok ==> *old(from) <= *final(from) <= old(self).pattern@.len(),
            // At most 4 units for the opening (charged to the `[` before
            // `*from`), then 21 for each unit scanned.
            final(self).out.grew(&old(self).out, 4 + 21 * (old(self).pattern@.len() - *old(from))),
            r is Ok ==> final(self).out.grew(&old(self).out, 4 + 21 * (*final(from) - *old(from))),
    {
        let n = self.pattern.len();
        let sep = self.separator;
        let esc = self.escape;
        let err = |code: i32, offset: usize| -> (r: Result<(), ConvertError>)
            ensures
                r == Err::<(), ConvertError>(ConvertError { code, offset }),
            { Err(ConvertError { code, offset }) };
        let mut p = *from;
        if p >= n {
            return err(codes::ERROR_MISSING_SQUARE_BRACKET, p);
        }

        let mut is_negative = false;
        let mut separator_seen = false;
        if self.at(p) == ch(b'!') || self.at(p) == ch(b'^') {
            p += 1;
            if p >= n {
                return err(codes::ERROR_MISSING_SQUARE_BRACKET, p);
            }
            is_negative = true;
            self.out.ascii(b"[^")?;
            if self.no_wildsep {
                // Upstream writes three units of its fragment buffer here
                // but stages only two, so the third is left from the last
                // longer fragment: `[!a]` at the start is `[^sa]` (from
                // `(?s)`). The quirk is kept (design 4.5).
                self.out.put(self.out.stale)?;
            } else {
                // Upstream stages `[^`, then `\` and the separator (cast to
                // a byte) or the separator alone.
                self.out.stale = if self.with_escape {
                    ch(b'\\')
                } else {
                    sep & 0xff
                };
                self.separator()?;
            }
        } else {
            self.out.put(ch(b'['))?;
        }

        let mut has_prev_c = false;
        let mut prev_c = 0;
        if self.at(p) == ch(b']') {
            self.out.ascii(b"\\]")?;
            has_prev_c = true;
            prev_c = ch(b']');
            p += 1;
        }

        while p < n
            invariant
                forall|c: i32, o: usize| err.requires((c, o)),
                forall|c: i32, o: usize, r: Result<(), ConvertError>|
                    err.ensures((c, o), r) ==> r is Err,
                n == self.pattern@.len(),
                *old(from) <= p <= n,
                *from == *old(from),
                self.keeps(old(self)),
                self.out.grew(&old(self).out, 4 + 21 * (p - *old(from))),
            decreases n - p,
        {
            let mut char_start = p;
            let (mut c, len) = self.char_at(p);
            p += len;

            if c == ch(b']') {
                self.out.put(c)?;
                if !is_negative && !self.no_wildsep && separator_seen {
                    self.out.ascii(b"(?<!")?;
                    self.separator()?;
                    self.out.put(ch(b')'))?;
                }
                *from = p;
                return Ok(());
            }

            if p >= n {
                break;
            }

            if c == ch(b'[') && self.at(p) == ch(b':') {
                if let Some((class_index, next)) = self.parse_class(p)? {
                    p = next;
                    has_prev_c = false;
                    prev_c = 0;
                    if !is_negative && char_in_class(class_index, sep) {
                        separator_seen = true;
                    }
                    continue;
                }
                // Not a class: a literal `[`, leaving `prev_c` as it was.
            } else if c == ch(b'-') && has_prev_c && self.at(p) != ch(b']') {
                self.out.put(ch(b'-'))?;
                char_start = p;
                let (c2, len) = self.char_at(p);
                c = c2;
                p += len;
                if p >= n {
                    break;
                }
                if esc != 0 && c == esc {
                    char_start = p;
                    let (c2, len) = self.char_at(p);
                    c = c2;
                    p += len;
                } else if c == ch(b'[') && self.at(p) == ch(b':') {
                    return err(codes::ERROR_CONVERT_SYNTAX, p);
                }
                if prev_c > c {
                    return err(codes::ERROR_CONVERT_SYNTAX, p);
                }
                if prev_c < sep && sep < c {
                    separator_seen = true;
                }
                has_prev_c = false;
                prev_c = 0;
            } else {
                if esc != 0 && c == esc {
                    char_start = p;
                    let (c2, len) = self.char_at(p);
                    c = c2;
                    p += len;
                    if p >= n {
                        break;
                    }
                }
                has_prev_c = true;
                prev_c = c;
            }

            if b"[]\\-".iter().any(|&b| c == ch(b)) {
                self.out.put(ch(b'\\'))?;
            }
            if c == sep {
                separator_seen = true;
            }
            let item = self.pattern.get(char_start..p).unwrap_or_default();
            self.out.units(item)?;
        }

        err(codes::ERROR_MISSING_SQUARE_BRACKET, p)
    }

    /// The main loop of `convert_glob`. `Ok` carries whether the glob ended
    /// in a wildcard that needs no `\z` and whether an atomic group is
    /// open.
    // The main loop has many paths, each with its own output bound.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    fn run(&mut self, no_starstar: bool) -> (r: Result<(bool, bool), ConvertError>)
        ensures
            final(self).keeps(old(self)),
            // `(?s)\A`, then at most 21 units for each unit of the pattern.
            final(self).out.grew(&old(self).out, 6 + 21 * old(self).pattern@.len() as int),
    {
        let n = self.pattern.len();
        let star = ch(b'*');
        let sep = self.separator;
        let esc = self.escape;
        let mut in_atomic = false;
        let mut after_starstar = false;

        self.out.ascii(b"(?s)")?;
        let mut is_start = true;
        if self.pattern.first() == Some(&star)
            && (self.no_wildsep || (!no_starstar && self.pattern.get(1) == Some(&star)))
        {
            is_start = false;
        }
        if is_start {
            self.out.ascii(b"\\A")?;
        }

        let mut i = 0;
        while i < n
            invariant
                n == self.pattern@.len(),
                i <= n,
                self.keeps(old(self)),
                self.out.grew(&old(self).out, 6 + 21 * i),
            decreases n - i,
        {
            let ghost head = i;
            let mut c = self.at(i);
            i += 1;

            if c == star {
                is_start = i == 1;
                if in_atomic {
                    self.out.put(ch(b')'))?;
                    in_atomic = false;
                }

                if !no_starstar && self.pattern.get(i) == Some(&star) {
                    let after_separator =
                        is_start || i.checked_sub(2).is_some_and(|j| self.at(j) == sep);
                    while self.pattern.get(i) == Some(&star)
                        invariant
                            head < i,
                            n == self.pattern@.len(),
                            i <= n,
                            self.keeps(old(self)),
                            self.out.grew(&old(self).out, 6 + 21 * head + 1),
                        decreases n - i,
                    {
                        i += 1;
                    }
                    if i >= n {
                        return Ok((true, in_atomic));
                    }
                    after_starstar = true;
                    if after_separator
                        && esc != 0
                        && self.at(i) == esc
                        && self.pattern.get(i + 1) == Some(&sep)
                    {
                        i += 1;
                    }
                    if is_start {
                        if self.at(i) != sep {
                            continue;
                        }
                        self.out.ascii(b"(?:\\A|")?;
                        self.separator()?;
                        self.out.put(ch(b')'))?;
                        i += 1;
                        continue;
                    }
                    self.out.ascii(b"(*COMMIT)")?;
                    if !after_separator || self.at(i) != sep {
                        self.out.ascii(b".*?")?;
                        continue;
                    }
                    self.out.ascii(b"(?:.*?")?;
                    self.separator()?;
                    self.out.ascii(b")??")?;
                    i += 1;
                    continue;
                }

                while self.pattern.get(i) == Some(&star)
                    invariant
                        head < i,
                        n == self.pattern@.len(),
                        i <= n,
                        self.keeps(old(self)),
                        self.out.grew(&old(self).out, 6 + 21 * head + 1),
                    decreases n - i,
                {
                    i += 1;
                }
                if self.no_wildsep {
                    if i >= n {
                        return Ok((true, in_atomic));
                    }
                    // Upstream checks the start after the end.
                    if is_start {
                        continue;
                    }
                }
                if !is_start {
                    if after_starstar {
                        self.out.ascii(b"(?>")?;
                        in_atomic = true;
                    } else {
                        self.out.ascii(b"(*COMMIT)")?;
                    }
                }
                self.any()?;
                self.out.ascii(if i >= n { b"*+" } else { b"*?" })?;
                continue;
            }

            if c == ch(b'?') {
                self.any()?;
                continue;
            }

            if c == ch(b'[') {
                self.parse_range(&mut i)?;
                continue;
            }

            if esc != 0 && c == esc {
                if i >= n {
                    return Err(ConvertError {
                        code: codes::ERROR_CONVERT_SYNTAX,
                        offset: i,
                    });
                }
                c = self.at(i);
                i += 1;
            }
            if is_escaped_literal(c) {
                self.out.put(ch(b'\\'))?;
            }
            self.out.put(c)?;
        }
        Ok((false, in_atomic))
    }
}

/// Converts the glob `pattern` into `w`, with `options` (the glob options
/// of the option word) and the context's separator and escape. Errors
/// carry upstream's code and offset.
pub(super) fn convert(
    pattern: &[u32],
    options: u32,
    utf: bool,
    width: Width,
    settings: &Settings,
    w: &mut Writer<'_>,
) -> (r: Result<(), ConvertError>)
{
    let separator = settings.glob_separator;
    let escape = settings.glob_escape;
    // Upstream supports only ASCII separators and escapes in UTF mode.
    if utf && (separator >= 128 || escape >= 128) {
        return Err(ConvertError::at_start(codes::ERROR_CONVERT_SYNTAX));
    }
    // Upstream clears PCRE2_CONVERT_GLOB before testing the glob options,
    // so each tests only its own bit.
    let glob_options = options & !GLOB;
    let mut glob = Glob {
        pattern,
        utf,
        width,
        separator,
        escape,
        with_escape: is_escaped_literal(separator),
        no_wildsep: glob_options & GLOB_NO_WILD_SEPARATOR != 0,
        out: Out {
            w,
            overflow: false,
            stale: 0,
        },
    };
    let ghost start = glob.out;
    let (no_slash_z, in_atomic) = glob.run(glob_options & GLOB_NO_STARSTAR != 0)?;
    if !no_slash_z {
        glob.out.ascii(b"\\z")?;
    }
    if in_atomic {
        glob.out.put(ch(b')'))?;
    }
    // The output is bounded by the pattern: `(?s)\A`, `\z` and a `)`, and
    // at most 21 units for each unit of the pattern, and never past a limit
    // it started within. (Asserted here, not stated as a postcondition:
    // Verus does not tie `w` back to the reborrow the `Glob` holds.)
    assert(glob.out.grew(&start, 9 + 21 * pattern@.len() as int));
    if glob.out.overflow {
        // Upstream finds the short buffer after scanning the whole
        // pattern, so the offset is its end.
        return Err(ConvertError {
            code: codes::ERROR_NOMEMORY,
            offset: pattern.len(),
        });
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escaped_literals_include_nul_as_strchr_finds_it() {
        assert!(is_escaped_literal(0));
        assert!(is_escaped_literal(ch(b'$')));
        assert!(!is_escaped_literal(ch(b'/')));
        assert!(!is_escaped_literal(0x100 + ch(b'$')));
        assert!(!is_escaped_literal(0xff));
    }

    #[test]
    fn classes_follow_the_default_tables() {
        let sep = [ch(b'/'), ch(b'\\'), ch(b'.')];
        // ascii, graph, print and punct hold every separator; the others
        // hold none.
        for (k, name) in POSIX_CLASSES.iter().enumerate() {
            let want = matches!(*name, b"ascii" | b"graph" | b"print" | b"punct");
            for &s in &sep {
                assert_eq!(char_in_class(k + 1, s), want, "{name:?} {s}");
            }
        }
        assert!(char_in_class(6, ch(b'\t')) && !char_in_class(6, ch(b'\n')));
        assert!(char_in_class(12, 0x0b));
        assert!(char_in_class(13, ch(b'_')) && !char_in_class(4, ch(b'_')));
        assert!(!char_in_class(5, 0x80) && !char_in_class(5, 0x141));
        assert!(!char_in_class(0, ch(b'a')) && !char_in_class(15, ch(b'a')));
    }
}
