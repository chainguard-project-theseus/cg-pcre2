//! The pieces the AST and IR dumps (their `Display` impls) are built
//! from: decimal and hexadecimal numbers, the character forms, and the
//! work stack of their tree walks with its termination measure.
//!
//! A dump is rendered into a `String` and written to the formatter in one
//! `write_str`, so the rendering is ordinary code that Verus checks.

use alloc::string::String;
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// The digit `d`, below 16, in lowercase hexadecimal.
fn digit(d: u64) -> char {
    match d {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        9 => '9',
        10 => 'a',
        11 => 'b',
        12 => 'c',
        13 => 'd',
        14 => 'e',
        _ => 'f',
    }
}

/// Appends `n` in base `base`, 10 or 16, most significant digit first: what
/// `{}` and `{:x}` print.
pub(crate) fn push_radix(out: &mut String, n: u64, base: u64)
    requires
        base == 10 || base == 16,
{
    // The largest power of `base` that is at most `n` (1 for 0).
    let mut p: u64 = 1;
    while p <= n / base
        invariant
            base == 10 || base == 16,
            1 <= p,
            p == 1 || p <= n,
        decreases n + 1 - p,
    {
        assert(p * base <= n && p * base > p) by (nonlinear_arith)
            requires
                p <= n / base,
                base >= 2,
                1 <= p,
        ;
        p *= base;
    }
    loop
        invariant
            base == 10 || base == 16,
            1 <= p,
        decreases p,
    {
        out.push(digit(n / p % base));
        if p < base {
            break;
        }
        p /= base;
    }
}

/// Appends `n` as `{}` prints it.
pub(crate) fn push_dec(out: &mut String, n: u64) {
    push_radix(out, n, 10);
}

/// Appends `n` as `{:#x}` prints it.
pub(crate) fn push_hex_prefixed(out: &mut String, n: u32) {
    out.push_str("0x");
    push_radix(out, n as u64, 16);
}

/// Appends `n` as `{:+}` prints it: a sign, then the magnitude.
// The casts are of a non-negative value.
#[allow(clippy::cast_sign_loss)]
pub(crate) fn push_signed(out: &mut String, n: i32) {
    if n < 0 {
        out.push('-');
        push_dec(out, (0 - n as i64) as u64);
    } else {
        out.push('+');
        push_dec(out, n as u64);
    }
}

/// Appends `\x{..}`: `c` in lowercase hexadecimal.
fn push_escaped(out: &mut String, c: u32) {
    out.push_str("\\x{");
    push_radix(out, c as u64, 16);
    out.push('}');
}

/// Appends the character `c`, an ASCII one.
fn push_ascii(out: &mut String, c: u32)
    requires
        c < 0x80,
{
    if let Some(ch) = char::from_u32(c) {
        out.push(ch);
    }
}

/// Appends a character as the dumps print it: `'c'` for printable ASCII
/// other than `'` and `\`, else `\x{..}`.
pub(crate) fn push_char(out: &mut String, c: u32) {
    match c {
        0x21..=0x7e if c != 0x27 && c != 0x5c => {
            out.push('\'');
            push_ascii(out, c);
            out.push('\'');
        },
        _ => push_escaped(out, c),
    }
}

/// Appends each of `chars` in [`push_char`]'s form.
pub(crate) fn push_chars(out: &mut String, chars: &[u32]) {
    let mut i: usize = 0;
    while i < chars.len()
        decreases chars@.len() - i,
    {
        push_char(out, chars[i]);
        i += 1;
    }
}

/// Appends `b` as `{}` prints it.
pub(crate) fn push_bool(out: &mut String, b: bool) {
    out.push_str(if b { "true" } else { "false" });
}

/// Appends a code unit of a name: printable ASCII as itself, anything else
/// as `\x{..}`.
pub(crate) fn push_unit(out: &mut String, u: u32) {
    match u {
        0x21..=0x7e => push_ascii(out, u),
        _ => push_escaped(out, u),
    }
}

/// An item of a dump's work stack.
pub(crate) enum Work {
    /// A node to print, by index; one past the arena prints as
    /// `<bad node N>`.
    Node(usize),
    /// A child that breaks the arena's order (its index is not below its
    /// parent's), printed as `<bad node N>`.
    Bad(usize),
    /// Text, printed as it is.
    Text(&'static str),
}

// ---- The termination measure ----
//
// `ch(i)` is the indices of node `i`'s children, in the order the walk
// pushes them, and `n` the arena's length. A node in the arena weighs 2
// (its head and its closing text) plus 1 for each child's space and the
// weight of each child below it; a child not below its parent is pushed
// as `Bad`, which weighs 1, as do text and an index past the arena.
// Popping a node and pushing its closing text and children lowers the
// stack's weight by one, so the walk ends.

/// The weight of the first `k` children of node `i`, with their spaces.
pub(crate) open spec fn kids_weight(ch: spec_fn(int) -> Seq<int>, i: int, k: int) -> nat
    decreases i, k,
{
    if i < 0 || k <= 0 || k > ch(i).len() {
        0
    } else {
        kids_weight(ch, i, k - 1) + 1 + (if 0 <= ch(i)[k - 1] < i {
            2 + kids_weight(ch, ch(i)[k - 1], ch(ch(i)[k - 1]).len() as int)
        } else {
            1
        })
    }
}

/// The weight of node `i` of an arena of `n` nodes.
pub(crate) open spec fn node_weight(ch: spec_fn(int) -> Seq<int>, n: int, i: int) -> nat {
    if 0 <= i < n {
        2 + kids_weight(ch, i, ch(i).len() as int)
    } else {
        1
    }
}

/// The weight of one item of the stack.
pub(crate) open spec fn work_weight(ch: spec_fn(int) -> Seq<int>, n: int, w: Work) -> nat {
    match w {
        Work::Node(i) => node_weight(ch, n, i as int),
        Work::Bad(_) => 1,
        Work::Text(_) => 1,
    }
}

/// The weight of the stack: the sum of its items' weights.
pub(crate) open spec fn stack_weight(ch: spec_fn(int) -> Seq<int>, n: int, s: Seq<Work>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        stack_weight(ch, n, s.drop_last()) + work_weight(ch, n, s.last())
    }
}

/// Pushing an item adds its weight.
pub(crate) proof fn lemma_push(ch: spec_fn(int) -> Seq<int>, n: int, s: Seq<Work>, w: Work)
    ensures
        stack_weight(ch, n, s.push(w)) == stack_weight(ch, n, s) + work_weight(ch, n, w),
{
    assert(s.push(w).drop_last() =~= s);
}

/// Pushes `Text(")")`, a node's closing text.
pub(crate) fn push_close(
    stack: &mut Vec<Work>,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
)
    ensures
        stack_weight(ch, n, final(stack)@) == stack_weight(ch, n, old(stack)@) + 1,
{
    proof {
        lemma_push(ch, n, stack@, Work::Text(")"));
    }
    stack.push(Work::Text(")"));
}

/// Pushes child `c` of node `parent` and the space before it: the child
/// as `Node` if it is below its parent, else as `Bad`. The stack gains
/// child `k`'s share of [`kids_weight`] when `c` is `ch(parent)[k]`.
pub(crate) fn push_kid(
    stack: &mut Vec<Work>,
    c: usize,
    parent: usize,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
    Ghost(k): Ghost<int>,
)
    requires
        parent < n,
        0 <= k < ch(parent as int).len(),
        ch(parent as int)[k] == c,
    ensures
        stack_weight(ch, n, final(stack)@) + kids_weight(ch, parent as int, k) == stack_weight(
            ch,
            n,
            old(stack)@,
        ) + kids_weight(ch, parent as int, k + 1),
{
    let w = if c < parent {
        Work::Node(c)
    } else {
        Work::Bad(c)
    };
    proof {
        lemma_push(ch, n, stack@, w);
        lemma_push(ch, n, stack@.push(w), Work::Text(" "));
    }
    stack.push(w);
    stack.push(Work::Text(" "));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;

    #[test]
    fn numbers_print_as_format_does() {
        let mut values: Vec<u64> = (0..300).collect();
        for shift in 0..64 {
            let p = 1u64 << shift;
            values.extend([p - 1, p, p + 1]);
        }
        let mut p = 1u64;
        while let Some(q) = p.checked_mul(10) {
            values.extend([p - 1, p, p + 1, q - 1]);
            p = q;
        }
        values.extend([u64::from(u32::MAX), u64::MAX - 1, u64::MAX]);
        for v in values {
            let mut s = String::new();
            push_dec(&mut s, v);
            assert_eq!(s, format!("{v}"));
            let mut s = String::new();
            push_radix(&mut s, v, 16);
            assert_eq!(s, format!("{v:x}"));
            if let Ok(w) = u32::try_from(v) {
                let mut s = String::new();
                push_hex_prefixed(&mut s, w);
                assert_eq!(s, format!("{w:#x}"));
            }
        }
        for v in [i32::MIN, i32::MIN + 1, -10, -1, 0, 1, 9, 10, i32::MAX] {
            let mut s = String::new();
            push_signed(&mut s, v);
            assert_eq!(s, format!("{v:+}"));
        }
        for b in [false, true] {
            let mut s = String::new();
            push_bool(&mut s, b);
            assert_eq!(s, format!("{b}"));
        }
    }

    #[test]
    fn characters_print_as_format_does() {
        for c in (0..0x200).chain([0xffff, 0x10ffff, 0x11_0000, u32::MAX]) {
            let want = match u8::try_from(c) {
                Ok(b @ 0x21..=0x7e) if b != b'\'' && b != b'\\' => format!("'{}'", char::from(b)),
                _ => format!("\\x{{{c:x}}}"),
            };
            let mut s = String::new();
            push_char(&mut s, c);
            assert_eq!(s, want);
            let want = match u8::try_from(c) {
                Ok(b @ 0x21..=0x7e) => format!("{}", char::from(b)),
                _ => format!("\\x{{{c:x}}}"),
            };
            let mut s = String::new();
            push_unit(&mut s, c);
            assert_eq!(s, want);
        }
    }
}
