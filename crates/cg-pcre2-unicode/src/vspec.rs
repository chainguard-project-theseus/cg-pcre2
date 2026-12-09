//! Specifications of `core` functions that vstd does not specify and the
//! verified code of every cg-pcre2 crate calls (verus/README.md, "What counts
//! as verified"). This is the lowest crate, and Verus exports these
//! contracts to the crates that depend on it, so they live here once. Each
//! contract is assumed, not checked: it restates what the `core`
//! documentation promises, and is only as good as that reading. Each is a
//! row of SEAMS.md's core-library table, under the id its comment names.
//! Verus rejects a second contract for the same function, so check this
//! file before adding one. Each `verus!` block is headed by its seam ids and
//! the proofs that need it.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{is_scalar, valid_utf8};

verus! {

/// S1. `char::from_u32`: "Converts a `u32` to a `char`. ... returns
/// `None` if the input is not a valid value for a `char`", the valid values
/// being the Unicode scalar values (0 to 0x10FFFF, without the surrogates
/// 0xD800 to 0xDFFF).
pub assume_specification[ char::from_u32 ](i: u32) -> (r: Option<char>)
    ensures
        r is Some <==> is_scalar(i),
        r matches Some(c) ==> c as u32 == i,
;

/// S2. `<char as From<u8>>::from`: "Maps a byte in 0x00..=0xFF to a
/// `char` whose code point has the same value, in U+0000..=U+00FF."
pub assume_specification[ <char as core::convert::From<u8>>::from ](b: u8) -> (r: char)
    ensures
        r as u32 == b as u32,
;

} // verus!

// S4: the Unicode lookups' table reads (U1), and every later proof over an
// `Option` of a table entry. vstd states S3 (`Option::copied`) and S5
// (`<[T]>::contains`) itself.

verus! {

/// S4. `Option::is_some_and`: "Returns `true` if the option is a `Some`
/// and the value inside of it matches a predicate."
pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](o: Option<T>, f: F) -> (r: bool)
    requires
        o is Some ==> f.requires((o.unwrap(),)),
    ensures
        o is None ==> !r,
        o is Some ==> f.ensures((o.unwrap(),), r),
;

} // verus!

// S6: refilling a buffer in place, the match budget's `refill` (T2) and
// the lowering's bookkeeping (PA6). The one contract for `fill`.

verus! {

/// Whether `<[T]>::fill` leaves every element equal to the value. It does
/// not for every `Copy` type: core fills by copying only the types it marks
/// as trivially cloneable, and fills any other type through
/// `Clone::clone_from` (a `Copy` type with a hand-written `Clone` gets
/// `clone()`'s results). So this holds only where an axiom below says so,
/// one per type a proof needs.
pub uninterp spec fn fill_copies<T>() -> bool;

/// S6. `fill` on a `[usize]` leaves every element equal to the value
/// (rustc 1.98.1: `[0usize; 4].fill(7)` gives `[7, 7, 7, 7]`).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
pub proof fn axiom_fill_copies_usize()
    ensures
        fill_copies::<usize>(),
{
}

/// S6. `fill` on a `[Option<usize>]` leaves every element equal to the
/// value (`Option<usize>` is `Copy` with core's derived `Clone`).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
pub proof fn axiom_fill_copies_option_usize()
    ensures
        fill_copies::<Option<usize>>(),
{
}

/// S6. `<[T]>::fill`: "Fills `self` with elements by cloning `value`."
/// The length is kept; the elements are the value only for a type that
/// is filled by copying (`fill_copies`, given per type).
pub assume_specification<T: Clone>[ <[T]>::fill ](s: &mut [T], value: T)
    ensures
        final(s)@.len() == old(s)@.len(),
        fill_copies::<T>() ==> forall|i: int|
            0 <= i < final(s)@.len() ==> #[trigger] final(s)@[i] == value,
;

} // verus!

// S-cc5, S-cc6, S-cc7: the C ABI's null tests and the capacity-checked
// writer over a caller's buffer (T7, CC3), which every entry point uses.

verus! {

/// S-cc5. `<*mut T>::is_null`: "Returns `true` if the pointer is null",
/// its address is 0 (for a wide pointer, only the data pointer counts).
pub assume_specification<T: core::marker::PointeeSized>[ <*mut T>::is_null ](p: *mut T) -> (r: bool)
    ensures
        r == (p@.addr == 0),
;

/// S-cc5. `<*const T>::is_null`, as for `*mut T`.
pub assume_specification<T: core::marker::PointeeSized>[ <*const T>::is_null ](p: *const T) -> (r: bool)
    ensures
        r == (p@.addr == 0),
;

/// S-cc6. `isize::unsigned_abs`: "Computes the absolute value of `self`
/// without any wrapping or panicking."
pub assume_specification[ isize::unsigned_abs ](x: isize) -> (r: usize)
    ensures
        r == (if x < 0 { -x } else { x as int }),
;

/// S-cc7. `Result::unwrap_or`: "Returns the contained `Ok` value or a
/// provided default."
pub assume_specification<T, E>[ Result::<T, E>::unwrap_or ](r: Result<T, E>, default: T) -> (v: T)
    ensures
        v == match r {
            Ok(x) => x,
            Err(_) => default,
        },
;

} // verus!

// S-cc12: the object protocol's pointers (T6): C's `void`, and the cast
// and alignment test that turn a caller's pointer into an object's.

verus! {

/// S-cc12. `core::ffi::c_void`, the C ABI's `void`: an opaque type
/// verified code only passes pointers to.
// Public, so that Verus exports it to the crates above; ordinary builds
// never construct it. ExUtf8Error and ExTryFromSliceError take the same form.
#[allow(dead_code, missing_debug_implementations, unreachable_pub)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCVoid(core::ffi::c_void);

/// S-cc12. `<*mut T>::cast`: "Casts to a pointer of another type", keeping
/// the address and provenance.
pub assume_specification<T: core::marker::PointeeSized, U>[ <*mut T>::cast::<U> ](p: *mut T) -> (r: *mut U)
    ensures
        r == vstd::raw_ptr::ptr_mut_from_data::<U>(
            vstd::raw_ptr::PtrData::<U> { addr: p@.addr, provenance: p@.provenance, metadata: () },
        ),
;

/// S-cc12. `<*mut T>::is_aligned`: "Returns whether the pointer is properly
/// aligned for `T`."
pub assume_specification<T>[ <*mut T>::is_aligned ](p: *mut T) -> (r: bool)
    ensures
        r == (p@.addr as int % vstd::layout::align_of::<T>() as int == 0),
;

} // verus!

// S-ce4: the substring entry points (CE2, CE4) and serialization (T8):
// signed lengths, defaults on an error, and the end-of-list pointer.

verus! {

/// S-ce4. `i32::unsigned_abs`, as for `isize` (S-cc6).
pub assume_specification[ i32::unsigned_abs ](x: i32) -> (r: u32)
    ensures
        r == (if x < 0 { -x } else { x as int }),
;

/// S-ce4. `Result::map_or`: "Returns the provided default (if `Err`), or
/// applies a function to the contained value (if `Ok`)."
pub assume_specification<T, E, U, F: FnOnce(T) -> U>[ Result::<T, E>::map_or ](r: Result<T, E>, default: U, f: F) -> (u: U)
    requires
        r matches Ok(t) ==> f.requires((t,)),
    ensures
        r is Err ==> u == default,
        r matches Ok(t) ==> f.ensures((t,), u),
;

/// S-ce4. `<*mut T>::wrapping_add`: an address offset that may leave the
/// allocation (nothing is stated; a pointer it gives is not dereferenced
/// without a permission).
pub assume_specification<T>[ <*mut T>::wrapping_add ](p: *mut T, count: usize) -> *mut T;

} // verus!

// S-ap1: slice addresses handed to C or compared (CR5, CF3).

verus! {

/// S-ap1. `<[T]>::as_ptr`: "Returns a raw pointer to the slice's buffer."
/// Nothing is stated: the address goes to C or is only compared, and
/// verified code does not read through it.
pub assume_specification<T>[ <[T]>::as_ptr ](s: &[T]) -> *const T;

} // verus!

// S-bb1: the driver's shipped `\b` switch, kept opaque to the optimizer
// (DR1).

verus! {

/// S-bb1. `core::hint::black_box`: "An identity function that hints to
/// the compiler to be maximally pessimistic about what `black_box` could
/// do." It returns its argument.
pub assume_specification<T>[ core::hint::black_box::<T> ](dummy: T) -> (r: T)
    ensures
        r == dummy,
;

} // verus!

// S-fc1: the fence that hands a fast-tier pattern's JIT mapper to its
// full compile (`vm::bt::hand_on`, `Regex::jit_compile`; CT1).

verus! {

/// S-fc1. `core::sync::atomic::fence`: "An atomic fence. Fences create
/// synchronization between themselves and atomic operations or fences in
/// other threads." It returns nothing; "Panics if `order` is `Relaxed`",
/// stated as vstd states the atomics' panics.
pub assume_specification[ core::sync::atomic::fence ](order: core::sync::atomic::Ordering)
    requires
        order != core::sync::atomic::Ordering::Relaxed,
    no_unwind;

} // verus!

// S-vu1, S-vu2: UTF-8 validation's fast path through `core::str` (T1c).

verus! {

/// S-vu2. `core::str::Utf8Error`, opaque; its one fact is
/// `utf8_valid_up_to`.
#[allow(dead_code, missing_debug_implementations, unreachable_pub)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(core::str::Utf8Error);

/// The `valid_up_to` of a `core::str::Utf8Error`: what
/// `Utf8Error::valid_up_to` returns, and which `from_utf8`'s contract says
/// is the length of the longest valid prefix.
#[allow(unreachable_pub)]
pub uninterp spec fn utf8_valid_up_to(e: core::str::Utf8Error) -> usize;

/// S-vu2. `Utf8Error::valid_up_to`: "Returns the index in the given string
/// up to which valid UTF-8 was verified."
pub assume_specification[ core::str::Utf8Error::valid_up_to ](e: &core::str::Utf8Error) -> (r: usize)
    ensures
        r == utf8_valid_up_to(*e),
;

/// S-vu1. `core::str::from_utf8`: "Returns `Err` if the slice is not
/// UTF-8", and the error's `valid_up_to` "is the maximum index such that
/// `from_utf8(&input[..index])` would return `Ok(_)`". UTF-8 is RFC 3629's
/// (vstd's `valid_utf8`).
pub assume_specification[ core::str::from_utf8 ](v: &[u8]) -> (r: Result<&str, core::str::Utf8Error>)
    ensures
        r is Ok <==> valid_utf8(v@),
        r matches Err(e) ==> {
            &&& utf8_valid_up_to(e) <= v@.len()
            &&& valid_utf8(v@.subrange(0, utf8_valid_up_to(e) as int))
            &&& forall|j: int|
                utf8_valid_up_to(e) < j <= v@.len() ==> !valid_utf8(#[trigger] v@.subrange(0, j))
        },
;

} // verus!

// S-vu11, S-vu12: the shift DFA's word-at-a-time ASCII skip (#351, T1c).

verus! {

/// S-vu11. `<[T]>::as_chunks`: "Splits the slice into a slice of
/// `N`-element arrays, starting at the beginning of the slice, and a
/// remainder slice with length strictly less than `N`." It panics when `N`
/// is 0 (rustc 1.98.1: "chunk size must be non-zero").
pub assume_specification<T, const N: usize>[ <[T]>::as_chunks::<N> ](s: &[T]) -> (r: (&[[T; N]], &[T]))
    requires
        N > 0,
    ensures
        r.0@.len() == (s@.len() as int) / (N as int),
        r.0@.len() * N + r.1@.len() == s@.len(),
        forall|i: int, j: int|
            0 <= i < r.0@.len() && 0 <= j < N ==> #[trigger] r.0@[i]@[j] == s@[i * N + j],
        forall|j: int| 0 <= j < r.1@.len() ==> #[trigger] r.1@[j] == s@[r.0@.len() * N + j],
;

/// S-vu12. `<[u8]>::is_ascii`: "Checks if all bytes in this slice are
/// within the ASCII range."
pub assume_specification[ <[u8]>::is_ascii ](s: &[u8]) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < s@.len() ==> #[trigger] s@[j] < 0x80,
;

} // verus!

// S-vu3, S-vu4: the width-generic `CodeUnit` contracts (T1d).

verus! {

/// S-vu3. `bool::then_some`: "Returns `Some(t)` if the `bool` is `true`,
/// or `None` otherwise."
pub assume_specification<T>[ bool::then_some ](b: bool, t: T) -> (r: Option<T>)
    ensures
        r == if b {
            Some(t)
        } else {
            None
        },
;

/// S-vu4. `<u32 as From<char>>::from`: "Converts a `char` into a `u32`",
/// its code point.
pub assume_specification[ <u32 as core::convert::From<char>>::from ](c: char) -> (r: u32)
    ensures
        r == c as u32,
;

} // verus!

// S-vu7: ASCII classes and case on a byte, for the character tables (TS1)
// and the parser (PA1-PA4). The tables-serialize line numbered these
// S-ts1 to S-ts6, S-ts11 and S-ts12; they are this one seam.

verus! {

/// S-vu7. `u8::is_ascii_lowercase`: "Checks if the value is an ASCII
/// lowercase character: U+0061 'a' ..= U+007A 'z'."
pub assume_specification[ u8::is_ascii_lowercase ](b: &u8) -> (r: bool)
    ensures
        r <==> 0x61 <= *b <= 0x7a,
;

/// S-vu7. `u8::is_ascii_uppercase`: "U+0041 'A' ..= U+005A 'Z'."
pub assume_specification[ u8::is_ascii_uppercase ](b: &u8) -> (r: bool)
    ensures
        r <==> 0x41 <= *b <= 0x5a,
;

/// S-vu7. `u8::is_ascii_alphabetic`: "U+0041 'A' ..= U+005A 'Z', or U+0061
/// 'a' ..= U+007A 'z'."
pub assume_specification[ u8::is_ascii_alphabetic ](b: &u8) -> (r: bool)
    ensures
        r <==> (0x41 <= *b <= 0x5a || 0x61 <= *b <= 0x7a),
;

/// S-vu7. `u8::is_ascii_digit`: "U+0030 '0' ..= U+0039 '9'."
pub assume_specification[ u8::is_ascii_digit ](b: &u8) -> (r: bool)
    ensures
        r <==> 0x30 <= *b <= 0x39,
;

/// S-vu7. `u8::is_ascii_alphanumeric`: "U+0041 'A' ..= U+005A 'Z', U+0061
/// 'a' ..= U+007A 'z', or U+0030 '0' ..= U+0039 '9'."
pub assume_specification[ u8::is_ascii_alphanumeric ](b: &u8) -> (r: bool)
    ensures
        r <==> (0x41 <= *b <= 0x5a || 0x61 <= *b <= 0x7a || 0x30 <= *b <= 0x39),
;

/// S-vu7. `u8::is_ascii_hexdigit`: "U+0030 '0' ..= U+0039 '9', U+0041 'A'
/// ..= U+0046 'F', or U+0061 'a' ..= U+0066 'f'."
pub assume_specification[ u8::is_ascii_hexdigit ](b: &u8) -> (r: bool)
    ensures
        r <==> (0x30 <= *b <= 0x39 || 0x41 <= *b <= 0x46 || 0x61 <= *b <= 0x66),
;

/// S-vu7. `u8::to_ascii_uppercase`: "ASCII letters 'a' to 'z' are mapped
/// to 'A' to 'Z', but non-ASCII letters are unchanged."
pub assume_specification[ u8::to_ascii_uppercase ](b: &u8) -> (r: u8)
    ensures
        r == if 0x61 <= *b <= 0x7a {
            (*b - 0x20) as u8
        } else {
            *b
        },
;

/// S-vu7. `u8::to_ascii_lowercase`: "ASCII letters 'A' to 'Z' are mapped
/// to 'a' to 'z', but non-ASCII letters are unchanged."
pub assume_specification[ u8::to_ascii_lowercase ](b: &u8) -> (r: u8)
    ensures
        r == if 0x41 <= *b <= 0x5a {
            (*b + 0x20) as u8
        } else {
            *b
        },
;

} // verus!

// S-vu8: the error-message lookup's negative codes (T1f).

verus! {

/// S-vu8. `i32::checked_neg`: "Checked negation. Computes `-self`,
/// returning `None` if `self == MIN`."
pub assume_specification[ i32::checked_neg ](x: i32) -> (r: Option<i32>)
    ensures
        r == if x == i32::MIN {
            None
        } else {
            Some(-x as i32)
        },
;

} // verus!

// S-ts7 to S-ts17: the character tables, maketables and the option words
// (TS1, TS2), and serialization's fixed-size reads (T8).

verus! {

/// S-ts7. `u8::is_ascii_control`: "U+0000 NUL ..= U+001F UNIT SEPARATOR,
/// or U+007F DELETE."
pub assume_specification[ u8::is_ascii_control ](c: &u8) -> (r: bool)
    ensures
        r <==> (*c <= 0x1f || *c == 0x7f),
;

/// S-ts8. `u8::is_ascii_graphic`: "U+0021 '!' ..= U+007E '~'."
pub assume_specification[ u8::is_ascii_graphic ](c: &u8) -> (r: bool)
    ensures
        r <==> 0x21 <= *c <= 0x7e,
;

/// S-ts9. `u8::is_ascii_punctuation`: "U+0021 ..= U+002F, U+003A ..=
/// U+0040, U+005B ..= U+0060, or U+007B ..= U+007E."
pub assume_specification[ u8::is_ascii_punctuation ](c: &u8) -> (r: bool)
    ensures
        r <==> (0x21 <= *c <= 0x2f || 0x3a <= *c <= 0x40 || 0x5b <= *c <= 0x60 || 0x7b <= *c
            <= 0x7e),
;

/// S-ts10. `u8::is_ascii`: "Checks if the value is within the ASCII
/// range."
pub assume_specification[ u8::is_ascii ](c: &u8) -> (r: bool)
    ensures
        r <==> *c <= 0x7f,
;

/// S-ts14. `core::array::TryFromSliceError`, the error of the
/// slice-to-array conversions below.
#[allow(dead_code, missing_debug_implementations, unreachable_pub)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTryFromSliceError(core::array::TryFromSliceError);

/// S-ts15. `<&[T; N] as TryFrom<&[T]>>::try_from`: "Gets a reference to an
/// array from a slice; fails if the slice's length is not N."
pub assume_specification<'a, T, const N: usize>[ <&'a [T; N] as core::convert::TryFrom<
    &'a [T],
>>::try_from ](s: &'a [T]) -> (r: Result<&'a [T; N], core::array::TryFromSliceError>)
    ensures
        r is Ok <==> s@.len() == N,
        r matches Ok(a) ==> a@ == s@,
;

/// S-ts16. `<[T; N] as TryFrom<&[T]>>::try_from`: "Tries to create an
/// array `[T; N]` by copying from a slice `&[T]`. Succeeds if
/// `slice.len() == N`."
pub assume_specification<'a, T: Copy, const N: usize>[ <[T; N] as core::convert::TryFrom<
    &'a [T],
>>::try_from ](s: &[T]) -> (r: Result<[T; N], core::array::TryFromSliceError>)
    ensures
        r is Ok <==> s@.len() == N,
        r matches Ok(a) ==> a@ == s@,
;

/// S-ts17. `Formatter::write_str`: "Writes some data to the underlying
/// buffer contained within this formatter." Only totality is relied on.
pub assume_specification<'a>[ core::fmt::Formatter::<'a>::write_str ](
    f: &mut core::fmt::Formatter<'a>,
    s: &str,
) -> core::fmt::Result
;

} // verus!

// S-ts34: serialization's error paths and its header fields (T8), and the
// parser's offsets (PA). The `i32` conversion they use, S-ts36 (the parse
// line's S-pa13), is vstd's.

verus! {

/// S-ts34. `Result::or_else`: "Calls `op` if the result is `Err`,
/// otherwise returns the `Ok` value of `self`."
pub assume_specification<T, E, F, O: FnOnce(E) -> Result<T, F>>[ Result::<T, E>::or_else ](
    r: Result<T, E>,
    op: O,
) -> (res: Result<T, F>)
    requires
        r matches Err(e) ==> op.requires((e,)),
    ensures
        r matches Ok(t) ==> res == Ok::<T, F>(t),
        r matches Err(e) ==> op.ensures((e,), res),
;

} // verus!

// S-ts37, S-ts42: pattern conversion (TS3).

verus! {

/// S-ts37. `Result::is_ok_and`: "Returns `true` if the result is `Ok` and
/// the value inside of it matches a predicate."
pub assume_specification<T, E, F: FnOnce(T) -> bool>[ Result::<T, E>::is_ok_and ](
    r: Result<T, E>,
    f: F,
) -> (res: bool)
    requires
        r matches Ok(t) ==> f.requires((t,)),
    ensures
        r is Err ==> !res,
        r matches Ok(t) ==> f.ensures((t,), res),
;

/// S-ts42. `<&[T] as Default>::default`: "Creates an empty slice."
pub assume_specification<'a, T>[ <&'a [T] as core::default::Default>::default ]() -> (r: &'a [T])
    ensures
        r@.len() == 0,
;

} // verus!

// S-pa2, S-pa3, S-pa4, S-pa6, S-pa7: the parser's frames, digits and
// offsets (PA1-PA4), and the study's helpers (AD4).

verus! {

/// S-pa2. `core::mem::take`: "Replaces `dest` with the default value of
/// `T`, returning the previous `dest` value."
pub assume_specification<T: Default>[ core::mem::take::<T> ](dest: &mut T) -> (r: T)
    ensures
        r == *old(dest),
        call_ensures(T::default, (), *final(dest)),
;

/// S-pa3. `char::to_digit`: "Converts a `char` to a digit in the given
/// radix ... Returns `None` if the `char` does not refer to a digit in the
/// given radix", and "Panics if given a radix smaller than 2 or larger
/// than 36".
pub assume_specification[ char::to_digit ](c: char, radix: u32) -> (r: Option<u32>)
    requires
        2 <= radix <= 36,
    ensures
        r matches Some(d) ==> d < radix,
;

/// S-pa4. `i32::saturating_sub`: "Saturating integer subtraction. Computes
/// `self - rhs`, saturating at the numeric bounds instead of overflowing."
pub assume_specification[ i32::saturating_sub ](x: i32, y: i32) -> (r: i32)
    ensures
        r == (if x - y < i32::MIN {
            i32::MIN as int
        } else if x - y > i32::MAX {
            i32::MAX as int
        } else {
            x - y
        }),
;

/// S-pa6. `Option::map_or`: "Returns the provided default result (if
/// none), or applies a function to the contained value (if any)."
pub assume_specification<T, U, F: FnOnce(T) -> U>[ Option::<T>::map_or ](
    o: Option<T>,
    default: U,
    f: F,
) -> (r: U)
    requires
        o matches Some(x) ==> f.requires((x,)),
    ensures
        o is None ==> r == default,
        o matches Some(x) ==> f.ensures((x,), r),
;

/// S-pa7. `core::mem::replace`: "Moves `src` into the referenced `dest`,
/// returning the previous `dest` value."
pub assume_specification<T>[ core::mem::replace::<T> ](dest: &mut T, src: T) -> (r: T)
    ensures
        r == *old(dest),
        *final(dest) == src,
;

} // verus!

// S-pa10: the lowering's options (PA6). `<[T]>::fill`, which the parse line
// also listed here, is S6; `<[T]>::reverse` is vstd's.

verus! {

/// S-pa10. `Option::or`: "Returns the option if it contains a value,
/// otherwise returns `optb`."
pub assume_specification<T>[ Option::<T>::or ](o: Option<T>, optb: Option<T>) -> (r: Option<T>)
    ensures
        r == (if o is Some { o } else { optb }),
;

/// S-pa10. `Option::<Option<T>>::flatten`: "Converts from
/// `Option<Option<T>>` to `Option<T>`."
pub assume_specification<T>[ Option::<Option<T>>::flatten ](o: Option<Option<T>>) -> (r: Option<T>)
    ensures
        r == (match o {
            Some(x) => x,
            None => None,
        }),
;

/// S-pa10. `Option::filter`: "Returns `None` if the option is `None`,
/// otherwise calls `predicate` with the wrapped value and returns `Some(t)`
/// if `predicate` returns `true`, and `None` if it returns `false`."
pub assume_specification<T, P: FnOnce(&T) -> bool>[ Option::<T>::filter ](o: Option<T>, predicate: P) -> (r: Option<T>)
    requires
        o matches Some(x) ==> predicate.requires((&x,)),
    ensures
        o is None ==> r is None,
        r matches Some(y) ==> r == o && predicate.ensures((&y,), true),
        (o is Some && r is None) ==> predicate.ensures((&o->0,), false),
;

} // verus!

// UN1: the property-name lookup (cg-pcre2-unicode props.rs).

verus! {

/// S-s2-18. `<[T]>::binary_search_by`: "If the value is found then `Ok`
/// is returned, containing the index of the matching element ... If the
/// value is not found then `Err` is returned, containing the index where
/// a matching element could be inserted while maintaining sorted order."
/// `f` must be callable on any element.
pub assume_specification<'a, T, F: FnMut(&'a T) -> core::cmp::Ordering>[ <[T]>::binary_search_by::<F> ](
    s: &'a [T],
    f: F,
) -> (r: Result<usize, usize>)
    requires
        forall|x: &'a T| f.requires((x,)),
    ensures
        r matches Ok(i) ==> i < s@.len(),
        r matches Err(i) ==> i <= s@.len(),
;

} // verus!

// AW1: the literal analysis (cg-pcre2 analysis/literals.rs).

verus! {

/// S-aw5. `<[T]>::binary_search`: "If the value is found then `Ok` is
/// returned, containing the index of the matching element ... If the value
/// is not found then `Err` is returned, containing the index where a
/// matching element could be inserted while maintaining sorted order."
pub assume_specification<T: Ord>[ <[T]>::binary_search ](s: &[T], x: &T) -> (r: Result<
    usize,
    usize,
>)
    ensures
        r matches Ok(i) ==> i < s@.len(),
        r matches Ok(i) ==> (<T as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() ==> <T as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&s@[i as int], x) == core::cmp::Ordering::Equal),
        r matches Err(i) ==> i <= s@.len(),
;

/// S-s2-2. `core::slice::from_ref`: "Converts a reference to T into a
/// slice of length 1 (without copying)."
pub assume_specification<T>[ core::slice::from_ref ](t: &T) -> (r: &[T])
    ensures
        r@ == seq![*t],
;

/// S-s2-2. `<[T]>::sort_unstable`: "Sorts the slice without preserving
/// the initial order of equal elements." Only the length is relied on, and
/// that every element comes from the input.
pub assume_specification<T: Ord>[ <[T]>::sort_unstable ](s: &mut [T])
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int|
            #![trigger final(s)@[i]]
            0 <= i < final(s)@.len() ==> exists|j: int|
                #![trigger old(s)@[j]]
                0 <= j < old(s)@.len() && final(s)@[i] == old(s)@[j],
;

/// S-s2-2. `<[T]>::sort_unstable_by`: as `sort_unstable`, with `compare`.
/// Only the length is relied on, and `compare` must be callable on any two
/// elements.
pub assume_specification<T, F: FnMut(&T, &T) -> core::cmp::Ordering>[ <[T]>::sort_unstable_by ](
    s: &mut [T],
    compare: F,
)
    requires
        forall|a: &T, b: &T| compare.requires((a, b)),
    ensures
        final(s)@.len() == old(s)@.len(),
;

/// S-s2-2. `Option::is_none_or`: "Returns `true` if the option is a
/// `None` or the value inside of it matches a predicate."
pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_none_or ](o: Option<T>, f: F) -> (r:
    bool)
    requires
        o matches Some(t) ==> f.requires((t,)),
    ensures
        o is None ==> r,
        o matches Some(t) ==> f.ensures((t,), r),
;

} // verus!

// parse slice (cg-pcre2-syntax ir/mod.rs): Ir::class_shape's search, and the
// VM's class table lookup (T5, cg-pcre2 vm/exec.rs) (SEAMS.md S-lw1).

verus! {

/// `<[T]>::binary_search_by_key`: "If the value is found then `Ok` is
/// returned, containing the index of the matching element ... If the value
/// is not found then `Err` is returned, containing the index where a
/// matching element could be inserted while maintaining sorted order."
/// `f` must be callable on any element.
pub assume_specification<'a, T, B: Ord, F: FnMut(&'a T) -> B>[ <[T]>::binary_search_by_key::<B, F> ](
    s: &'a [T],
    b: &B,
    f: F,
) -> (r: Result<usize, usize>)
    requires
        forall|x: &'a T| f.requires((x,)),
    ensures
        r matches Ok(i) ==> i < s@.len(),
        r matches Err(i) ==> i <= s@.len(),
;

} // verus!

// PA8: the lookbehind check (SEAMS.md S-lw2).

verus! {

/// `Option::map_or_else`: "Computes a default function result (if none),
/// or applies a different function to the contained value (if any)."
pub assume_specification<T, U, D: FnOnce() -> U, F: FnOnce(T) -> U>[ Option::<T>::map_or_else ](
    o: Option<T>,
    default: D,
    f: F,
) -> (r: U)
    requires
        o is None ==> default.requires(()),
        o matches Some(t) ==> f.requires((t,)),
    ensures
        o is None ==> default.ensures((), r),
        o matches Some(t) ==> f.ensures((t,), r),
;

} // verus!

// AW4: the DFA program compiler (cg-pcre2 dfa/prog.rs).

verus! {

/// S-s2-2. `Option::replace`: "Replaces the actual value in the option by
/// the value given in parameter, returning the old value if present".
pub assume_specification<T>[ Option::<T>::replace ](option: &mut Option<T>, value: T) -> (r: Option<T>)
    ensures
        r == *old(option),
        *final(option) == Some(value),
;

/// S-s2-2. `<[T]>::split_last`: "Returns the last and all the rest of the
/// elements of the slice, or `None` if it is empty."
pub assume_specification<T>[ <[T]>::split_last ](slice: &[T]) -> (ret: Option<(&T, &[T])>)
    ensures
        slice@.len() == 0 ==> ret is None,
        slice@.len() > 0 ==> (ret matches Some((a, b)) && *a == slice@.last() && b@
            == slice@.drop_last()),
;

} // verus!

// AW2: the study (cg-pcre2 analysis/study.rs).

verus! {

/// S-s2-2. `u8::wrapping_neg`: "Wrapping (modular) negation."
pub assume_specification[ u8::wrapping_neg ](x: u8) -> (r: u8)
    ensures
        r as int == (256 - x as int) % 256,
;

/// S-s2-2. `i32::saturating_mul`: "Saturating integer multiplication."
pub assume_specification[ i32::saturating_mul ](a: i32, b: i32) -> (r: i32)
    ensures
        r == if a * b > i32::MAX {
            i32::MAX as int
        } else if a * b < i32::MIN {
            i32::MIN as int
        } else {
            a * b
        },
;

/// S-s2-2. `<i32 as From<bool>>::from`: "Converts `false` to 0 and `true`
/// to 1."
pub assume_specification[ <i32 as core::convert::From<bool>>::from ](b: bool) -> (r: i32)
    ensures
        r == if b { 1i32 } else { 0i32 },
;

} // verus!

// Slice S5 (capi): the pointer casts the entry points' shells make.

verus! {

/// S-s5-1. `<*mut T>::cast_const`: "Changes constness without changing
/// the type", keeping the address and provenance.
pub assume_specification<T: core::marker::PointeeSized>[ <*mut T>::cast_const ](p: *mut T) -> (r: *const T)
    ensures
        r@ == p@,
;

/// S-s5-2. `<*const T>::cast_mut`: as `cast_const`, the other way.
pub assume_specification<T: core::marker::PointeeSized>[ <*const T>::cast_mut ](p: *const T) -> (r: *mut T)
    ensures
        r@ == p@,
;

/// S-s5-3. `<*const T>::cast`: as S-cc12's `<*mut T>::cast`, for a
/// shared pointer.
pub assume_specification<T: core::marker::PointeeSized, U>[ <*const T>::cast::<U> ](p: *const T) -> (r: *const U)
    ensures
        r == vstd::raw_ptr::ptr_from_data::<U>(
            vstd::raw_ptr::PtrData::<U> { addr: p@.addr, provenance: p@.provenance, metadata: () },
        ),
;

} // verus!
