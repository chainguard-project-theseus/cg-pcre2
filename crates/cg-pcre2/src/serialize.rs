//! cg-pcre2's serialization format: the pattern source and compile settings
//! of each code, recompiled on decode (design 6 rule 10, ABI-002), and, in
//! a version 2 stream, the facts a code object block needs before its
//! compile (its capture count, name table and first code unit bitmap).
//!
//! A stream never holds compiled code, so decoding trusts nothing but a
//! pattern, which is inside the threat model already (`cves.md` SER). The
//! facts are checked against the pattern's own compile before anything
//! reads them (the C API's lazy decode, ABI-002). A libpcre2 stream fails
//! the magic check (`PCRE2_ERROR_BADMAGIC`).
//!
//! Every integer is little-endian, so a stream decodes on any architecture.
//!
//! ```text
//! header (HEADER_LEN bytes)
//!   magic            8   MAGIC
//!   format version   u32 FORMAT_VERSION or FACTS_VERSION (else
//!                    PCRE2_ERROR_BADMODE)
//!   code unit width  u32 bytes per code unit: 1, 2 or 4 for the 8-, 16-
//!                    and 32-bit libraries (another is PCRE2_ERROR_BADMODE)
//!   code count       u32 1..=i32::MAX
//!   total length     u64 bytes in the stream, header included
//! tables             u8 0: the built-in tables;
//!                    1: followed by the TABLES_LENGTH-byte block
//! code count x code
//!   options, extra options, newline, bsr, parens_nest_limit,
//!   max_varlookbehind, optimization flags        u32 each
//!   max_pattern_length, max_pattern_compiled_length
//!                    u64 each (u64::MAX: unset)
//!   pattern length   u64 in code units, then the pattern's code units,
//!                    each little-endian at the stream's width
//! version 2 only:
//! build id           u64 build_id() of the library that wrote it
//! code count x facts
//!   capture count    u32
//!   name table       u64 length in code units, then the units as a
//!                    pattern's
//!   first bitmap     u8 0: none; 1: followed by BITMAP_BYTES bytes
//! ```
//!
//! `pcre2_serialize_encode` writes version 2 ([`encode_facts_as`]); a code
//! object's tail holds a version 1 stream of its one code ([`encode_as`]).
//! Facts from another build are not used ([`Parsed::same_build`]): what a
//! compile reports can change between builds.
//!
//! [`encode_as`] writes the width of the codes it is given, and each
//! library decodes only its own width ([`decode_as`]), recompiling at it, as
//! upstream's `pcre2_serialize_decode_16` refuses an 8-bit stream.
//!
//! One table block serves every code: upstream refuses to encode codes
//! with different tables (`PCRE2_ERROR_MIXEDTABLES`). cg-pcre2 compares the
//! tables' bytes, where upstream compares their addresses.
//!
//! The decoder works on a slice and checks every length against what is
//! left of it, so a truncated or lying stream is refused with
//! `PCRE2_ERROR_BADSERIALIZEDDATA` and never read past its end, and a code
//! count is checked against the bytes that would have to hold it before
//! anything is allocated.

use std::sync::Arc;

use crate::codes;
use crate::driver;
use crate::options::{CompileOptions, TABLES_LENGTH, UNSET};
#[cfg(verus_keep_ghost)]
use crate::regex::{regex_options, regex_pattern};
#[cfg(test)]
use crate::tables::DEFAULT_TABLES;
#[cfg(verus_keep_ghost)]
use crate::tables::default_block;
use crate::tables::default_tables;
use crate::vm::CodeUnit;
use crate::vm::verify::vec_try_reserve_exact;
use crate::{CompileError, Regex};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::lemma_concat_associative;

/// [`build_id`]'s value, which `build.rs` writes as a literal.
const BUILD_ID: u64 = include!(concat!(env!("OUT_DIR"), "/build_id.rs"));

verus! {

/// The first bytes of every cg-pcre2 stream. Upstream's magic is
/// `0x50523253` in native byte order, which never matches.
pub const MAGIC: [u8; 8] = *b"pcre3sz\0";

/// The format version of a stream without facts: what a code object's
/// tail holds. Both versions are read.
pub const FORMAT_VERSION: u32 = 1;

/// The format version of a stream with each code's facts, which
/// `pcre2_serialize_encode` writes.
pub const FACTS_VERSION: u32 = 2;

/// Bytes of a first code unit bitmap.
pub const BITMAP_BYTES: usize = 32;

/// The build this library is, which a version 2 stream records
/// (`build.rs`: a hash of the compile's sources and features).
///
/// Trusted (LD1, S-ld1): a constant from the build script; it states
/// nothing.
#[verifier::external_body]
pub fn build_id() -> u64 {
    BUILD_ID
}

/// [`code_unit_width`].
pub open spec fn unit_width<U: CodeUnit>() -> u32 {
    match U::WIDTH {
        crate::Width::W8 => 1,
        crate::Width::W16 => 2,
        crate::Width::W32 => 4,
    }
}

/// The code unit width of `U`'s library, in bytes: what the header's width
/// field holds (upstream's `sizeof(PCRE2_UCHAR)`). A stream from another
/// width is `PCRE2_ERROR_BADMODE`, as upstream.
pub const fn code_unit_width<U: CodeUnit>() -> (r: u32)
    ensures
        r == unit_width::<U>(),
{
    match U::WIDTH {
        crate::Width::W8 => 1,
        crate::Width::W16 => 2,
        crate::Width::W32 => 4,
    }
}

/// Length of the stream header.
pub const HEADER_LEN: usize = 28;

/// Bytes of one code record before its pattern.
pub const CODE_FIXED_LEN: usize = 7 * 4 + 3 * 8;

/// The header of a stream that passed [`parse_header`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// [`FORMAT_VERSION`] or [`FACTS_VERSION`].
    pub version: u32,
    /// Codes in the stream, in `1..=i32::MAX`.
    pub code_count: u32,
    /// Bytes in the whole stream, at least [`HEADER_LEN`]. Code units
    /// beyond it are never read.
    pub total_len: u64,
}

/// One decoded code record: what [`Regex::new`] needs to rebuild it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Entry<'a> {
    /// The pattern's code units as the stream holds them: in an 8-bit
    /// stream the units themselves, in a wider one each unit little-endian
    /// at the stream's width.
    pub pattern: &'a [u8],
    /// The compile settings, with the stream's tables.
    pub options: CompileOptions,
}

/// One code's facts from a version 2 stream: what its code object block
/// holds besides the pattern. Unchecked until the code's compile.
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Facts<'a> {
    /// The capture group count.
    pub capture_count: u32,
    /// The name table's code units, as [`Entry::pattern`] holds a pattern.
    pub names: &'a [u8],
    /// The first code unit bitmap, if any.
    pub bitmap: Option<[u8; BITMAP_BYTES]>,
}

/// A parsed stream: its records, and for a version 2 stream their facts
/// and whether this build ([`build_id`]) wrote them.
#[derive(Debug)]
pub struct Parsed<'a> {
    /// The code records.
    pub entries: Vec<Entry<'a>>,
    /// One per entry in a version 2 stream, else none.
    pub facts: Vec<Facts<'a>>,
    /// The stream's build id is this build's: only then may its facts be
    /// used.
    pub same_build: bool,
}

/// Bytes one facts record takes: the capture count, the name length,
/// the names, the bitmap flag and the bitmap.
pub open spec fn fact_len<'a>(f: Facts<'a>) -> int {
    13 + f.names@.len() + if f.bitmap is Some {
        BITMAP_BYTES as int
    } else {
        0
    }
}

/// Bytes the facts records of `v` take.
pub open spec fn facts_len<'a>(v: Seq<Facts<'a>>) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        facts_len(v.drop_last()) + fact_len(v.last())
    }
}

/// The little-endian `u32` at `at` in `s`.
pub open spec fn le32(s: Seq<u8>, at: int) -> int {
    s[at] + s[at + 1] * 0x100 + s[at + 2] * 0x1_0000 + s[at + 3] * 0x100_0000
}

/// The little-endian `u64` at `at` in `s`.
pub open spec fn le64(s: Seq<u8>, at: int) -> int {
    le32(s, at) + le32(s, at + 4) * 0x1_0000_0000
}

/// `p` is a run of `s`'s bytes: a pattern decoded from `s` was read
/// inside it.
pub open spec fn within(s: Seq<u8>, p: Seq<u8>) -> bool {
    exists|a: int| 0 <= a && a + p.len() <= s.len() && #[trigger] s.subrange(a, a + p.len()) == p
}

/// `u32::from_le_bytes`, written out: Verus cannot attach a contract to it
/// in `core` (its array length is a `size_of` expression).
#[inline(always)]
fn u32_from_le(b: [u8; 4]) -> (r: u32)
    ensures
        r as int == le32(b@, 0),
{
    b[0] as u32 + b[1] as u32 * 0x100 + b[2] as u32 * 0x1_0000 + b[3] as u32 * 0x100_0000
}

/// `u64::from_le_bytes`, written out as [`u32_from_le`] is.
#[inline(always)]
fn u64_from_le(b: [u8; 8]) -> (r: u64)
    ensures
        r as int == le64(b@, 0),
{
    b[0] as u64 + b[1] as u64 * 0x100 + b[2] as u64 * 0x1_0000 + b[3] as u64 * 0x100_0000
        + b[4] as u64 * 0x1_0000_0000 + b[5] as u64 * 0x100_0000_0000
        + b[6] as u64 * 0x1_0000_0000_0000 + b[7] as u64 * 0x100_0000_0000_0000
}

#[inline(always)]
fn bad<T>() -> (r: Result<T, i32>)
    ensures
        r == Err::<T, i32>(codes::ERROR_BADSERIALIZEDDATA),
{
    Err(codes::ERROR_BADSERIALIZEDDATA)
}

/// `PCRE2_ERROR_BADMAGIC` unless `prefix` starts like a cg-pcre2 stream.
/// Reading only the magic first keeps a foreign stream's other bytes
/// unread.
pub fn check_magic(prefix: &[u8; MAGIC.len()]) -> (r: Result<(), i32>)
    ensures
        r is Ok <==> prefix@ == MAGIC@,
        r matches Err(e) ==> e == codes::ERROR_BADMAGIC,
{
    if *prefix != MAGIC {
        return Err(codes::ERROR_BADMAGIC);
    }
    proof {
        assert(prefix@ =~= MAGIC@);
    }
    Ok(())
}

/// What [`parse_header_as`] returns for the header bytes `s` of a stream
/// whose library's code unit width is `width`: upstream's check exactly.
pub open spec fn header_result(s: Seq<u8>, width: u32, r: Result<Header, i32>) -> bool {
    let magic_ok = s.subrange(0, 8) == MAGIC@;
    let mode_ok = (le32(s, 8) == FORMAT_VERSION || le32(s, 8) == FACTS_VERSION) && le32(s, 12) == width;
    let data_ok = 1 <= le32(s, 16) <= i32::MAX && le64(s, 20) >= HEADER_LEN;
    &&& (r is Ok <==> magic_ok && mode_ok && data_ok)
    &&& (r matches Ok(h) ==> h.version == le32(s, 8) && h.code_count == le32(s, 16) && h.total_len
        == le64(s, 20))
    &&& (r matches Err(e) ==> e == if !magic_ok {
        codes::ERROR_BADMAGIC
    } else if !mode_ok {
        codes::ERROR_BADMODE
    } else {
        codes::ERROR_BADSERIALIZEDDATA
    })
}

/// Parses an 8-bit stream's header ([`parse_header_as`]).
pub fn parse_header(header: &[u8; HEADER_LEN]) -> (r: Result<Header, i32>)
    ensures
        header_result(header@, unit_width::<u8>(), r),
{
    parse_header_as::<u8>(header)
}

/// Parses the header of a stream for `U`'s library, with upstream's codes:
/// `BADMAGIC` for a foreign stream, `BADMODE` for another format version
/// or code unit width, and `BADSERIALIZEDDATA` for a code count outside
/// `1..=i32::MAX` or a total length shorter than the header.
pub fn parse_header_as<U: CodeUnit>(header: &[u8; HEADER_LEN]) -> (r: Result<Header, i32>)
    ensures
        header_result(header@, unit_width::<U>(), r),
{
    let mut r = Reader { bytes: header };
    let magic = r.array::<8>()?;
    check_magic(&magic)?;
    let version = r.u32()?;
    if (version != FORMAT_VERSION && version != FACTS_VERSION) || r.u32()? != code_unit_width::<U>() {
        return Err(codes::ERROR_BADMODE);
    }
    let code_count = r.u32()?;
    let total_len = r.u64()?;
    if code_count == 0 || i32::try_from(code_count).is_err() || total_len < HEADER_LEN as u64 {
        return bad();
    }
    Ok(Header {
        version,
        code_count,
        total_len,
    })
}

/// The stream at the start of `buf`, all of which the caller owns
/// (`cg_pcre2_serialize_decode_n`): its magic word, then its header
/// ([`parse_header_as`]), then exactly the total length the header
/// declares. A buffer shorter than the magic word or the header, or a
/// declared length past the end of `buf`, is `BADSERIALIZEDDATA`, so a
/// lying header cannot reach past `buf`. Bytes after the declared length
/// are not part of the stream.
pub fn stream_within_as<U: CodeUnit>(buf: &[u8]) -> (r: Result<&[u8], i32>)
    ensures
        buf@.len() >= MAGIC.len() && buf@.subrange(0, 8) != MAGIC@ ==> r == Err::<&[u8], i32>(
            codes::ERROR_BADMAGIC,
        ),
        r matches Ok(s) ==> {
            &&& buf@.len() >= HEADER_LEN
            &&& HEADER_LEN <= le64(buf@, 20) <= buf@.len()
            &&& s@ == buf@.subrange(0, le64(buf@, 20))
        },
        r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA || e == codes::ERROR_BADMAGIC
            || e == codes::ERROR_BADMODE,
{
    // The magic word alone first, so a foreign buffer's other bytes stay
    // unread.
    let mut m = Reader { bytes: buf };
    check_magic(&m.array::<8>()?)?;
    let mut h = Reader { bytes: buf };
    let header = parse_header_as::<U>(&h.array::<HEADER_LEN>()?)?;
    assert(le64(buf@, 20) == header.total_len);
    let Ok(len) = usize::try_from(header.total_len) else {
        return bad();
    };
    let mut s = Reader { bytes: buf };
    s.take(len)
}

/// A bounds-checked cursor over the stream.
struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    #[inline(always)]
    fn take(&mut self, n: usize) -> (r: Result<&'a [u8], i32>)
        ensures
            r is Ok <==> n <= old(self).bytes@.len(),
            r matches Ok(head) ==> head@ == old(self).bytes@.subrange(0, n as int)
                && final(self).bytes@ == old(self).bytes@.subrange(n as int, old(self).bytes@.len() as int),
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA && final(self).bytes@ == old(self).bytes@,
    {
        let Some((head, rest)) = self.bytes.split_at_checked(n) else {
            return bad();
        };
        self.bytes = rest;
        Ok(head)
    }

    #[inline(always)]
    fn array<const N: usize>(&mut self) -> (r: Result<[u8; N], i32>)
        ensures
            r is Ok <==> N <= old(self).bytes@.len(),
            r matches Ok(a) ==> a@ == old(self).bytes@.subrange(0, N as int)
                && final(self).bytes@ == old(self).bytes@.subrange(N as int, old(self).bytes@.len() as int),
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA && final(self).bytes@ == old(self).bytes@,
    {
        let Ok(a) = <[u8; N]>::try_from(self.take(N)?) else {
            return bad();
        };
        Ok(a)
    }

    #[inline(always)]
    fn u8(&mut self) -> (r: Result<u8, i32>)
        ensures
            r is Ok <==> 1 <= old(self).bytes@.len(),
            r matches Ok(b) ==> b == old(self).bytes@[0]
                && final(self).bytes@ == old(self).bytes@.subrange(1, old(self).bytes@.len() as int),
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA && final(self).bytes@ == old(self).bytes@,
    {
        Ok(self.array::<1>()?[0])
    }

    #[inline(always)]
    fn u32(&mut self) -> (r: Result<u32, i32>)
        ensures
            r is Ok <==> 4 <= old(self).bytes@.len(),
            r matches Ok(v) ==> v == le32(old(self).bytes@, 0)
                && final(self).bytes@ == old(self).bytes@.subrange(4, old(self).bytes@.len() as int),
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA && final(self).bytes@ == old(self).bytes@,
    {
        self.array().map(u32_from_le)
    }

    #[inline(always)]
    fn u64(&mut self) -> (r: Result<u64, i32>)
        ensures
            r is Ok <==> 8 <= old(self).bytes@.len(),
            r matches Ok(v) ==> v == le64(old(self).bytes@, 0)
                && final(self).bytes@ == old(self).bytes@.subrange(8, old(self).bytes@.len() as int),
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA && final(self).bytes@ == old(self).bytes@,
    {
        self.array().map(u64_from_le)
    }

    /// A `PCRE2_SIZE` limit: `u64::MAX` is [`UNSET`]; a value this
    /// target's `usize` cannot hold is corrupt.
    #[inline(always)]
    fn size(&mut self) -> (r: Result<usize, i32>)
        ensures
            r is Ok ==> 8 <= old(self).bytes@.len()
                && final(self).bytes@ == old(self).bytes@.subrange(8, old(self).bytes@.len() as int),
            r matches Ok(n) ==> n == if le64(old(self).bytes@, 0) == u64::MAX {
                UNSET as int
            } else {
                le64(old(self).bytes@, 0)
            },
            r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA,
    {
        match self.u64()? {
            u64::MAX => Ok(UNSET),
            n => usize::try_from(n).or_else(|_| -> (e: Result<usize, i32>)
            ensures
                e == Err::<usize, i32>(codes::ERROR_BADSERIALIZEDDATA),
            { bad() }),
        }
    }
}

/// The four little-endian bytes of `n`.
pub open spec fn bytes32(n: u32) -> Seq<u8> {
    seq![
        (n % 0x100) as u8,
        ((n / 0x100) % 0x100) as u8,
        ((n / 0x1_0000) % 0x100) as u8,
        (n / 0x100_0000) as u8,
    ]
}

/// The eight little-endian bytes of `n`.
pub open spec fn bytes64(n: u64) -> Seq<u8> {
    bytes32((n % 0x1_0000_0000) as u32) + bytes32((n / 0x1_0000_0000) as u32)
}

/// A `PCRE2_SIZE` limit as the stream holds it: [`UNSET`] is `u64::MAX`.
pub open spec fn size_bytes(n: usize) -> Seq<u8> {
    bytes64(if n == UNSET { u64::MAX } else { n as u64 })
}

/// The stream header for `count` codes of `width`-byte units and `total`
/// bytes.
pub open spec fn header_bytes(width: u32, count: u32, total: u64) -> Seq<u8> {
    header_bytes_v(FORMAT_VERSION, width, count, total)
}

/// [`header_bytes`] for format version `version`.
pub open spec fn header_bytes_v(version: u32, width: u32, count: u32, total: u64) -> Seq<u8> {
    MAGIC@ + bytes32(version) + bytes32(width) + bytes32(count) + bytes64(total)
}

/// The words of a code record, in order.
pub open spec fn record_words(o: CompileOptions) -> Seq<u32> {
    seq![
        o.options,
        o.extra_options,
        o.newline,
        o.bsr,
        o.parens_nest_limit,
        o.max_varlookbehind,
        o.optimization_flags,
    ]
}

/// The first `j` of `w`, each as its four bytes.
pub open spec fn words_bytes(w: Seq<u32>, j: int) -> Seq<u8>
    decreases j,
{
    if j <= 0 {
        Seq::empty()
    } else {
        words_bytes(w, j - 1) + bytes32(w[j - 1])
    }
}

/// The units of `p`, each little-endian at `U`'s width.
pub open spec fn units_le<U: CodeUnit>(p: Seq<U>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() == 0 {
        Seq::empty()
    } else {
        units_le(p.drop_last()) + bytes32(p.last().spec_value()).subrange(
            0,
            unit_width::<U>() as int,
        )
    }
}

/// One code record: the settings, then the pattern's length in units and
/// the units.
pub open spec fn record<U: CodeUnit>(o: CompileOptions, p: Seq<U>) -> Seq<u8> {
    words_bytes(record_words(o), 7) + size_bytes(o.max_pattern_length) + size_bytes(
        o.max_pattern_compiled_length,
    ) + bytes64(p.len() as u64) + units_le(p)
}

/// The records of the first `k` codes.
pub open spec fn records<U: CodeUnit>(codes: Seq<&Regex<U>>, k: int) -> Seq<u8>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        records(codes, k - 1) + record(regex_options(*codes[k - 1]), regex_pattern(*codes[k - 1]))
    }
}

/// The tables block a code was compiled with.
pub open spec fn regex_tables<U: CodeUnit>(re: Regex<U>) -> Seq<u8> {
    match regex_options(re).tables {
        Some(t) => (*t)@,
        None => default_block(),
    }
}

/// The tables part of a stream whose codes use `t`: 0 for the built-in
/// block, else 1 and the block.
pub open spec fn tables_part(t: Seq<u8>) -> Seq<u8> {
    if t == default_block() {
        seq![0u8]
    } else {
        seq![1u8] + t
    }
}

/// `u32::to_le_bytes`, written out as [`u32_from_le`] is.
// Each cast keeps its whole value, which `% 0x100` (or the division) puts
// below 256.
#[allow(clippy::cast_possible_truncation)]
#[inline(always)]
fn u32_to_le(n: u32) -> (r: [u8; 4])
    ensures
        r@ == bytes32(n),
{
    let r = [
        (n % 0x100) as u8,
        ((n / 0x100) % 0x100) as u8,
        ((n / 0x1_0000) % 0x100) as u8,
        (n / 0x100_0000) as u8,
    ];
    assert(r@ =~= bytes32(n));
    r
}

/// `u64::to_le_bytes`, written out as [`u32_from_le`] is: the low word's
/// bytes, then the high word's.
// Each cast keeps its whole value, which `% 0x1_0000_0000` (or the division)
// puts below 2^32.
#[allow(clippy::cast_possible_truncation)]
#[inline(always)]
fn u64_to_le(n: u64) -> (r: [u8; 8])
    ensures
        r@ == bytes64(n),
{
    let lo = u32_to_le((n % 0x1_0000_0000) as u32);
    let hi = u32_to_le((n / 0x1_0000_0000) as u32);
    let r = [lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]];
    assert(r@ =~= lo@ + hi@);
    r
}

#[inline(always)]
fn put_u32(out: &mut Vec<u8>, n: u32)
    ensures
        final(out)@ == old(out)@ + bytes32(n),
{
    out.extend_from_slice(&u32_to_le(n));
}

#[inline(always)]
fn put_u64(out: &mut Vec<u8>, n: u64)
    ensures
        final(out)@ == old(out)@ + bytes64(n),
{
    out.extend_from_slice(&u64_to_le(n));
}

#[inline(always)]
fn put_size(out: &mut Vec<u8>, n: usize)
    ensures
        final(out)@ == old(out)@ + size_bytes(n),
{
    put_u64(out, if n == UNSET { u64::MAX } else { n as u64 });
}

fn tables_of<U: CodeUnit>(re: &Regex<U>) -> (r: &[u8; TABLES_LENGTH])
    ensures
        r@ == regex_tables(*re),
{
    re.options().tables_or_default()
}

/// Bytes `units` code units of `U` take in a stream.
fn unit_bytes<U: CodeUnit>(units: usize) -> (r: Option<usize>)
    ensures
        r is Some <==> units * unit_width::<U>() <= usize::MAX,
        r matches Some(n) ==> n == units * unit_width::<U>(),
{
    units.checked_mul(code_unit_width::<U>() as usize)
}

/// [`units_le`] takes `unit_width` bytes a unit.
proof fn lemma_units_le_len<U: CodeUnit>(p: Seq<U>)
    ensures
        units_le(p).len() == p.len() * unit_width::<U>(),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_units_le_len(p.drop_last());
        let w = unit_width::<U>() as int;
        assert((p.len() - 1) * w + w == p.len() * w) by (nonlinear_arith);
    }
}

/// At width 1, [`units_le`] is the units' values as bytes.
proof fn lemma_units_le_bytes<U: CodeUnit>(p: Seq<U>, b: Seq<u8>)
    requires
        unit_width::<U>() == 1,
        b.len() == p.len(),
        forall|i: int| 0 <= i < p.len() ==> b[i] as u32 == #[trigger] p[i].spec_value(),
    ensures
        units_le(p) == b,
    decreases p.len(),
{
    if p.len() == 0 {
        assert(b =~= Seq::empty());
    } else {
        let n = p.len() - 1;
        assert(p[n].spec_value() == b[n] as u32);
        lemma_units_le_bytes(p.drop_last(), b.drop_last());
        assert(bytes32(p.last().spec_value()).subrange(0, 1) =~= seq![b.last()]);
        assert(b =~= b.drop_last() + seq![b.last()]);
    }
}

/// Appends `pattern`'s code units, each little-endian at `U`'s width.
fn put_units<U: CodeUnit>(out: &mut Vec<u8>, pattern: &[U])
    ensures
        final(out)@ == old(out)@ + units_le(pattern@),
{
    if let Some(bytes) = driver::as_bytes(pattern) {
        out.extend_from_slice(bytes);
        proof {
            lemma_units_le_bytes(pattern@, bytes@);
        }
        return;
    }
    let width = code_unit_width::<U>() as usize;
    let ghost start = out@;
    // Each unit in turn (a `for u in pattern` loop).
    let mut i = 0;
    while i < pattern.len()
        invariant
            width == unit_width::<U>(),
            i <= pattern@.len(),
            out@ == start + units_le(pattern@.subrange(0, i as int)),
        decreases pattern@.len() - i,
    {
        let le = u32_to_le(pattern[i].value());
        let part = &le[..width];
        assert(part@ == le@.subrange(0, width as int));
        out.extend_from_slice(part);
        proof {
            let p = pattern@.subrange(0, i + 1);
            assert(p.drop_last() =~= pattern@.subrange(0, i as int));
            assert(p.last() == pattern@[i as int]);
            lemma_concat_associative(start, units_le(p.drop_last()), le@.subrange(0, width as int));
        }
        i += 1;
    }
    proof {
        assert(pattern@.subrange(0, pattern@.len() as int) =~= pattern@);
    }
}

/// What [`encode_as`] returns for `codes`.
pub open spec fn encoded<U: CodeUnit>(codes: Seq<&Regex<U>>, r: Result<Vec<u8>, i32>) -> bool {
    &&& r matches Ok(out) ==> {
        &&& 1 <= codes.len() <= i32::MAX
        &&& forall|i: int|
            0 <= i < codes.len() ==> #[trigger] regex_tables(*codes[i]) == regex_tables(*codes[0])
        &&& out@ == header_bytes(unit_width::<U>(), codes.len() as u32, out@.len() as u64)
            + tables_part(regex_tables(*codes[0])) + records(codes, codes.len() as int)
    }
    &&& r matches Err(e) ==> {
        ||| e == codes::ERROR_BADDATA && (codes.len() == 0 || codes.len() > i32::MAX)
        ||| e == codes::ERROR_MIXEDTABLES && exists|i: int|
            0 <= i < codes.len() && #[trigger] regex_tables(*codes[i]) != regex_tables(*codes[0])
        ||| e == codes::ERROR_NOMEMORY
    }
}

/// Appends `re`'s code record ([`record`]) to `out`, for [`encode_as`]:
/// its proof on a prover of its own keeps `encode_as` within its rlimit.
#[verifier::spinoff_prover]
fn put_record<U: CodeUnit>(out: &mut Vec<u8>, re: &Regex<U>)
    ensures
        final(out)@ == old(out)@ + record(regex_options(*re), regex_pattern(*re)),
{
    let o = re.options();
    let words = [
        o.options,
        o.extra_options,
        o.newline,
        o.bsr,
        o.parens_nest_limit,
        o.max_varlookbehind,
        o.optimization_flags,
    ];
    // Each word in turn (a `for n in [..]` loop).
    let ghost before = old(out)@;
    proof {
        assert(words@ =~= record_words(*o));
    }
    let mut j = 0;
    while j < words.len()
        invariant
            j <= words@.len(),
            words@ == record_words(*o),
            out@ == before + words_bytes(words@, j as int),
        decreases words@.len() - j,
    {
        put_u32(out, words[j]);
        proof {
            lemma_concat_associative(before, words_bytes(words@, j as int), bytes32(words@[j as int]));
        }
        j += 1;
    }
    let ghost w = words_bytes(words@, 7);
    put_size(out, o.max_pattern_length);
    let ghost s1 = size_bytes(o.max_pattern_length);
    put_size(out, o.max_pattern_compiled_length);
    let ghost s2 = size_bytes(o.max_pattern_compiled_length);
    put_u64(out, re.pattern().len() as u64);
    let ghost b = bytes64(regex_pattern(*re).len() as u64);
    put_units(out, re.pattern());
    proof {
        let p = units_le(regex_pattern(*re));
        // ((((before + w) + s1) + s2) + b) + p == before + the record.
        lemma_concat_associative(before, w, s1);
        lemma_concat_associative(before, w + s1, s2);
        lemma_concat_associative(before, w + s1 + s2, b);
        lemma_concat_associative(before, w + s1 + s2 + b, p);
        assert(record(*o, regex_pattern(*re)) == w + s1 + s2 + b + p);
    }
}

/// Encodes 8-bit `codes` into a new stream ([`encode_as`]).
pub fn encode(codes: &[&Regex]) -> (r: Result<Vec<u8>, i32>)
    ensures
        encoded(codes@, r),
{
    encode_as(codes)
}

/// Encodes `codes` into a new stream (`pcre2_serialize_encode_8`, `_16`,
/// `_32`), for the codes' library: the header's width field is `U`'s.
///
/// `PCRE2_ERROR_BADDATA` for no codes or more than `i32::MAX`,
/// `PCRE2_ERROR_MIXEDTABLES` when the codes' character tables differ,
/// `PCRE2_ERROR_NOMEMORY` if the stream cannot be allocated.
// Past the default resource limit with compile/'s types and specs in the
// crate's context (EN3); 30 is the limit convert/glob.rs also uses. Its
// own prover, with each record's proof in [`put_record`] (#1254).
#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
pub fn encode_as<U: CodeUnit>(codes: &[&Regex<U>]) -> (r: Result<Vec<u8>, i32>)
    ensures
        encoded(codes@, r),
{
    let Some(first) = codes.first() else {
        return Err(codes::ERROR_BADDATA);
    };
    let Ok(count) = i32::try_from(codes.len()) else {
        return Err(codes::ERROR_BADDATA);
    };
    let tables = tables_of(first);
    // Every code's tables are the first's (a `codes.iter().any(..)`).
    let mut i = 0;
    while i < codes.len()
        invariant
            i <= codes@.len(),
            tables@ == regex_tables(*codes@[0]),
            forall|j: int| 0 <= j < i ==> #[trigger] regex_tables(*codes@[j]) == tables@,
        decreases codes@.len() - i,
    {
        if tables_of(codes[i]) != tables {
            return Err(codes::ERROR_MIXEDTABLES);
        }
        i += 1;
    }
    let custom = *tables != *default_tables();
    proof {
        assert((forall|i: int| 0 <= i < TABLES_LENGTH ==> tables@[i] == default_block()[i])
            <==> tables@ =~= default_block());
    }
    // The stream's length (a `codes.iter().try_fold(..)`).
    let mut total = HEADER_LEN + 1;
    let mut k = 0;
    while k < codes.len()
        invariant
            k <= codes@.len(),
            total == HEADER_LEN + 1 + records(codes@, k as int).len(),
        decreases codes@.len() - k,
    {
        proof {
            lemma_record_len(regex_options(*codes@[k as int]), regex_pattern(*codes@[k as int]));
        }
        let Some(n) = total.checked_add(CODE_FIXED_LEN).and_then(
            |n: usize| -> (m: Option<usize>)
                ensures
                    m matches Some(m) ==> m == n + regex_pattern(*codes@[k as int]).len()
                        * unit_width::<U>(),
                    m is None ==> n + regex_pattern(*codes@[k as int]).len() * unit_width::<U>()
                        > usize::MAX,
                {
                    match unit_bytes::<U>(codes[k].pattern().len()) {
                        Some(b) => n.checked_add(b),
                        None => None,
                    }
                },
        ) else {
            return Err(codes::ERROR_NOMEMORY);
        };
        total = n;
        k += 1;
    }
    let size = total.checked_add(if custom { TABLES_LENGTH } else { 0 }).ok_or(
        codes::ERROR_NOMEMORY,
    )?;
    let mut out = Vec::new();
    vec_try_reserve_exact(&mut out, size).map_err(|_| -> (e: i32)
        ensures
            e == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })?;
    out.extend_from_slice(&MAGIC);
    put_u32(&mut out, FORMAT_VERSION);
    put_u32(&mut out, code_unit_width::<U>());
    put_u32(&mut out, count.unsigned_abs());
    put_u64(&mut out, size as u64);
    if custom {
        out.push(1);
        out.extend_from_slice(tables);
    } else {
        out.push(0);
    }
    assert(custom <==> tables@ != default_block());
    assert(count == codes@.len());
    let ghost prefix = out@;
    assert(prefix =~= header_bytes(unit_width::<U>(), codes@.len() as u32, size as u64) + tables_part(
        regex_tables(*codes@[0]),
    ));
    let mut k = 0;
    while k < codes.len()
        invariant
            k <= codes@.len(),
            out@ == prefix + records(codes@, k as int),
        decreases codes@.len() - k,
    {
        put_record(&mut out, codes[k]);
        proof {
            let re = *codes@[k as int];
            lemma_concat_associative(prefix, records(codes@, k as int), record(regex_options(re), regex_pattern(re)));
        }
        k += 1;
    }
    // Verus proves it never fires: the stream is exactly `size` bytes.
    debug_assert!(out.len() == size);
    Ok(out)
}

/// What [`encode_facts_as`] returns for `codes`: [`encode_as`]'s stream
/// under a version 2 header, with the facts after it.
pub open spec fn encoded_facts<U: CodeUnit>(codes: Seq<&Regex<U>>, r: Result<Vec<u8>, i32>) -> bool {
    &&& r matches Ok(out) ==> {
        &&& 1 <= codes.len() <= i32::MAX
        &&& exists|n: int|
            #![trigger out@.subrange(0, n)]
            HEADER_LEN <= n <= out@.len() && out@.subrange(0, n) == header_bytes_v(
                FACTS_VERSION,
                unit_width::<U>(),
                codes.len() as u32,
                out@.len() as u64,
            ) + tables_part(regex_tables(*codes[0])) + records(codes, codes.len() as int)
    }
    &&& r matches Err(e) ==> e == codes::ERROR_BADDATA || e == codes::ERROR_MIXEDTABLES || e
        == codes::ERROR_NOMEMORY
}

/// [`build_id`], then each code's facts, for [`encode_facts_as`].
#[verifier::spinoff_prover]
fn all_facts<U: CodeUnit>(codes: &[&Regex<U>]) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
{
    let mut facts: Vec<u8> = Vec::new();
    if vec_try_reserve_exact(&mut facts, 8).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    put_u64(&mut facts, build_id());
    let mut k = 0;
    while k < codes.len()
        invariant
            k <= codes@.len(),
        decreases codes@.len() - k,
    {
        push_facts(&mut facts, codes[k])?;
        k += 1;
    }
    Ok(facts)
}

/// Appends `re`'s facts: its capture count, its name table's length in
/// units and units, then its first code unit bitmap's flag and bytes.
#[verifier::spinoff_prover]
fn push_facts<U: CodeUnit>(facts: &mut Vec<u8>, re: &Regex<U>) -> (r: Result<(), i32>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
{
    let names = re.name_table();
    let info = re.info_current();
    let Some(n) = unit_bytes::<U>(names.len()) else {
        return Err(codes::ERROR_NOMEMORY);
    };
    let extra: usize = match &info.first_bitmap {
        Some(_) => 13 + BITMAP_BYTES,
        None => 13,
    };
    let Some(n) = n.checked_add(extra) else {
        return Err(codes::ERROR_NOMEMORY);
    };
    if vec_try_reserve_exact(facts, n).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    put_u32(facts, re.capture_count());
    put_u64(facts, names.len() as u64);
    put_units(facts, names);
    match &info.first_bitmap {
        Some(b) => {
            facts.push(1);
            facts.extend_from_slice(b.as_slice());
        },
        None => facts.push(0),
    }
    Ok(())
}

/// Encodes `codes` into a version 2 stream (`pcre2_serialize_encode`):
/// [`encode_as`]'s records, then [`build_id`] and each code's facts, which
/// let a decode by this build make its code objects before compiling
/// them. The facts are the compile's own, as a code object's tail holds
/// them (`info_current`).
#[verifier::spinoff_prover]
pub fn encode_facts_as<U: CodeUnit>(codes: &[&Regex<U>]) -> (r: Result<Vec<u8>, i32>)
    ensures
        encoded_facts(codes@, r),
{
    let v1 = encode_as(codes)?;
    let Ok(count) = i32::try_from(codes.len()) else {
        return Err(codes::ERROR_BADDATA);
    };
    assert(count == codes@.len());
    let facts = all_facts(codes)?;
    let ghost h1 = header_bytes(unit_width::<U>(), codes@.len() as u32, v1@.len() as u64);
    let ghost tp = tables_part(regex_tables(*codes@[0]));
    let ghost rec = records(codes@, codes@.len() as int);
    assert(h1.len() == HEADER_LEN);
    proof {
        lemma_concat_associative(h1, tp, rec);
        assert(v1@.subrange(HEADER_LEN as int, v1@.len() as int) =~= tp + rec);
    }
    let out = frame_v2(v1.as_slice(), facts.as_slice(), count.unsigned_abs(), code_unit_width::<U>())?;
    proof {
        let n = v1@.len() as int;
        let h = header_bytes_v(FACTS_VERSION, unit_width::<U>(), codes@.len() as u32, out@.len() as u64);
        lemma_concat_associative(h, tp, rec);
        assert(out@.subrange(0, n) == h + tp + rec);
    }
    Ok(out)
}

/// The stream `v1` (of [`encode_as`]) under a version 2 header for its
/// `count` codes of `width`-byte units, then `facts`.
fn frame_v2(v1: &[u8], facts: &[u8], count: u32, width: u32) -> (r: Result<Vec<u8>, i32>)
    requires
        v1@.len() >= HEADER_LEN,
    ensures
        r matches Ok(out) ==> {
            &&& out@.len() == v1@.len() + facts@.len()
            &&& out@.subrange(0, v1@.len() as int) == header_bytes_v(FACTS_VERSION, width, count, out@.len() as u64)
                + v1@.subrange(HEADER_LEN as int, v1@.len() as int)
        },
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
{
    let size = v1.len().checked_add(facts.len()).ok_or(codes::ERROR_NOMEMORY)?;
    let mut out = Vec::new();
    if vec_try_reserve_exact(&mut out, size).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let rest = vstd::slice::slice_subrange(v1, HEADER_LEN, v1.len());
    out.extend_from_slice(&MAGIC);
    put_u32(&mut out, FACTS_VERSION);
    put_u32(&mut out, width);
    put_u32(&mut out, count);
    put_u64(&mut out, size as u64);
    let ghost h = out@;
    out.extend_from_slice(rest);
    let ghost n = out@.len() as int;
    out.extend_from_slice(facts);
    proof {
        assert(h =~= header_bytes_v(FACTS_VERSION, width, count, size as u64));
        assert(out@.subrange(0, n) =~= h + rest@);
    }
    // Verus proves it never fires: the stream is exactly `size` bytes.
    debug_assert!(out.len() == size);
    Ok(out)
}

/// The version 1 stream of `e`'s one code, as [`encode_as`] writes it for
/// the code `e` compiles to: what a code object's tail holds after its
/// name table and bitmap. `PCRE2_ERROR_NOMEMORY` if it cannot be
/// allocated.
pub fn single_stream_as<U: CodeUnit>(e: &Entry) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(c) ==> c == codes::ERROR_NOMEMORY,
{
    let (size, custom) = single_stream_len_as::<U>(e).ok_or(codes::ERROR_NOMEMORY)?;
    let mut out = Vec::new();
    vec_try_reserve_exact(&mut out, size).map_err(|_| -> (c: i32)
        ensures
            c == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })?;
    put_single_stream_as::<U>(&mut out, e, size, custom);
    Ok(out)
}

/// The length of a one-code stream for `e` whose tables part is the block
/// when `custom`, else the one byte.
pub open spec fn single_len<'a>(e: Entry<'a>, custom: bool) -> int {
    HEADER_LEN + 1 + CODE_FIXED_LEN + (if custom {
        TABLES_LENGTH as int
    } else {
        0
    }) + e.pattern@.len()
}

/// Bytes of [`single_stream_as`]'s stream for `e`, and whether it carries
/// `e`'s tables (they are not the built-in block; no tables are, without
/// a compare); `None` past `usize`.
// A match, which Verus takes, rather than a closure.
#[allow(clippy::manual_map)]
pub fn single_stream_len_as<U: CodeUnit>(e: &Entry) -> (r: Option<(usize, bool)>)
    ensures
        r matches Some((n, custom)) ==> n == single_len(*e, custom),
{
    let custom = match &e.options.tables {
        Some(t) => **t != *default_tables(),
        None => false,
    };
    let fixed = HEADER_LEN + 1 + CODE_FIXED_LEN + if custom {
        TABLES_LENGTH
    } else {
        0
    };
    match fixed.checked_add(e.pattern.len()) {
        Some(n) => Some((n, custom)),
        None => None,
    }
}

/// Bytes of a one-code stream before its tables block (if any): the
/// header and the tables byte.
pub const SINGLE_HEAD_LEN: usize = HEADER_LEN + 1;

/// The first [`SINGLE_HEAD_LEN`] bytes of [`single_stream_as`]'s stream of
/// `size` bytes: the version 1 header for one code of `U`'s width, then
/// the tables byte (1 when `custom`, the tables block following).
pub fn single_head_as<U: CodeUnit>(size: usize, custom: bool) -> (r: [u8; SINGLE_HEAD_LEN]) {
    let m = MAGIC;
    let v = u32_to_le(FORMAT_VERSION);
    let w = u32_to_le(code_unit_width::<U>());
    let c = u32_to_le(1);
    let t = u64_to_le(size as u64);
    let tb: u8 = if custom { 1 } else { 0 };
    [m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], v[0], v[1], v[2], v[3], w[0], w[1], w[2], w[3], c[0], c[1], c[2], c[3], t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], tb]
}

/// The [`CODE_FIXED_LEN`] bytes of `e`'s record before its pattern: the
/// settings words, the two size limits and the pattern's length in units.
pub fn single_record_as<U: CodeUnit>(e: &Entry) -> (r: [u8; CODE_FIXED_LEN]) {
    let o = &e.options;
    let units = e.pattern.len() / code_unit_width::<U>() as usize;
    let w0 = u32_to_le(o.options);
    let w1 = u32_to_le(o.extra_options);
    let w2 = u32_to_le(o.newline);
    let w3 = u32_to_le(o.bsr);
    let w4 = u32_to_le(o.parens_nest_limit);
    let w5 = u32_to_le(o.max_varlookbehind);
    let w6 = u32_to_le(o.optimization_flags);
    let a = u64_to_le(if o.max_pattern_length == UNSET { u64::MAX } else { o.max_pattern_length as u64 });
    let b = u64_to_le(if o.max_pattern_compiled_length == UNSET {
        u64::MAX
    } else {
        o.max_pattern_compiled_length as u64
    });
    let u = u64_to_le(units as u64);
    [w0[0], w0[1], w0[2], w0[3], w1[0], w1[1], w1[2], w1[3], w2[0], w2[1], w2[2], w2[3], w3[0], w3[1], w3[2], w3[3], w4[0], w4[1], w4[2], w4[3], w5[0], w5[1], w5[2], w5[3], w6[0], w6[1], w6[2], w6[3], a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], u[0], u[1], u[2], u[3], u[4], u[5], u[6], u[7]]
}

/// The tables block `e`'s stream carries when [`single_stream_len_as`]
/// says `custom`.
pub fn single_tables<'b>(e: &'b Entry) -> (r: &'b [u8; TABLES_LENGTH]) {
    e.options.tables_or_default()
}

/// Appends [`single_stream_as`]'s stream for `e`, of `size` bytes
/// ([`single_stream_len_as`]'s answer), into room already reserved: a
/// caller can write it after other bytes in one allocation. `custom`
/// says whether it carries `e`'s tables. The bytes are
/// [`single_head_as`]'s, the tables block when `custom`,
/// [`single_record_as`]'s and the pattern.
pub fn put_single_stream_as<U: CodeUnit>(out: &mut Vec<u8>, e: &Entry, size: usize, custom: bool)
    requires
        size == single_len(*e, custom),
        old(out)@.len() + size <= crate::budget::spec_capacity(old(out)),
    ensures
        final(out)@.len() == old(out)@.len() + size,
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
{
    let ghost start = out@;
    crate::budget::extend_within(out, &single_head_as::<U>(size, custom));
    if custom {
        crate::budget::extend_within(out, single_tables(e));
    }
    crate::budget::extend_within(out, &single_record_as::<U>(e));
    crate::budget::extend_within(out, e.pattern);
    assert(out@.subrange(0, start.len() as int) =~= start);
}

/// A record is [`CODE_FIXED_LEN`] bytes and its pattern's units.
proof fn lemma_record_len<U: CodeUnit>(o: CompileOptions, p: Seq<U>)
    ensures
        record(o, p).len() == CODE_FIXED_LEN + p.len() * unit_width::<U>(),
{
    reveal_with_fuel(words_bytes, 8);
    lemma_units_le_len(p);
}

/// Bytes of the tables part of the stream `s`: its tables byte, then the
/// block when that byte is 1.
pub open spec fn tables_len(s: Seq<u8>) -> int {
    if s[HEADER_LEN as int] == 1 {
        1 + TABLES_LENGTH
    } else {
        1
    }
}

/// Bytes the records of `v` take: [`CODE_FIXED_LEN`] each, and each
/// pattern's.
pub open spec fn entries_len<'a>(v: Seq<Entry<'a>>) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        entries_len(v.drop_last()) + CODE_FIXED_LEN + v.last().pattern@.len()
    }
}

/// What [`parse_as`] returns for the stream `s` of a library whose code
/// unit width is `width`.
pub open spec fn parsed<'a>(s: Seq<u8>, width: u32, r: Result<Vec<Entry<'a>>, i32>) -> bool {
    // Every read is inside the length the header declares: a stream is
    // accepted only when that length is the slice's.
    &&& r is Ok ==> s.len() >= HEADER_LEN && le64(s, 20) == s.len()
    // Every field is checked: the header's (`header_result`), the tables
    // byte, each record's settings (`check_bits`) and pattern length
    // (whole units), and every byte belongs to one: the header, the
    // tables part and the records fill the stream exactly.
    &&& r matches Ok(v) ==> {
        &&& v@.len() == le32(s, 16)
        &&& s.subrange(0, 8) == MAGIC@
        &&& (le32(s, 8) == FORMAT_VERSION || le32(s, 8) == FACTS_VERSION)
        &&& le32(s, 12) == width
        &&& 1 <= le32(s, 16) <= i32::MAX
        &&& (s[HEADER_LEN as int] == 0 || s[HEADER_LEN as int] == 1)
        &&& s.len() >= HEADER_LEN + tables_len(s) + entries_len(v@)
        &&& le32(s, 8) == FORMAT_VERSION ==> s.len() == HEADER_LEN + tables_len(s) + entries_len(v@)
        &&& forall|i: int|
            0 <= i < v@.len() ==> {
                &&& within(s, (#[trigger] v@[i]).pattern@)
                &&& v@[i].pattern@.len() as int % width as int == 0
                &&& v@[i].options.spec_bits_defined()
                &&& v@[i].options.spec_literal_ok()
            }
    }
    &&& r matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA || e == codes::ERROR_BADMAGIC
        || e == codes::ERROR_BADMODE
}

/// Parses a whole 8-bit stream ([`parse_as`]).
pub fn parse(bytes: &[u8]) -> (r: Result<Vec<Entry<'_>>, i32>)
    ensures
        parsed(bytes@, unit_width::<u8>(), r),
{
    parse_as::<u8>(bytes)
}

/// What [`parse_all_as`] returns for the stream `s`: [`parsed`]'s records;
/// for version 1 no facts; for version 2 one facts record per code, each
/// name table read inside `s` in whole units, and the stream exactly the
/// header, the tables part, the records, the 8-byte build id and the
/// facts records, so no byte is outside a field.
pub open spec fn parsed_all<'a>(s: Seq<u8>, width: u32, r: Result<Parsed<'a>, i32>) -> bool {
    match r {
        Ok(p) => {
            &&& parsed(s, width, Ok(p.entries))
            &&& le32(s, 8) == FORMAT_VERSION ==> p.facts@.len() == 0 && !p.same_build
            &&& le32(s, 8) == FACTS_VERSION ==> {
                &&& p.facts@.len() == p.entries@.len()
                &&& s.len() == HEADER_LEN + tables_len(s) + entries_len(p.entries@) + 8 + facts_len(p.facts@)
            }
            &&& forall|i: int|
                0 <= i < p.facts@.len() ==> {
                    &&& within(s, (#[trigger] p.facts@[i]).names@)
                    &&& p.facts@[i].names@.len() as int % width as int == 0
                }
        },
        Err(e) => parsed(s, width, Err(e)),
    }
}

/// Parses a whole stream for `U`'s library into its code records without
/// compiling them ([`parse_all_as`]'s records).
pub fn parse_as<U: CodeUnit>(bytes: &[u8]) -> (r: Result<Vec<Entry<'_>>, i32>)
    ensures
        parsed(bytes@, unit_width::<U>(), r),
{
    match parse_all_as::<U>(bytes) {
        Ok(p) => Ok(p.entries),
        Err(e) => Err(e),
    }
}

/// Reads one code record from `r`, which holds the end of the stream `s`,
/// with the stream's `tables`.
fn read_record<'a, U: CodeUnit>(
    r: &mut Reader<'a>,
    tables: &Option<Arc<[u8; TABLES_LENGTH]>>,
    Ghost(s): Ghost<Seq<u8>>,
) -> (res: Result<Entry<'a>, i32>)
    requires
        old(r).bytes@.len() <= s.len(),
        old(r).bytes@ == s.subrange(s.len() - old(r).bytes@.len(), s.len() as int),
    ensures
        res is Ok ==> final(r).bytes@.len() <= s.len(),
        res is Ok ==> final(r).bytes@ == s.subrange(s.len() - final(r).bytes@.len(), s.len() as int),
        res matches Ok(e) ==> {
            &&& old(r).bytes@.len() == final(r).bytes@.len() + CODE_FIXED_LEN + e.pattern@.len()
            &&& within(s, e.pattern@)
            &&& e.pattern@.len() as int % unit_width::<U>() as int == 0
            &&& e.options.spec_bits_defined()
            &&& e.options.spec_literal_ok()
        },
        res matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA,
{
    let ghost top = r.bytes@.len();
    let mut options = CompileOptions {
        options: r.u32()?,
        extra_options: r.u32()?,
        newline: r.u32()?,
        bsr: r.u32()?,
        parens_nest_limit: r.u32()?,
        max_varlookbehind: r.u32()?,
        optimization_flags: r.u32()?,
        tables: tables.clone(),
        ..CompileOptions::default()
    };
    options.max_pattern_length = r.size()?;
    options.max_pattern_compiled_length = r.size()?;
    let len = usize::try_from(r.u64()?).or_else(|_| -> (e: Result<usize, i32>)
        ensures
            e == Err::<usize, i32>(codes::ERROR_BADSERIALIZEDDATA),
        { bad() })?;
    let ghost units = len;
    let Some(len) = unit_bytes::<U>(len) else {
        return bad();
    };
    proof {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(units as int, unit_width::<U>() as int);
    }
    assert(r.bytes@.len() == top - CODE_FIXED_LEN);
    let ghost before = r.bytes@;
    proof {
        assert(before =~= s.subrange(s.len() - before.len(), s.len() as int));
    }
    let pattern = r.take(len)?;
    proof {
        let a = s.len() - before.len();
        assert(s.subrange(a, a + pattern@.len()) =~= pattern@);
    }
    options.check_bits().or_else(|_| -> (e: Result<(), i32>)
        ensures
            e == Err::<(), i32>(codes::ERROR_BADSERIALIZEDDATA),
        { bad() })?;
    proof {
        assert(r.bytes@ =~= s.subrange(s.len() - r.bytes@.len(), s.len() as int));
    }
    Ok(Entry { pattern, options })
}

/// Reads one facts record from `r`, which holds the end of the stream `s`.
fn read_fact<'a, U: CodeUnit>(r: &mut Reader<'a>, Ghost(s): Ghost<Seq<u8>>) -> (res: Result<Facts<'a>, i32>)
    requires
        old(r).bytes@.len() <= s.len(),
        old(r).bytes@ == s.subrange(s.len() - old(r).bytes@.len(), s.len() as int),
    ensures
        final(r).bytes@.len() <= s.len(),
        final(r).bytes@ == s.subrange(s.len() - final(r).bytes@.len(), s.len() as int),
        res matches Ok(f) ==> {
            &&& old(r).bytes@.len() == final(r).bytes@.len() + fact_len(f)
            &&& within(s, f.names@)
            &&& f.names@.len() as int % unit_width::<U>() as int == 0
        },
        res matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA,
{
    let ghost top = r.bytes@.len();
    let capture_count = r.u32()?;
    let units = usize::try_from(r.u64()?).or_else(|_| -> (e: Result<usize, i32>)
        ensures
            e == Err::<usize, i32>(codes::ERROR_BADSERIALIZEDDATA),
        { bad() })?;
    let Some(len) = unit_bytes::<U>(units) else {
        return bad();
    };
    proof {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(units as int, unit_width::<U>() as int);
    }
    let ghost before = r.bytes@;
    proof {
        assert(before =~= s.subrange(s.len() - before.len(), s.len() as int));
    }
    let names = r.take(len)?;
    proof {
        let a = s.len() - before.len();
        assert(s.subrange(a, a + names@.len()) =~= names@);
    }
    let bitmap = match r.u8()? {
        0 => None,
        1 => Some(r.array::<BITMAP_BYTES>()?),
        _ => return bad(),
    };
    let f = Facts { capture_count, names, bitmap };
    assert(top == r.bytes@.len() + fact_len(f));
    proof {
        assert(r.bytes@ =~= s.subrange(s.len() - r.bytes@.len(), s.len() as int));
    }
    Ok(f)
}

/// Reads `count` facts records from `r`, which holds the end of the
/// stream `s`.
fn read_facts<'a, U: CodeUnit>(r: &mut Reader<'a>, count: usize, Ghost(s): Ghost<Seq<u8>>) -> (res: Result<
    Vec<Facts<'a>>,
    i32,
>)
    requires
        old(r).bytes@.len() <= s.len(),
        old(r).bytes@ == s.subrange(s.len() - old(r).bytes@.len(), s.len() as int),
    ensures
        final(r).bytes@.len() <= s.len(),
        final(r).bytes@ == s.subrange(s.len() - final(r).bytes@.len(), s.len() as int),
        res matches Ok(v) ==> {
            &&& v@.len() == count
            &&& old(r).bytes@.len() == final(r).bytes@.len() + facts_len(v@)
            &&& forall|i: int|
                0 <= i < v@.len() ==> {
                    &&& within(s, (#[trigger] v@[i]).names@)
                    &&& v@[i].names@.len() as int % unit_width::<U>() as int == 0
                }
        },
        res matches Err(e) ==> e == codes::ERROR_BADSERIALIZEDDATA,
{
    let mut all: Vec<Facts> = Vec::new();
    vec_try_reserve_exact(&mut all, count).or_else(|_| -> (e: Result<(), i32>)
            ensures
                e == Err::<(), i32>(codes::ERROR_BADSERIALIZEDDATA),
            { bad() })?;
    let ghost start = r.bytes@.len();
    for _i in 0..count
        invariant
            all@.len() == _i,
            start == r.bytes@.len() + facts_len(all@),
            r.bytes@.len() <= s.len(),
            r.bytes@ == s.subrange(s.len() - r.bytes@.len(), s.len() as int),
            forall|i: int|
                0 <= i < all@.len() ==> {
                    &&& within(s, (#[trigger] all@[i]).names@)
                    &&& all@[i].names@.len() as int % unit_width::<U>() as int == 0
                },
    {
        let ghost done = all@;
        let f = read_fact::<U>(r, Ghost(s))?;
        all.push(f);
        proof {
            assert(all@.drop_last() =~= done);
        }
    }
    Ok(all)
}

/// Parses a whole stream for `U`'s library into its code records and, for
/// a version 2 stream, their facts, without compiling them. `bytes` is
/// exactly the stream: its length must equal the header's total length,
/// and every record must fit in it with nothing left over. A stream of
/// another width is `PCRE2_ERROR_BADMODE`. Facts another build wrote are
/// checked, and `same_build` is false.
pub fn parse_all_as<U: CodeUnit>(bytes: &[u8]) -> (r: Result<Parsed<'_>, i32>)
    ensures
        parsed_all(bytes@, unit_width::<U>(), r),
{
    let mut r = Reader { bytes };
    let fixed = r.array::<HEADER_LEN>()?;
    let header = parse_header_as::<U>(&fixed)?;
    proof {
        assert(fixed@.subrange(0, 8) =~= bytes@.subrange(0, 8));
    }
    assert(le32(bytes@, 8) == header.version);
    assert(le32(bytes@, 12) == unit_width::<U>());
    assert(le32(bytes@, 16) == header.code_count);
    assert(le64(bytes@, 20) == header.total_len);
    if header.total_len != bytes.len() as u64 {
        return bad();
    }
    let tables = match r.u8()? {
        0 => None,
        1 => Some(Arc::new(r.array::<TABLES_LENGTH>()?)),
        _ => return bad(),
    };
    assert(bytes@[HEADER_LEN as int] == 0 || bytes@[HEADER_LEN as int] == 1);
    assert(r.bytes@.len() + HEADER_LEN + tables_len(bytes@) == bytes@.len());
    // Each record needs at least CODE_FIXED_LEN bytes, so a count the rest
    // of the stream cannot hold is refused before anything is allocated.
    let count = usize::try_from(header.code_count).or_else(|_| -> (e: Result<usize, i32>)
            ensures
                e == Err::<usize, i32>(codes::ERROR_BADSERIALIZEDDATA),
            { bad() })?;
    if count > r.bytes.len() / CODE_FIXED_LEN {
        return bad();
    }
    proof {
        assert(count * CODE_FIXED_LEN <= r.bytes@.len()) by (nonlinear_arith)
            requires
                count as int <= r.bytes@.len() as int / CODE_FIXED_LEN as int,
        ;
    }
    let mut entries: Vec<Entry> = Vec::new();
    vec_try_reserve_exact(&mut entries, count).or_else(|_| -> (e: Result<(), i32>)
            ensures
                e == Err::<(), i32>(codes::ERROR_BADSERIALIZEDDATA),
            { bad() })?;
    proof {
        assert(r.bytes@ =~= bytes@.subrange(bytes@.len() - r.bytes@.len(), bytes@.len() as int));
    }
    for _i in 0..count
        invariant
            count == le32(bytes@, 16),
            entries@.len() == _i,
            r.bytes@.len() <= bytes@.len(),
            r.bytes@ == bytes@.subrange(bytes@.len() - r.bytes@.len(), bytes@.len() as int),
            r.bytes@.len() + HEADER_LEN + tables_len(bytes@) + entries_len(entries@)
                == bytes@.len(),
            forall|i: int|
                0 <= i < entries@.len() ==> {
                    &&& within(bytes@, (#[trigger] entries@[i]).pattern@)
                    &&& entries@[i].pattern@.len() as int % unit_width::<U>() as int == 0
                    &&& entries@[i].options.spec_bits_defined()
                    &&& entries@[i].options.spec_literal_ok()
                },
    {
        let ghost done = entries@;
        let e = read_record::<U>(&mut r, &tables, Ghost(bytes@))?;
        entries.push(e);
        proof {
            assert(entries@.drop_last() =~= done);
        }
    }
    if header.version != FACTS_VERSION {
        if !r.bytes.is_empty() {
            return bad();
        }
        return Ok(Parsed { entries, facts: Vec::new(), same_build: false });
    }
    let id = r.u64()?;
    proof {
        assert(r.bytes@ =~= bytes@.subrange(bytes@.len() - r.bytes@.len(), bytes@.len() as int));
    }
    let all = read_facts::<U>(&mut r, count, Ghost(bytes@))?;
    if !r.bytes.is_empty() {
        return bad();
    }
    Ok(Parsed { entries, facts: all, same_build: id == build_id() })
}

/// A version 2 stream's one code: its record, its facts and whether this
/// build ([`build_id`]) wrote them ([`parse_one_as`]).
#[derive(Debug)]
pub struct One<'a> {
    /// The code record.
    pub entry: Entry<'a>,
    /// Its facts.
    pub facts: Facts<'a>,
    /// The stream's build id is this build's.
    pub same_build: bool,
}

/// What [`parse_all_as`] gives for the stream `s` when it holds one code
/// with facts: `o`'s record and facts.
pub open spec fn parsed_one<'a>(s: Seq<u8>, width: u32, o: One<'a>) -> bool {
    &&& s.len() >= HEADER_LEN && le64(s, 20) == s.len()
    &&& s.subrange(0, 8) == MAGIC@
    &&& le32(s, 8) == FACTS_VERSION
    &&& le32(s, 12) == width
    &&& le32(s, 16) == 1
    &&& (s[HEADER_LEN as int] == 0 || s[HEADER_LEN as int] == 1)
    &&& s.len() == HEADER_LEN + tables_len(s) + CODE_FIXED_LEN + o.entry.pattern@.len() + 8 + fact_len(o.facts)
    &&& within(s, o.entry.pattern@)
    &&& o.entry.pattern@.len() as int % width as int == 0
    &&& o.entry.options.spec_bits_defined()
    &&& o.entry.options.spec_literal_ok()
    &&& within(s, o.facts.names@)
    &&& o.facts.names@.len() as int % width as int == 0
}

/// [`parse_all_as`] for a version 2 stream of one code, the form
/// `pcre2_serialize_encode` writes for one code, without its two vectors:
/// `None` when the header is another version's or names another count
/// (parse it with [`parse_all_as`]). Its errors are [`parse_all_as`]'s for
/// the same stream.
pub fn parse_one_as<U: CodeUnit>(bytes: &[u8]) -> (r: Result<Option<One<'_>>, i32>)
    ensures
        r matches Ok(Some(o)) ==> parsed_one(bytes@, unit_width::<U>(), o),
        r matches Err(e) ==> parsed(bytes@, unit_width::<U>(), Err(e)),
{
    let mut r = Reader { bytes };
    let fixed = r.array::<HEADER_LEN>()?;
    let header = parse_header_as::<U>(&fixed)?;
    proof {
        assert(fixed@.subrange(0, 8) =~= bytes@.subrange(0, 8));
    }
    assert(le32(bytes@, 8) == header.version);
    assert(le32(bytes@, 12) == unit_width::<U>());
    assert(le32(bytes@, 16) == header.code_count);
    assert(le64(bytes@, 20) == header.total_len);
    if header.version != FACTS_VERSION || header.code_count != 1 {
        return Ok(None);
    }
    if header.total_len != bytes.len() as u64 {
        return bad();
    }
    let tables = match r.u8()? {
        0 => None,
        1 => Some(Arc::new(r.array::<TABLES_LENGTH>()?)),
        _ => return bad(),
    };
    assert(bytes@[HEADER_LEN as int] == 0 || bytes@[HEADER_LEN as int] == 1);
    assert(r.bytes@.len() + HEADER_LEN + tables_len(bytes@) == bytes@.len());
    proof {
        assert(r.bytes@ =~= bytes@.subrange(bytes@.len() - r.bytes@.len(), bytes@.len() as int));
    }
    let entry = read_record::<U>(&mut r, &tables, Ghost(bytes@))?;
    let id = r.u64()?;
    proof {
        assert(r.bytes@ =~= bytes@.subrange(bytes@.len() - r.bytes@.len(), bytes@.len() as int));
    }
    let facts = read_fact::<U>(&mut r, Ghost(bytes@))?;
    if !r.bytes.is_empty() {
        return bad();
    }
    Ok(Some(One { entry, facts, same_build: id == build_id() }))
}

/// The codes [`decode_as`] may return: a stream [`parse_as`] refuses, a
/// pattern that no longer compiles, or an allocation failure.
pub open spec fn decode_error(e: i32) -> bool {
    ||| e == codes::ERROR_BADSERIALIZEDDATA
    ||| e == codes::ERROR_BADMAGIC
    ||| e == codes::ERROR_BADMODE
    ||| e == codes::ERROR_NOMEMORY
}

/// Decodes an 8-bit stream ([`decode_as`]).
pub fn decode(bytes: &[u8], max: usize) -> (r: Result<Vec<Regex>, i32>)
    ensures
        r is Ok ==> bytes@.len() >= HEADER_LEN && le64(bytes@, 20) == bytes@.len(),
        r matches Ok(v) ==> v@.len() <= max && v@.len() <= le32(bytes@, 16),
        r matches Err(e) ==> decode_error(e),
{
    decode_as::<u8>(bytes, max)
}

/// An [`Entry::pattern`] as `U`'s code units: one unit per `width` bytes,
/// little-endian, a short last chunk read as if zero-padded. The
/// stream's width is `U`'s ([`parse_as`]), so every chunk is one whole
/// unit and none is refused; `decode_as`'s contract does not depend on
/// the units.
pub fn entry_units<U: CodeUnit>(pattern: &[u8]) -> (r: Result<Vec<U>, i32>)
    ensures
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY || e == codes::ERROR_BADSERIALIZEDDATA,
{
    let width = code_unit_width::<U>() as usize;
    let mut units = Vec::new();
    if vec_try_reserve_exact(&mut units, pattern.len() / width).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    // Each chunk in turn (a `pattern.chunks(width)` loop).
    let mut at: usize = 0;
    while at < pattern.len()
        invariant
            1 <= width <= 4,
            at <= pattern@.len(),
        decreases pattern@.len() - at,
    {
        let end = if pattern.len() - at < width { pattern.len() } else { at + width };
        let mut le = [0u8; 4];
        le[..end - at].copy_from_slice(&pattern[at..end]);
        let Some(unit) = U::from_value(u32_from_le(le)) else {
            return Err(codes::ERROR_BADSERIALIZEDDATA);
        };
        units.push(unit);
        at = end;
    }
    Ok(units)
}

/// Decodes a stream for `U`'s library and recompiles its first `max`
/// codes at that width (`pcre2_serialize_decode_8`, `_16`, `_32`). The
/// whole stream is checked ([`parse_as`]) first, so a stream of another
/// width is `PCRE2_ERROR_BADMODE`. A pattern that no longer compiles is
/// `PCRE2_ERROR_BADSERIALIZEDDATA`; an allocation failure is
/// `PCRE2_ERROR_NOMEMORY`. Every stream gets one of these or its codes
/// (`decode_error`).
pub fn decode_as<U: CodeUnit>(bytes: &[u8], max: usize) -> (r: Result<Vec<Regex<U>>, i32>)
    ensures
        r is Ok ==> bytes@.len() >= HEADER_LEN && le64(bytes@, 20) == bytes@.len(),
        r matches Ok(v) ==> v@.len() <= max && v@.len() <= le32(bytes@, 16),
        r matches Err(e) ==> decode_error(e),
{
    let entries = parse_as::<U>(bytes)?;
    let mut out = Vec::new();
    // At most `max` codes (an `entries.len().min(max)`).
    let n = if entries.len() <= max { entries.len() } else { max };
    vec_try_reserve_exact(&mut out, n).map_err(|_| -> (e: i32)
        ensures
            e == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })?;
    // The first `n` entries (an `entries.iter().take(n)` loop).
    let mut k = 0;
    while k < n
        invariant
            n <= entries@.len(),
            k <= n,
            out@.len() == k,
        decreases n - k,
    {
        // Always `Some` (`k < n <= entries.len()`); `get` keeps the
        // release build free of a bounds check.
        let Some(e) = entries.get(k) else {
            break;
        };
        let units = entry_units::<U>(e.pattern)?;
        match Regex::new(&units, &e.options) {
            Ok(re) => out.push(re),
            Err(CompileError {
                code: codes::ERROR_HEAP_FAILED,
                ..
            }) => return Err(codes::ERROR_NOMEMORY),
            Err(_) => return bad(),
        }
        k += 1;
    }
    Ok(out)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::options::{CASELESS, EXTRA_MATCH_WORD, MULTILINE, UTF};
    use crate::{MatchOptions, MatchState, MatchStatus};

    fn compile(pattern: &[u8], options: CompileOptions) -> Regex {
        match Regex::new(pattern, &options) {
            Ok(re) => re,
            Err(e) => panic!("compile {pattern:?}: {e:?}"),
        }
    }

    fn three() -> Vec<Regex> {
        vec![
            compile(b"a(b+)c", CompileOptions::with_options(CASELESS)),
            compile(
                "(\u{e9}+)|x".as_bytes(),
                CompileOptions {
                    extra_options: EXTRA_MATCH_WORD,
                    ..CompileOptions::with_options(UTF)
                },
            ),
            compile(
                b"^[0-9]+$",
                CompileOptions {
                    newline: 1, // PCRE2_NEWLINE_CR
                    parens_nest_limit: 10,
                    max_pattern_length: 100,
                    ..CompileOptions::with_options(MULTILINE)
                },
            ),
        ]
    }

    fn run(re: &Regex, subject: &[u8]) -> (MatchStatus, Vec<usize>) {
        let mut ov = vec![UNSET; 8];
        let mut st = MatchState::new();
        match re.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov) {
            Ok(o) => (o.status, ov),
            Err(e) => panic!("match: {e:?}"),
        }
    }

    fn stream() -> Vec<u8> {
        let res = three();
        let refs: Vec<&Regex> = res.iter().collect();
        encode(&refs).unwrap_or_default()
    }

    #[test]
    fn round_trip_matches_identically() {
        let res = three();
        let refs: Vec<&Regex> = res.iter().collect();
        let bytes = encode(&refs).unwrap_or_default();
        assert_eq!(&bytes[..8], &MAGIC);
        let back = decode(&bytes, usize::MAX).unwrap_or_default();
        assert_eq!(back.len(), 3);
        let subjects: [&[u8]; 7] = [
            b"xxABBBCxx",
            b"abc",
            "caf\u{e9}\u{e9} x".as_bytes(),
            b"y x y",
            b"zz\r123\rzz",
            b"123",
            b"",
        ];
        for (a, b) in res.iter().zip(&back) {
            assert_eq!(a.pattern(), b.pattern());
            assert_eq!(a.options(), b.options());
            assert_eq!(a.info(), b.info());
            for s in subjects {
                assert_eq!(run(a, s), run(b, s), "{:?} on {s:?}", a.pattern());
            }
        }
        assert_eq!(run(&back[0], b"xxABBBCxx").1[..4], [2, 7, 3, 6]);
        // Asking for fewer codes decodes only those.
        assert_eq!(decode(&bytes, 1).map(|v| v.len()), Ok(1));
        assert_eq!(
            parse_header(bytes[..HEADER_LEN].try_into().unwrap_or(&[0; HEADER_LEN])),
            Ok(Header {
                version: FORMAT_VERSION,
                code_count: 3,
                total_len: bytes.len() as u64,
            })
        );
    }

    #[test]
    fn custom_tables_travel_with_the_stream() {
        let mut t = DEFAULT_TABLES;
        // A tables block that lower-cases 'Z' to 'q'.
        t[usize::from(b'Z')] = b'q';
        let options = CompileOptions {
            tables: Some(Arc::new(t)),
            ..CompileOptions::default()
        };
        let a = compile(b"q", options.clone());
        let b = compile(b"x+", options);
        let bytes = encode(&[&a, &b]).unwrap_or_default();
        assert_eq!(
            bytes.len(),
            HEADER_LEN + 1 + TABLES_LENGTH + 2 * CODE_FIXED_LEN + 3
        );
        let back = decode(&bytes, 2).unwrap_or_default();
        assert_eq!(back[0].options().tables.as_deref(), Some(&t));
        // Default tables are one byte, whether built in or copied.
        let c = compile(b"q", CompileOptions::default());
        let d = compile(
            b"r",
            CompileOptions {
                tables: Some(Arc::new(DEFAULT_TABLES)),
                ..CompileOptions::default()
            },
        );
        let bytes = encode(&[&c, &d]).unwrap_or_default();
        assert_eq!(bytes[HEADER_LEN], 0);
        assert_eq!(bytes.len(), HEADER_LEN + 1 + 2 * CODE_FIXED_LEN + 2);
    }

    // Negative: codes with different tables are refused, as is an empty
    // list.
    #[test]
    fn encode_refuses_mixed_tables_and_no_codes() {
        let mut t = DEFAULT_TABLES;
        t[0] = 1;
        let a = compile(b"a", CompileOptions::default());
        let b = compile(
            b"b",
            CompileOptions {
                tables: Some(Arc::new(t)),
                ..CompileOptions::default()
            },
        );
        assert_eq!(encode(&[&a, &b]), Err(codes::ERROR_MIXEDTABLES));
        assert_eq!(encode(&[]), Err(codes::ERROR_BADDATA));
    }

    // Negative: every truncation of a stream is refused and never read
    // past its end, whether or not the length field is fixed up to match.
    #[test]
    fn truncation_at_every_byte_is_refused() {
        let bytes = stream();
        for k in 0..bytes.len() {
            let cut = &bytes[..k];
            assert!(parse(cut).is_err(), "prefix of {k} bytes parsed");
            assert!(decode(cut, usize::MAX).is_err());
            if k >= HEADER_LEN {
                let mut fixed = cut.to_vec();
                fixed[20..28].copy_from_slice(&(k as u64).to_le_bytes());
                assert_eq!(
                    decode(&fixed, usize::MAX).err(),
                    Some(codes::ERROR_BADSERIALIZEDDATA),
                    "prefix of {k} bytes with its length fixed"
                );
            }
        }
        // Trailing bytes are refused as well.
        let mut long = bytes;
        long.push(0);
        assert!(parse(&long).is_err());
        let n = long.len() as u64;
        long[20..28].copy_from_slice(&n.to_le_bytes());
        assert_eq!(parse(&long).err(), Some(codes::ERROR_BADSERIALIZEDDATA));
    }

    // stream_within_as takes exactly the declared stream out of a longer
    // buffer, which then decodes as the stream does.
    #[test]
    fn stream_within_takes_the_declared_stream() {
        let bytes = stream();
        let mut buf = bytes.clone();
        buf.extend_from_slice(b"trailing");
        assert_eq!(stream_within_as::<u8>(&buf), Ok(&bytes[..]));
        assert_eq!(stream_within_as::<u8>(&bytes), Ok(&bytes[..]));
        let within = stream_within_as::<u8>(&buf).unwrap_or_default();
        assert_eq!(decode(within, usize::MAX).map(|v| v.len()), Ok(3));
    }

    // Negative: a buffer shorter than the length its header declares is
    // refused, as is a declared length past the buffer up to u64::MAX; a
    // foreign magic word is BADMAGIC and another width BADMODE.
    #[test]
    fn stream_within_refuses_a_header_past_the_buffer() {
        let bytes = stream();
        for k in 0..bytes.len() {
            assert!(stream_within_as::<u8>(&bytes[..k]).is_err(), "{k}");
        }
        for declared in [bytes.len() as u64 + 1, isize::MAX as u64 + 1, u64::MAX] {
            let mut b = bytes.clone();
            b[20..28].copy_from_slice(&declared.to_le_bytes());
            assert_eq!(
                stream_within_as::<u8>(&b),
                Err(codes::ERROR_BADSERIALIZEDDATA),
                "{declared}"
            );
        }
        assert_eq!(
            stream_within_as::<u8>(&UPSTREAM_HEADER[..8]),
            Err(codes::ERROR_BADMAGIC)
        );
        assert_eq!(stream_within_as::<u16>(&bytes), Err(codes::ERROR_BADMODE));
    }

    fn with_count(count: u32) -> Vec<u8> {
        let mut b = stream();
        b[16..20].copy_from_slice(&count.to_le_bytes());
        b
    }

    // Negative: a code count of 0, 2^31 or more than the stream can hold
    // is refused before anything is allocated.
    #[test]
    fn code_counts_are_bounded() {
        for count in [0, 1 << 31, u32::MAX] {
            let b = with_count(count);
            let h: &[u8; HEADER_LEN] = b[..HEADER_LEN].try_into().unwrap_or(&[0; HEADER_LEN]);
            assert_eq!(parse_header(h), Err(codes::ERROR_BADSERIALIZEDDATA));
            assert_eq!(
                decode(&b, usize::MAX).err(),
                Some(codes::ERROR_BADSERIALIZEDDATA)
            );
        }
        // Fits in an int32 but not in the bytes: refused by size, not by
        // trying to allocate 2^31 - 1 records.
        let b = with_count(i32::MAX.unsigned_abs());
        assert_eq!(parse(&b).err(), Some(codes::ERROR_BADSERIALIZEDDATA));
        // One more record than present runs out of bytes.
        assert_eq!(
            parse(&with_count(4)).err(),
            Some(codes::ERROR_BADSERIALIZEDDATA)
        );
    }

    /// The header of a real libpcre2 10.49 8-bit stream on a 64-bit
    /// little-endian host: `SERIALIZED_DATA_MAGIC`, `_VERSION` (10 | 49 <<
    /// 16), `_CONFIG` (1 | 8 << 8 | 2 << 16) and one code, each a native
    /// `uint32_t` (`pcre2_serialize.c`). `tests/abi/serialize.c` feeds a
    /// stream from Wolfi's libpcre2 itself.
    const UPSTREAM_HEADER: [u8; 16] = [
        0x53, 0x32, 0x52, 0x50, 0x0a, 0x00, 0x31, 0x00, 0x01, 0x08, 0x02, 0x00, 0x01, 0x00, 0x00,
        0x00,
    ];

    // Negative: a libpcre2 stream is BADMAGIC, another format version or
    // width is BADMODE, and other corruption is BADSERIALIZEDDATA.
    #[test]
    fn foreign_and_corrupt_streams() {
        let mut up = UPSTREAM_HEADER.to_vec();
        up.resize(2000, 0);
        assert_eq!(parse(&up).err(), Some(codes::ERROR_BADMAGIC));
        assert_eq!(
            check_magic(up[..8].try_into().unwrap_or(&[0; 8])),
            Err(codes::ERROR_BADMAGIC)
        );
        let good = stream();
        let corrupt = |at: usize, v: u8| {
            let mut b = good.clone();
            b[at] = v;
            decode(&b, usize::MAX).err()
        };
        assert_eq!(corrupt(0, b'P'), Some(codes::ERROR_BADMAGIC));
        assert_eq!(corrupt(8, 3), Some(codes::ERROR_BADMODE));
        assert_eq!(corrupt(12, 2), Some(codes::ERROR_BADMODE));
        assert_eq!(corrupt(HEADER_LEN, 2), Some(codes::ERROR_BADSERIALIZEDDATA));
        // An undefined option bit (0x1000_0000) in the first record.
        assert_eq!(
            corrupt(HEADER_LEN + 4, 0x10),
            Some(codes::ERROR_BADSERIALIZEDDATA)
        );
        // A pattern that does not compile: "a(b+)c" becomes "a(b+(c".
        let at = good
            .windows(6)
            .position(|w| w == b"a(b+)c")
            .unwrap_or_default();
        assert_eq!(corrupt(at + 4, b'('), Some(codes::ERROR_BADSERIALIZEDDATA));
        // A pattern length that runs past the end.
        let mut b = good.clone();
        let len_at = HEADER_LEN + 1 + CODE_FIXED_LEN - 8;
        b[len_at..len_at + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(parse(&b).err(), Some(codes::ERROR_BADSERIALIZEDDATA));
    }

    // A version 2 stream carries each code's facts, which this build's
    // parse returns, and decodes as version 1 does.
    #[test]
    fn facts_travel_in_version_2() {
        let res = three();
        let named = compile(b"(?<y>a)(?<x>b)?c", CompileOptions::default());
        let mut refs: Vec<&Regex> = res.iter().collect();
        refs.push(&named);
        let bytes = encode_facts_as(&refs).unwrap_or_default();
        assert_eq!(bytes[8..12], FACTS_VERSION.to_le_bytes());
        let v1 = encode(&refs).unwrap_or_default();
        assert_eq!(bytes[12..20], v1[12..20]);
        assert_eq!(bytes[HEADER_LEN..v1.len()], v1[HEADER_LEN..]);
        let p = parse_all_as::<u8>(&bytes).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(p.entries.len(), 4);
        assert_eq!(p.facts.len(), 4);
        for (re, f) in refs.iter().zip(&p.facts) {
            assert_eq!(f.capture_count, re.capture_count());
            assert_eq!(f.names, re.name_table());
            assert_eq!(f.bitmap, re.info_current().first_bitmap);
        }
        // Each record's one-code stream is the one its compile writes.
        for (re, e) in refs.iter().zip(&p.entries) {
            assert_eq!(single_stream_as::<u8>(e), encode(&[re]));
        }
        let back = decode(&bytes, usize::MAX).unwrap_or_default();
        assert_eq!(back.len(), 4);
        assert_eq!(run(&back[0], b"xxABBBCxx").1[..4], [2, 7, 3, 6]);
    }

    // A version 2 stream of codes with custom tables: each record's
    // one-code stream carries the tables block, as its compile's does.
    #[test]
    fn custom_tables_travel_in_version_2() {
        let mut t = DEFAULT_TABLES;
        // A tables block that lower-cases 'Z' to 'q'.
        t[usize::from(b'Z')] = b'q';
        let options = CompileOptions {
            tables: Some(Arc::new(t)),
            ..CompileOptions::default()
        };
        let a = compile(b"q", options.clone());
        let b = compile(b"(?<n>x)+", options);
        let refs = [&a, &b];
        let bytes = encode_facts_as(&refs).unwrap_or_default();
        let p = parse_all_as::<u8>(&bytes).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(p.entries.len(), 2);
        for (re, e) in refs.iter().zip(&p.entries) {
            let one = single_stream_as::<u8>(e).unwrap_or_default();
            assert_eq!(one[HEADER_LEN], 1);
            assert_eq!(one[HEADER_LEN + 1..HEADER_LEN + 1 + TABLES_LENGTH], t);
            assert_eq!(Ok(one), encode(&[re]));
        }
    }

    // Negative: facts another build wrote are not this build's; a truncated or
    // padded version 2 stream, or a bad bitmap flag, is refused.
    #[test]
    fn version_2_facts_are_checked() {
        let res = three();
        let refs: Vec<&Regex> = res.iter().collect();
        let bytes = encode_facts_as(&refs).unwrap_or_default();
        let v1_len = encode(&refs).unwrap_or_default().len();
        let mut other = bytes.clone();
        other[v1_len] ^= 1;
        let p = parse_all_as::<u8>(&other).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(
            (p.entries.len(), p.facts.len(), p.same_build),
            (3, 3, false)
        );
        let p = parse_all_as::<u8>(&bytes).unwrap_or_else(|e| panic!("{e}"));
        assert!(p.same_build);
        for k in 0..bytes.len() {
            let mut cut = bytes[..k].to_vec();
            if k >= HEADER_LEN {
                cut[20..28].copy_from_slice(&(k as u64).to_le_bytes());
            }
            assert!(parse_all_as::<u8>(&cut).is_err(), "prefix of {k} bytes");
        }
        let mut long = bytes.clone();
        long.push(0);
        let n = long.len() as u64;
        long[20..28].copy_from_slice(&n.to_le_bytes());
        assert_eq!(parse(&long).err(), Some(codes::ERROR_BADSERIALIZEDDATA));
        // The first code's bitmap flag: after the build id, the capture
        // count and an empty name table.
        let flag = v1_len + 8 + 4 + 8;
        assert!(bytes[flag] <= 1);
        let mut bad_flag = bytes;
        bad_flag[flag] = 2;
        assert_eq!(parse(&bad_flag).err(), Some(codes::ERROR_BADSERIALIZEDDATA));
    }

    // A one-code version 2 stream parses as parse_all_as parses it, with
    // the same errors for every prefix and a padded stream; another
    // count or version is left to parse_all_as.
    #[test]
    fn one_code_streams_parse_as_all() {
        let mut t = DEFAULT_TABLES;
        t[usize::from(b'Z')] = b'q';
        let custom = CompileOptions {
            tables: Some(Arc::new(t)),
            ..CompileOptions::default()
        };
        let res = [
            compile(
                b"/usr/lib/systemd/system/[^/]*\\.service",
                CompileOptions::default(),
            ),
            compile(b"(?<y>a)(?<x>b)?[cd]", CompileOptions::default()),
            compile(b"(?<n>x)+", custom),
        ];
        for re in &res {
            let bytes = encode_facts_as(&[re]).unwrap_or_default();
            let all = parse_all_as::<u8>(&bytes).unwrap_or_else(|e| panic!("{e}"));
            let one = parse_one_as::<u8>(&bytes)
                .unwrap_or_else(|e| panic!("{e}"))
                .unwrap_or_else(|| panic!("a one-code version 2 stream"));
            assert_eq!(one.entry, all.entries[0]);
            assert_eq!(one.facts, all.facts[0]);
            assert_eq!(one.same_build, all.same_build);
            assert!(one.same_build);
            // Its pieces are its one-code stream.
            let (size, tables) = single_stream_len_as::<u8>(&one.entry).unwrap_or_default();
            let mut pieces = single_head_as::<u8>(size, tables).to_vec();
            if tables {
                pieces.extend_from_slice(single_tables(&one.entry));
            }
            pieces.extend_from_slice(&single_record_as::<u8>(&one.entry));
            pieces.extend_from_slice(one.entry.pattern);
            assert_eq!(Ok(pieces), encode(&[re]));
            for k in 0..bytes.len() {
                let mut cut = bytes[..k].to_vec();
                if k >= HEADER_LEN {
                    cut[20..28].copy_from_slice(&(k as u64).to_le_bytes());
                }
                let e = parse_all_as::<u8>(&cut).err();
                assert!(e.is_some(), "prefix of {k} bytes");
                assert_eq!(parse_one_as::<u8>(&cut).err(), e, "prefix of {k} bytes");
            }
            let mut long = bytes.clone();
            long.push(0);
            let n = long.len() as u64;
            long[20..28].copy_from_slice(&n.to_le_bytes());
            assert_eq!(
                parse_one_as::<u8>(&long).err(),
                Some(codes::ERROR_BADSERIALIZEDDATA)
            );
        }
        let refs: Vec<&Regex> = res.iter().take(2).collect();
        let two = encode_facts_as(&refs).unwrap_or_default();
        assert!(matches!(parse_one_as::<u8>(&two), Ok(None)));
        let v1 = encode(&[&res[0]]).unwrap_or_default();
        assert!(matches!(parse_one_as::<u8>(&v1), Ok(None)));
    }
}
