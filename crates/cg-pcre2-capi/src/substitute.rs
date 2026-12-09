//! `pcre2_substitute` and `pcre2_next_match` (design 4.5), at every
//! code-unit width (design 4.9 rule 7).
//!
//! The replacement language and the global loop are the engine's
//! ([`cg_pcre2::substitute`]); this module does upstream's argument checks,
//! supplies the match data as the engine's [`Matcher`], wraps the C
//! callouts, and hands the engine the caller's buffer as a slice of the
//! length `*blength` declares, so nothing is written past it. Strings,
//! lengths and offsets, the buffer and the callout blocks are in code
//! units of the width.

use core::ffi::{c_int, c_void};
use core::ops::Range;
use core::ptr;
use std::sync::Arc;

use cg_pcre2::codes;
use cg_pcre2::options::{COPY_MATCHED_SUBJECT, NO_UTF_CHECK, PUBLIC_MATCH_OPTIONS, UTF};
use cg_pcre2::substitute::{
    self as engine, CalloutBlock, Callouts, CaseInput, Matcher, Next, Request, SUBSTITUTE_MATCHED,
    SUBSTITUTE_OPTIONS,
};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{MatchOptions, Regex};

use crate::code::{CCode, Code, RegistryKey, mode_in};
use crate::context::{CalloutHook, CaseCalloutPtr, MatchContext, NO_CALLOUT};
use crate::matching::{MatchCall, MatchData, Subject};
use crate::object::{self, CObj, CSized, CSubject, CWhere, Object};
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard};
use vstd::prelude::*;

/// `pcre2_substitute_callout_block` of code units `U`, as `pcre2.h` lays
/// it out.
#[repr(C)]
#[derive(Debug)]
struct SubstituteCalloutBlock<U> {
    version: u32,
    input: *const U,
    output: *const U,
    output_offsets: [Pcre2Size; 2],
    ovector: *mut Pcre2Size,
    oveccount: u32,
    subscount: u32,
}

verus! {

/// The match data as the engine's matcher: each match is a `pcre2_match`
/// call recorded in the block. Verified (CX1): each match keeps
/// `run_with_callout`'s `requires`, so its ovector pairs are unset or
/// inside the subject.
#[verifier::reject_recursive_types(U)]
struct DataMatcher<'a, U: Unit> {
    md: &'a mut MatchData<U>,
    regex: &'a Arc<Regex<U>>,
    /// How a match call finds the code object `regex` is from (`None` for a
    /// bytewise copy), which each match records with the pattern, as
    /// `pcre2_match` would.
    key: Option<RegistryKey>,
    subject: &'a [U],
    subject_ptr: *const U,
    limits: MatchOptions,
    /// The match context's callout (`pcre2_set_callout`), which each match
    /// calls as `pcre2_match` would.
    callout: CalloutHook,
}

impl<U: Unit> Matcher<U> for DataMatcher<'_, U> {
    fn run(&mut self, start: usize, options: u32) -> i32 {
        // The engine passes the caller's bits that are not substitute
        // options. Upstream's `pcre2_substitute` hands them to
        // `pcre2_match`, which refuses any bit outside
        // `PUBLIC_MATCH_OPTIONS` before it writes the match data, so the
        // block keeps the previous match's start and mark (#1752); the
        // DFA's bit ([`crate::matching::BY_DFA`]) is one of them (#1749).
        // Refusing them here also keeps `run_with_callout`'s `requires`,
        // which the second test states (it is outside the first's mask,
        // whose value the proof does not see across the crates).
        if options & !PUBLIC_MATCH_OPTIONS != 0 || options & crate::matching::BY_DFA != 0 {
            return codes::ERROR_BADOPTION;
        }
        // As `pcre2_match` before its routes (#1807).
        crate::matching::before_engine(&mut *self.md, self.regex);
        crate::matching::engine_hook();
        let call = MatchCall {
            md: &mut *self.md,
            regex: Arc::clone(self.regex),
            subject: self.subject,
            subject_ptr: self.subject_ptr,
            start,
            options,
            header: None,
        };
        let rc = call.run_with_callout(
            &MatchOptions {
                options,
                ..self.limits
            },
            self.callout,
        );
        self.md.code_key = self.key;
        rc
    }

    fn ovector(&self) -> &[usize] {
        self.md.ovector.as_slice()
    }

    fn mark(&self) -> Option<&[U]> {
        mark_of(self.regex, self.md.mark)
    }
}

/// The mark name a match data block's mark pointer refers to: it points
/// into the pattern's mark table. Addresses only: a mark into another
/// pattern's table, even a freed one, is `None` and is never read
/// (`record_match`, `MatchCall::fail`, #1766).
pub(crate) fn mark_of<U: Unit>(regex: &Regex<U>, mark: *const U) -> (r: Option<&[U]>)
    ensures
        mark@.addr == 0 ==> r is None,
{
    if mark.is_null() {
        return None;
    }
    let table = regex.mark_table();
    let bytes = mark.addr().checked_sub(table.as_ptr().addr())?;
    proof {
        U::lemma_size();
    }
    if bytes % size_of::<U>() != 0 {
        return None;
    }
    regex.mark(bytes / size_of::<U>())
}

} // verus!

verus! {

/// The match context's case callout and its data
/// (`pcre2_set_substitute_case_callout`).
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
struct CaseHook<U> {
    f: CaseCalloutPtr<U>,
    data: *mut c_void,
}

/// Calls a C case callout with the engine's buffers ([`case_call_in`]).
fn case_call<U>(
    f: CaseCalloutPtr<U>,
    data: *mut c_void,
    buf: &mut [U],
    input: CaseInput<'_, U>,
    output: Range<usize>,
    to_case: c_int,
) -> (r: usize)
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    case_call_in(&CaseHook { f, data }, buf, input, output, to_case)
}

/// Calls the C case callout on ranges inside `buf`: the output at
/// `output`, the input in place in `buf` or in its own copy, with
/// cancellation disabled (design 5.3 rule 9).
///
/// Trusted (S-cb6): a call through the caller's function, with its data,
/// as upstream's case callout contract allows: it reads the input's units
/// and writes at most `output.len()` units at the output, both inside
/// `buf` (the preconditions) or the input copy.
///
/// # Safety
///
/// `output` and an in-place input lie inside `buf`, and `hook` holds the
/// caller's case callout and its data.
#[verifier::external_body]
#[inline(always)]
unsafe fn call_case_fn<U>(hook: &CaseHook<U>, buf: &mut [U], input: CaseInput<'_, U>, output: Range<usize>, to_case: c_int) -> (r: usize)
    requires
        output.start <= output.end <= old(buf)@.len(),
        input matches CaseInput::InPlace { start, len } ==> start + len <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let base = buf.as_mut_ptr();
    let (in_ptr, in_len) = match input {
        CaseInput::InPlace { start, len: n } => (base.wrapping_add(start).cast_const(), n),
        CaseInput::Copy(units) => (units.as_ptr(), units.len()),
    };
    let out_ptr = base.wrapping_add(output.start);
    crate::cancel::call_back(|| {
        // SAFETY: upstream's case callout contract: it reads `in_len`
        // units at `in_ptr` and writes at most `output.len()` units at
        // `out_ptr`; both ranges are inside `buf` (the preconditions) or
        // the input copy, which stay valid and otherwise unused for the
        // call.
        unsafe { (hook.f.0)(in_ptr, in_len, out_ptr, output.len(), to_case, hook.data) }
    })
}

/// Calls a C case callout with the engine's buffers: the output range of
/// `buf`, and the input in place in `buf` or in its own copy. In-place
/// input may overlap the output, as upstream documents. Ranges outside
/// `buf` (which the engine never passes) fail the call instead, with
/// `buf` untouched.
fn case_call_in<U>(hook: &CaseHook<U>, buf: &mut [U], input: CaseInput<'_, U>, output: Range<usize>, to_case: c_int) -> (r: usize)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        output.start > output.end || output.end > old(buf)@.len() ==> r == usize::MAX && final(buf)@ == old(buf)@,
        (input matches CaseInput::InPlace { start, len } && start + len > old(buf)@.len()) ==> r == usize::MAX
            && final(buf)@ == old(buf)@,
{
    let len = buf.len();
    if output.start > output.end || output.end > len {
        return usize::MAX;
    }
    if let CaseInput::InPlace { start, len: n } = input {
        match start.checked_add(n) {
            Some(end) => {
                if end > len {
                    return usize::MAX;
                }
            },
            None => return usize::MAX,
        }
    }
    // SAFETY: both ranges were checked to lie inside `buf` just above.
    unsafe { call_case_fn(hook, buf, input, output, to_case) }
}

} // verus!

verus! {

/// A (pointer, length) string argument: NULL is the empty string only with
/// length 0; `PCRE2_ZERO_TERMINATED` measures it.
///
/// # Safety
///
/// `s` is the token of the string at `p` ([`object::c_subject`]'s
/// contract), and the slice lives no longer than the token's borrow.
unsafe fn string_arg_in<U: Unit>(p: *const U, len: Pcre2Size, Tracked(s): Tracked<&CSubject<U>>) -> (r: Result<&[U], c_int>)
    requires
        s.ptr() == p,
        s.len() == len,
    ensures
        p@.addr == 0 && len == 0 ==> (r matches Ok(v) && v@.len() == 0),
        p@.addr == 0 && len != 0 ==> (r matches Err(e) && e == codes::ERROR_NULL),
        r matches Ok(v) ==> (p@.addr != 0 && len != PCRE2_UNSET ==> v@.len() == len),
        r matches Err(e) ==> e == codes::ERROR_NULL || e == codes::ERROR_BADDATA,
{
    if p.is_null() {
        return if len == 0 {
            Ok(&[])
        } else {
            Err(codes::ERROR_NULL)
        };
    }
    if len == PCRE2_UNSET {
        // SAFETY: the token's contract: zero-terminated, not NULL.
        return Ok(unsafe { object::c_subject_units(p, Tracked(s)) });
    }
    if width::byte_len::<U>(len).is_none() {
        // No buffer is that long.
        return Err(codes::ERROR_BADDATA);
    }
    // SAFETY: the token's contract: `len` readable units at `p` (not
    // NULL), spanning at most isize::MAX bytes (checked above).
    Ok(unsafe { object::c_subject_slice(p, len, Tracked(s)) })
}

/// The subject the match data recorded, with its length in code units.
fn recorded_subject<U: Unit>(md: &MatchData<U>) -> (r: (*const U, usize))
    ensures
        md.subject is None ==> r.0@.addr == 0 && r.1 == 0,
        md.subject matches Subject::Borrowed { ptr, len } ==> r == (ptr, len),
        md.subject matches Subject::Owned(b) ==> r.1 == b@.len(),
{
    match &md.subject {
        Subject::None => (ptr::null(), 0),
        Subject::Borrowed { ptr, len } => (*ptr, *len),
        Subject::Owned(b) => (b.as_ptr(), b.len()),
    }
}

/// Whether two `Arc`s point to the same pattern (`Arc::ptr_eq`).
///
/// Trusted (S-cf3): `Arc::ptr_eq`, which vstd does not specify.
#[verifier::external_body]
#[inline(always)]
fn same_pattern<U: CodeUnit>(a: &Arc<Regex<U>>, b: &Arc<Regex<U>>) -> bool {
    Arc::ptr_eq(a, b)
}

/// `*a == *b`, against vstd's contract for `==` on slices and
/// `CodeUnit::lemma_eq_spec`.
#[inline(always)]
fn same_units<U: Unit>(a: &[U], b: &[U]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    proof {
        U::lemma_eq_spec();
    }
    let r = *a == *b;
    proof {
        if r {
            assert(a@ =~= b@);
        }
    }
    r
}

// cg-pcre2's substitute option bits, outside `verus!`; their value is not
// stated (S-cc2).
#[verifier::external_body]
const SUBSTITUTE_OPTION_BITS: u32 = SUBSTITUTE_OPTIONS;

/// Upstream's checks for `PCRE2_SUBSTITUTE_MATCHED`, in its order: the
/// match in `md` must be a successful (or no-) match, not the DFA's, of
/// the same pattern, subject, start offset and options. The pattern is the
/// code object at `code_addr` with its compiled pattern `regex`.
fn check_existing<U: Unit>(
    md: &MatchData<U>,
    code_addr: usize,
    regex: &Arc<Regex<U>>,
    subject: &[U],
    subject_ptr: *const U,
    start_offset: usize,
    options: u32,
) -> (r: Result<(), c_int>)
    ensures
        md.rc < 0 && md.rc != codes::ERROR_NOMATCH ==> r == Err::<(), c_int>(md.rc),
        !(md.rc < 0 && md.rc != codes::ERROR_NOMATCH) && md.options & crate::matching::BY_DFA != 0 ==> r == Err::<(), c_int>(codes::ERROR_DFA_UFUNC),
        !(md.rc < 0 && md.rc != codes::ERROR_NOMATCH) && md.options & crate::matching::BY_DFA == 0 && md.code is None ==> r == Err::<(), c_int>(
            codes::ERROR_DIFFSUBSPATTERN,
        ),
        !(md.rc < 0 && md.rc != codes::ERROR_NOMATCH) && md.options & crate::matching::BY_DFA == 0 && (md.code_key matches Some(k)
            && crate::code::spec_key_addr(k) != code_addr) ==> r == Err::<(), c_int>(codes::ERROR_DIFFSUBSPATTERN),
        r is Ok ==> start_offset == md.start_offset,
{
    if md.rc < 0 && md.rc != codes::ERROR_NOMATCH {
        return Err(md.rc);
    }
    if md.options & crate::matching::BY_DFA != 0 {
        return Err(codes::ERROR_DFA_UFUNC);
    }
    // The compile cache gives separately compiled code objects one
    // pattern, so the code object is compared too: its address, from the
    // key of a match through the registry. A match through a bytewise copy
    // has no key, and only its pattern is compared (ABI-010).
    let same_object = match &md.code_key {
        Some(k) => crate::code::key_addr(k) == code_addr,
        None => true,
    };
    let same_code = same_object && match &md.code {
        Some(c) => same_pattern(c, regex),
        None => false,
    };
    if !same_code {
        return Err(codes::ERROR_DIFFSUBSPATTERN);
    }
    let (recorded, len) = recorded_subject(md);
    let same = match &md.subject {
        // A copied subject cannot be compared by address.
        Subject::Owned(copy) => subject.is_empty() || same_units(copy, subject),
        _ => recorded == subject_ptr,
    };
    if subject.len() != len || !same {
        return Err(codes::ERROR_DIFFSUBSSUBJECT);
    }
    if start_offset != md.start_offset {
        return Err(codes::ERROR_DIFFSUBSOFFSET);
    }
    if options & !(SUBSTITUTE_OPTION_BITS | NO_UTF_CHECK) != md.options & !NO_UTF_CHECK {
        return Err(codes::ERROR_DIFFSUBSOPTIONS);
    }
    Ok(())
}

/// A private match data block with `pairs` pairs (upstream creates one
/// when the caller passes none, and copies the caller's for
/// `PCRE2_SUBSTITUTE_MATCHED`). It never reaches C, so it is on Rust's
/// allocator (design 5.3 rule 8).
fn private_block<U: Unit>(pairs: usize) -> (r: Result<MatchData<U>, c_int>)
    where MatchData<U>: Object,
    ensures
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
        r matches Ok(md) ==> md.ovector@.len() == 2 * (if pairs < 1 { 1 } else { pairs as int }),
{
    match MatchData::new(if pairs < 1 { 1 } else { pairs }, crate::context::DEFAULT_MEMCTL) {
        Some(md) => Ok(md),
        None => Err(codes::ERROR_NOMEMORY),
    }
}

} // verus!

verus! {

/// The first `n` entries of `src` into `dst`
/// (`dst[..n].copy_from_slice(&src[..n])`).
///
/// Trusted (S-cf3): `copy_from_slice` of two range borrows. vstd
/// specifies `copy_from_slice` itself (`std_specs/slice.rs`), so what
/// this seam still takes on trust is the two range borrows.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn copy_prefix(dst: &mut [Pcre2Size], src: &[Pcre2Size], n: usize)
    requires
        n <= old(dst)@.len(),
        n <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    dst[..n].copy_from_slice(&src[..n]);
}

/// The match data block the engine records its matches in, for
/// `PCRE2_SUBSTITUTE_MATCHED`: a private copy of the caller's match (its
/// pairs for the pattern's groups, its mark and its return code), so the
/// caller's block is unchanged by later matches.
fn existing_copy<U: Unit>(md: &MatchData<U>, groups: u32) -> (r: Result<MatchData<U>, c_int>)
    where MatchData<U>: Object,
    ensures
        r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
        r matches Ok(c) ==> c.rc == md.rc && c.mark == md.mark,
{
    let mut copy = private_block(md.ovector.len() / 2)?;
    let pairs = (groups as usize).saturating_add(1);
    let wanted = pairs.saturating_mul(2);
    let n = if wanted < md.ovector.len() { wanted } else { md.ovector.len() };
    // A block's ovector holds whole pairs, so the copy has room for all
    // of `md`'s; the bound only makes that explicit.
    let n = if n < copy.ovector.len() { n } else { copy.ovector.len() };
    copy_prefix(copy.ovector.as_mut_slice(), md.ovector.as_slice(), n);
    copy.mark = md.mark;
    copy.rc = md.rc;
    Ok(copy)
}

/// Runs the substitution engine over `target` with the match context's
/// callouts.
///
/// Trusted (S-cf3): cg-pcre2's engine, through closures that hold the C
/// callouts' function pointers, which Verus does not support. The
/// substitute callout gets a copy of the ovector, since its block declares
/// it writable; `Err` is `PCRE2_ERROR_NOMEMORY` for that copy.
#[verifier::external_body]
#[allow(clippy::too_many_arguments)]
fn run_engine<U: Unit>(
    regex: &Arc<Regex<U>>,
    subject: &[U],
    subject_ptr: *const U,
    start_offset: usize,
    options: u32,
    replacement: &[U],
    existing: Option<c_int>,
    buffer: &mut [U],
    target: &mut MatchData<U>,
    key: Option<RegistryKey>,
    limits: MatchOptions,
    mcontext: Option<&MatchContext<U>>,
) -> Result<engine::Substituted, c_int> {
    let mut ovector_copy: Vec<Pcre2Size> = Vec::new();
    ovector_copy
        .try_reserve_exact(target.ovector.len())
        .map_err(|_| codes::ERROR_NOMEMORY)?;
    let (sub_fn, sub_data) = mcontext.map_or((None, ptr::null_mut()), |c| c.substitute_callout());
    let (case_fn, case_data) = mcontext.map_or((None, ptr::null_mut()), |c| c.substitute_case_callout());
    let mut sub_callout = sub_fn.map(|f| {
        move |b: &CalloutBlock<'_, U>| -> i32 {
            // `b.ovector` is the match data's (`DataMatcher::ovector`),
            // which the room reserved above holds, so this neither
            // allocates nor fails. Were it longer, the growth would be
            // fallible and not an abort (verus/theorems/HL2.md).
            if !object::vec_refill(&mut ovector_copy, b.ovector) {
                return codes::ERROR_NOMEMORY;
            }
            let mut block = SubstituteCalloutBlock {
                version: 0,
                input: b.input.as_ptr(),
                output: b.output.as_ptr(),
                output_offsets: b.output_offsets,
                ovector: ovector_copy.as_mut_ptr(),
                oveccount: b.oveccount,
                subscount: b.subscount,
            };
            // Cancellation disabled: design 5.3 rule 9.
            crate::cancel::call_back(|| {
                // SAFETY: upstream's callout contract: the block and the
                // memory it points to are valid for the call (the input,
                // the output written so far and the ovector copy), and the
                // data pointer is the caller's own.
                unsafe { (f.0)((&raw mut block).cast::<c_void>(), sub_data) }
            })
        }
    });
    let mut case_callout = case_fn.map(|f| {
        move |buf: &mut [U], input: CaseInput<'_, U>, output: Range<usize>, to_case: i32| {
            case_call(f, case_data, buf, input, output, to_case)
        }
    });
    let mut callouts = Callouts::default();
    if let Some(f) = sub_callout.as_mut() {
        callouts.substitute = Some(f);
    }
    if let Some(f) = case_callout.as_mut() {
        callouts.case = Some(f);
    }
    let mut matcher = DataMatcher {
        md: target,
        regex,
        key,
        subject,
        subject_ptr,
        limits,
        callout: match mcontext {
            Some(c) => c.callout_hook(),
            None => NO_CALLOUT,
        },
    };
    let request = Request {
        subject,
        start_offset,
        options,
        replacement,
        existing,
    };
    Ok(engine::substitute(regex, &request, buffer, &mut matcher, &mut callouts))
}

// cg-pcre2's replacement-only and matched flags, outside `verus!`; their
// values are not stated (S-cc2). The partial-match bits are jit.rs's.
#[verifier::external_body]
const REPLACEMENT_ONLY: u32 = engine::SUBSTITUTE_REPLACEMENT_ONLY;
#[verifier::external_body]
const MATCHED: u32 = SUBSTITUTE_MATCHED;

/// `pcre2_substitute`'s body over its arguments' tokens, in upstream's
/// order (the exports below):
///
/// 1. NULL `outlengthptr` or `code`: `PCRE2_ERROR_NULL`; a foreign code,
///    match context or match data: `PCRE2_ERROR_BADMAGIC` (a code
///    object of another width `PCRE2_ERROR_BADMODE`, the code
///    `pcre2_match` would give, [`crate::code::mode_in`]). Nothing is
///    written.
/// 2. `*outlengthptr` is set to `PCRE2_UNSET`.
/// 3. The option, string and existing-match checks; then the engine, and
///    `*outlengthptr` is the engine's length.
///
/// # Safety
///
/// The tokens are the arguments' own ([`object::c_sized`]'s and
/// [`object::c_subject`]'s contracts), and the caller chooses `'a` within
/// them.
#[allow(clippy::too_many_arguments)]
unsafe fn substitute_in<'a, U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    match_data: *mut MatchData<U>,
    mcontext: *const MatchContext<U>,
    replacement: *const U,
    rlength: Pcre2Size,
    outputbuffer: *mut U,
    outlengthptr: *mut Pcre2Size,
    Tracked(c): Tracked<&'a CCode<U>>,
    Tracked(mc): Tracked<&'a CObj<MatchContext<U>>>,
    Tracked(m): Tracked<&'a mut CObj<MatchData<U>>>,
    Tracked(sized): Tracked<CSized<U>>,
    Tracked(ss): Tracked<&'a CSubject<U>>,
    Tracked(rs): Tracked<&'a CSubject<U>>,
) -> (r: c_int)
    where MatchData<U>: Object, MatchContext<U>: Object,
    requires
        c.ptr() == code,
        mc.ptr() == mcontext as *mut MatchContext<U>,
        old(m).ptr() == match_data,
        sized.buf() == outputbuffer,
        sized.lenp() == outlengthptr,
        ss.ptr() == subject,
        ss.len() == length,
        rs.ptr() == replacement,
        rs.len() == rlength,
    ensures
        outlengthptr@.addr == 0 ==> r == codes::ERROR_NULL,
        outlengthptr@.addr != 0 && code@.addr == 0 ==> r == codes::ERROR_NULL,
        outlengthptr@.addr != 0 && code@.addr != 0 && !c.is_live() ==> r == crate::code::refusal::<U>(*c),
{
    if outlengthptr.is_null() {
        return codes::ERROR_NULL;
    }
    let tracked (mut len_perm, buf) = sized.into_parts();
    // Resolved as a match call with nothing held resolves it, for the key
    // that the matches it records in the caller's block keep with the
    // pattern (`code_key`, which [`check_existing`] compares).
    let (mut held, mut lent, mut key) = (None, None, None);
    let regex = match crate::code::resolve_cached_in(code, &mut held, &mut lent, false, &mut key, Tracked(c)) {
        Ok(regex) => regex,
        Err(rc) => return mode_in(code, rc, Tracked(c)),
    };
    let mctx = match object::get_opt_in(mcontext, Tracked(mc)) {
        Ok(x) => x,
        Err(rc) => return rc,
    };
    let mut md: Option<&mut MatchData<U>> = if match_data.is_null() {
        None
    } else {
        match object::get_mut_in(match_data, Tracked(m)) {
            Ok(x) => Some(x),
            Err(rc) => return rc,
        }
    };
    // SAFETY: `len_perm` is the `size_t`'s permission, from its token.
    let buff_length = unsafe { object::read_unaligned(outlengthptr, Tracked(&len_perm)) };
    // SAFETY: as just above.
    unsafe { object::write_unaligned(outlengthptr, PCRE2_UNSET, Tracked(&mut len_perm)) };

    let regex = &regex;
    if options & (crate::jit::PARTIAL_HARD | crate::jit::PARTIAL_SOFT) != 0 && options & REPLACEMENT_ONLY == 0 {
        return codes::ERROR_BADOPTION;
    }
    // SAFETY: the tokens are the strings' own, borrowed for 'a.
    let replacement_units = match unsafe { string_arg_in(replacement, rlength, Tracked(rs)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };
    // SAFETY: as above.
    let subject_units = match unsafe { string_arg_in(subject, length, Tracked(ss)) } {
        Ok(v) => v,
        Err(rc) => return rc,
    };

    let use_existing = options & MATCHED != 0;
    let mut opts = options;
    let mut private: Option<MatchData<U>> = None;
    match &md {
        None => {
            if use_existing {
                return codes::ERROR_NULL;
            }
            let pairs = (regex.capture_count() as usize).saturating_add(1);
            match private_block(pairs) {
                Ok(p) => private = Some(p),
                Err(rc) => return rc,
            }
        },
        Some(block) => {
            if use_existing {
                let block: &MatchData<U> = block;
                if let Err(rc) = check_existing(block, code.addr(), regex, subject_units, subject, start_offset, options) {
                    return rc;
                }
                // The first substitution uses the caller's match; later
                // matches go to a copy, so the caller's block is unchanged.
                match existing_copy(block, regex.capture_count()) {
                    Ok(p) => private = Some(p),
                    Err(rc) => return rc,
                }
            }
        },
    }
    if private.is_some() {
        opts &= !COPY_MATCHED_SUBJECT;
    }
    let existing = if use_existing {
        Some(match &private {
            Some(p) => p.rc,
            None => 0,
        })
    } else {
        None
    };

    let limits = match_options_in_ctx(mctx);
    let buffer: &mut [U] = if outputbuffer.is_null() {
        &mut []
    } else {
        proof {
            U::lemma_size();
        }
        let max = isize::MAX as usize / size_of::<U>();
        let cap = if buff_length < max { buff_length } else { max };
        proof {
            assert(cap * size_of::<U>() <= isize::MAX) by (nonlinear_arith)
                requires
                    cap <= max,
                    max == isize::MAX as usize / size_of::<U>(),
                    size_of::<U>() > 0,
            ;
        }
        // SAFETY: the buffer token's contract: `*outlengthptr` writable,
        // aligned units at the buffer (not NULL), used by nothing else
        // during the call; the length is within a slice's limit.
        unsafe { object::c_slice(outputbuffer, cap, Tracked(buf)) }
    };

    let result = match &mut private {
        Some(p) => run_engine(regex, subject_units, subject, start_offset, opts, replacement_units, existing, buffer, p, key, limits, mctx),
        None => match &mut md {
            Some(block) => {
                let r = run_engine(regex, subject_units, subject, start_offset, opts, replacement_units, existing, buffer, block, key, limits, mctx);
                if let Ok(res) = &r {
                    block.rc = res.rc;
                    if let Some(offset) = res.utf_error_offset {
                        block.startchar = offset;
                    }
                }
                r
            },
            None => return codes::ERROR_INTERNAL,
        },
    };
    match result {
        Ok(res) => {
            // SAFETY: `len_perm` is the `size_t`'s permission, from its token.
            unsafe { object::write_unaligned(outlengthptr, res.length, Tracked(&mut len_perm)) };
            res.rc
        },
        Err(rc) => rc,
    }
}

/// The match options for a substitution's matches: the match context's
/// limits (or the defaults) with no option bits.
fn match_options_in_ctx<U>(mctx: Option<&MatchContext<U>>) -> MatchOptions {
    MatchOptions {
        options: 0,
        limits: match mctx {
            Some(c) => c.limits(),
            None => cg_pcre2::options::MatchLimits::default(),
        },
    }
}

/// The body of `pcre2_substitute`.
///
/// # Safety
///
/// As the exports below.
#[allow(clippy::too_many_arguments)]
unsafe fn substitute<U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    match_data: *mut MatchData<U>,
    mcontext: *mut MatchContext<U>,
    replacement: *const U,
    rlength: Pcre2Size,
    outputbuffer: *mut U,
    outlengthptr: *mut Pcre2Size,
) -> c_int
    where MatchData<U>: Object, MatchContext<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let mcontext = mcontext.cast_const();
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // SAFETY: the caller contract is c_object's.
        let mc = unsafe { object::c_object(mcontext) };
        // SAFETY: the caller contract is c_object_mut's.
        let m = unsafe { object::c_object_mut(match_data) };
        // SAFETY: the caller contract is c_sized's.
        let sized = unsafe { object::c_sized(outputbuffer, outlengthptr) };
        // SAFETY: the caller contract is c_subject's, for the subject.
        let ss = unsafe { object::c_subject(subject, length) };
        // SAFETY: as above, for the replacement.
        let rs = unsafe { object::c_subject(replacement, rlength) };
        // SAFETY: the tokens are the arguments' own.
        unsafe {
            substitute_in(
                code, subject, length, start_offset, options, match_data, mcontext, replacement, rlength,
                outputbuffer, outlengthptr, c, mc, m, sized, ss, rs,
            )
        }
    })
}

} // verus!

verus! {

/// Where the next match starts after a non-empty match that did not
/// advance: one character after `offset` in the recorded subject
/// (`engine::bumpalong`).
///
/// Trusted (S-cf3): the recorded subject's slice
/// (`slice::from_raw_parts(subject_ptr, subject_len)`; the caller's
/// subject, valid since its match, or the block's own copy), and the
/// engine's `bumpalong`, whose `offset` precondition rests on the block
/// recording a match inside its subject.
///
/// # Safety
///
/// `subject_ptr` is NULL or the match data's recorded subject, valid for
/// `subject_len` units (`pcre2_next_match`'s caller contract).
#[verifier::external_body]
#[inline(always)]
unsafe fn bump_start<U: Unit>(regex: &Regex<U>, subject_ptr: *const U, subject_len: usize, offset: usize) -> usize {
    let subject: &[U] = if subject_ptr.is_null() || subject_len == 0 {
        &[]
    } else {
        // SAFETY: caller contract of pcre2_next_match: the last match's
        // subject (or the block's own copy) is still valid for its
        // recorded length.
        unsafe { core::slice::from_raw_parts(subject_ptr, subject_len) }
    };
    let utf = regex.info_current().all_options & UTF != 0;
    engine::bumpalong(subject, offset, regex.info_current().newline, utf)
}

/// `pcre2_next_match`'s body: 0, writing nothing, for a NULL out-pointer,
/// a NULL or foreign block, a block with no pattern or no pair 0, or no
/// further match; otherwise 1, with the next start offset and options
/// written.
///
/// # Safety
///
/// `ws` and `wo` are the tokens of `pstart_offset` and `poptions`
/// ([`object::c_where`]'s contract), for a `size_t` and a `uint32_t`.
unsafe fn next_match_in<U: Unit>(
    match_data: *const MatchData<U>,
    pstart_offset: *mut Pcre2Size,
    poptions: *mut u32,
    Tracked(m): Tracked<&CObj<MatchData<U>>>,
    Tracked(ws): Tracked<&CWhere>,
    Tracked(wo): Tracked<&CWhere>,
) -> (r: c_int)
    where MatchData<U>: Object,
    requires
        m.ptr() == match_data as *mut MatchData<U>,
        ws.addr() == pstart_offset@.addr,
        wo.addr() == poptions@.addr,
    ensures
        pstart_offset@.addr == 0 || poptions@.addr == 0 || !m.is_live() ==> r == 0,
        r == 0 || r == 1,
{
    if pstart_offset.is_null() || poptions.is_null() {
        return 0;
    }
    let Ok(md) = object::get_in(match_data, Tracked(m)) else {
        return 0;
    };
    let Some(regex) = md.code.as_ref() else {
        return 0;
    };
    if md.ovector.len() < 2 {
        return 0;
    }
    let (m0, m1) = (md.ovector.as_slice()[0], md.ovector.as_slice()[1]);
    let (subject_ptr, subject_len) = recorded_subject(md);
    let (start, opts) = match engine::next_match(md.rc, md.start_offset, (m0, m1), subject_len) {
        Next::Done => return 0,
        Next::At { start, options } => (start, options),
        // SAFETY: the block's recorded subject (`recorded_subject`), which
        // pcre2_next_match's caller keeps valid.
        Next::Bump { offset } => (unsafe { bump_start(regex, subject_ptr, subject_len, offset) }, 0),
    };
    // SAFETY: not NULL (checked above); the tokens' contract: writable
    // storage for each; write_unaligned does not rely on alignment.
    unsafe { object::where_write(pstart_offset, start, Tracked(ws)) };
    // SAFETY: as above.
    unsafe { object::where_write(poptions, opts, Tracked(wo)) };
    1
}

/// The body of `pcre2_next_match`.
///
/// # Safety
///
/// As the exports below.
unsafe fn next_match<U: Unit>(
    match_data: *mut MatchData<U>,
    pstart_offset: *mut Pcre2Size,
    poptions: *mut u32,
) -> c_int
    where MatchData<U>: Object,
{
    guard(0, || {
        let p = match_data.cast_const();
        // SAFETY: the caller contract is c_object's.
        let m = unsafe { object::c_object(p) };
        // SAFETY: the caller contract is c_where's: NULL or a writable
        // size_t.
        let ws = unsafe { object::c_where(pstart_offset) };
        // SAFETY: as above, for a uint32_t.
        let wo = unsafe { object::c_where(poptions) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { next_match_in(p, pstart_offset, poptions, m, ws, wo) }
    })
}

} // verus!

width::exports! {
    /// `int pcre2_substitute(const pcre2_code *code, PCRE2_SPTR subject, PCRE2_SIZE length,
    ///   PCRE2_SIZE startoffset, uint32_t options, pcre2_match_data *match_data,
    ///   pcre2_match_context *mcontext, PCRE2_SPTR replacement, PCRE2_SIZE rlength,
    ///   PCRE2_UCHAR *outputbuffer, PCRE2_SIZE *outlengthptr)`
    ///
    /// Upstream's checks, in its order, then the engine:
    ///
    /// 1. (cg-pcre2) NULL `outlengthptr` or `code`: `PCRE2_ERROR_NULL`; a
    ///    foreign `code`, `match_data` or `mcontext`, or one of another
    ///    width: `PCRE2_ERROR_BADMAGIC`, except a `code` of another width,
    ///    `PCRE2_ERROR_BADMODE` (what upstream's `pcre2_match` gives it).
    ///    Upstream dereferences these unchecked.
    /// 2. `*outlengthptr` is set to `PCRE2_UNSET`.
    /// 3. Partial matching without `PCRE2_SUBSTITUTE_REPLACEMENT_ONLY`:
    ///    `PCRE2_ERROR_BADOPTION`.
    /// 4. A NULL replacement or subject with a non-zero length:
    ///    `PCRE2_ERROR_NULL`.
    /// 5. `PCRE2_SUBSTITUTE_MATCHED`: NULL match data is `PCRE2_ERROR_NULL`;
    ///    the match in it must be of the same pattern, subject, offset and
    ///    options (`PCRE2_ERROR_DIFFSUBS*`), and a failed match returns its
    ///    code.
    ///
    /// The output is written to at most `*outlengthptr` code units of
    /// `outputbuffer`; a NULL `outputbuffer` is a buffer of no units. On
    /// success `*outlengthptr` is the output length without its zero; for
    /// `PCRE2_ERROR_NOMEMORY` with `PCRE2_SUBSTITUTE_OVERFLOW_LENGTH` it is
    /// the length needed, zero included; for a replacement syntax error it
    /// is the error's offset in the replacement. Lengths and offsets are in
    /// code units of the width.
    ///
    /// # Safety
    ///
    /// `code`, `match_data` and `mcontext` are NULL or live objects from
    /// this library, `match_data` not in use elsewhere; `subject` and
    /// `replacement` point to their lengths in code units (ending in a zero
    /// unit for `PCRE2_ZERO_TERMINATED`), and the subject stays valid while
    /// the match data refers to it; `outputbuffer` is NULL or points to
    /// `*outlengthptr` writable, aligned code units; `outlengthptr` is NULL
    /// or valid for reads and writes. The callouts in `mcontext` follow
    /// upstream's contracts (the case callout writes at most the capacity
    /// it is given).
    fn substitute [pcre2_substitute_8, pcre2_substitute_16, pcre2_substitute_32] (
        code: *const Code<U>,
        subject: *const U,
        length: Pcre2Size,
        start_offset: Pcre2Size,
        options: u32,
        match_data: *mut MatchData<U>,
        mcontext: *mut MatchContext<U>,
        replacement: *const U,
        rlength: Pcre2Size,
        outputbuffer: *mut U,
        outlengthptr: *mut Pcre2Size,
    ) -> c_int;

    /// `int pcre2_next_match(pcre2_match_data *match_data, PCRE2_SIZE *pstart_offset,
    ///   uint32_t *poptions)`
    ///
    /// After a match into `match_data`, sets where the next match of a
    /// global iteration starts (in code units) and the options it needs
    /// (`PCRE2_NOTEMPTY_ATSTART` after an empty match), and returns 1;
    /// returns 0 when no further match is possible (the last call failed,
    /// or the subject is exhausted). cg-pcre2 also returns 0, writing nothing,
    /// for NULL arguments, a foreign block (or one of another width), or
    /// one that has not been matched.
    ///
    /// # Safety
    ///
    /// `match_data` is NULL or a live match data block from this library;
    /// `pstart_offset` and `poptions` are NULL or valid for writes. The
    /// subject of the last match is still valid (it is read only to step
    /// over one character after a `\K` lookbehind match, as upstream).
    fn next_match [pcre2_next_match_8, pcre2_next_match_16, pcre2_next_match_32]
        (match_data: *mut MatchData<U>, pstart_offset: *mut Pcre2Size, poptions: *mut u32) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/substitute.rs"]
mod kani_proofs;
