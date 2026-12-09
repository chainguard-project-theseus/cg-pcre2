//! `pcre2_dfa_match` (design 4.5, 5.3), at every code-unit width (design
//! 4.9 rule 7): subjects, lengths and offsets are in code units of the
//! width, and the workspace is `int`s at every width, as upstream's.
//!
//! The shared match-entry checks ([`matching::begin`]) run first, with the
//! DFA's option mask; then the DFA's own: a NULL workspace is
//! `PCRE2_ERROR_NULL` and fewer than 20 `int`s `PCRE2_ERROR_DFA_WSSIZE`,
//! before the start offset is checked, as upstream orders them. The
//! engine (`cg_pcre2::dfa`) does the rest and writes the matches, longest
//! first, straight into the match data's ovector.
//!
//! Upstream checks the code's magic word after the workspace size and the
//! start offset; here [`matching::begin`] checks it first. The order only
//! shows for a foreign code pointer, which is `PCRE2_ERROR_BADMAGIC`
//! (`PCRE2_ERROR_BADMODE` for a code object of another width) either way
//! unless another argument is also wrong.

use core::ffi::c_int;
use core::ptr;
use std::sync::Arc;

use cg_pcre2::dfa::DfaOutcome;
use cg_pcre2::dfa::{self, DfaCallout};
use cg_pcre2::options::COPY_MATCHED_SUBJECT;
use cg_pcre2::{MatchError, MatchOptions, MatchStatus, Regex, codes};
use vstd::prelude::*;

use crate::callout::Trampoline;
use crate::code::Code;
use crate::context::{self, CalloutHook, MatchContext};
use crate::matching::{self, MatchCall, MatchData, Subject};
use crate::object::{self, CBuf};
use crate::width::{self, Unit};
use crate::{Pcre2Size, guard};

/// The longest workspace used, in `int`s: upstream takes `wscount` as an
/// `int`, and no slice may exceed `isize::MAX` bytes.
const MAX_WORKSPACE: usize = {
    let by_int = i32::MAX as usize;
    let by_bytes = isize::MAX as usize / size_of::<c_int>();
    if by_int < by_bytes { by_int } else { by_bytes }
};

verus! {

/// The caller's workspace, at most `MAX_WORKSPACE` ints of it
/// (`slice::from_raw_parts_mut(workspace, wscount.min(MAX_WORKSPACE))`).
///
/// Trusted (S-cr16): the buffer token's contract, and `MAX_WORKSPACE`'s
/// bound on the slice's span.
///
/// # Safety
///
/// `buf` is the token of the `wscount` ints at `workspace`
/// ([`object::c_buffer`]'s contract), and the caller chooses `'a` within
/// it.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn workspace_slice<'a>(workspace: *mut c_int, wscount: Pcre2Size, Tracked(buf): Tracked<CBuf<c_int>>) -> &'a mut [c_int]
    requires
        buf.is(workspace, wscount),
        workspace@.addr != 0,
{
    // SAFETY: the contract above; the slice takes at most MAX_WORKSPACE
    // of the `wscount` ints, which no slice exceeds.
    unsafe { core::slice::from_raw_parts_mut(workspace, wscount.min(MAX_WORKSPACE)) }
}

/// Runs the DFA with the match context's callout, if one is set.
///
/// Trusted (S-cr16): cg-pcre2's DFA matcher, through a trampoline that holds
/// the callout's C function pointer, which Verus does not support. Its
/// contract is the DFA search's (EO1, OV1), through `dfa_match`'s shell,
/// whose own errors (AW6's argument checks, the build's `NOMEMORY` and
/// `INTERNAL`) are negative codes at offset 0: an error's offset is at
/// most the subject's length and its code is negative and not
/// `PCRE2_ERROR_PARTIAL`, and every offset a result reports is inside the
/// subject. The flag is whether the DFA called the callout
/// ([`Trampoline::dfa_ran`]); nothing verified relies on it beyond
/// choosing between NULL and the mark the match data already holds
/// (#1770).
#[verifier::external_body]
#[inline(always)]
fn run_dfa<U: Unit>(
    regex: &Regex<U>,
    subject: &[U],
    start_offset: usize,
    options: &MatchOptions,
    ws: &mut [c_int],
    ovector: &mut [usize],
    callout: CalloutHook,
) -> (r: (Result<DfaOutcome, MatchError>, bool))
    ensures
        r.0 matches Err(e) ==> e.offset <= subject@.len(),
        final(ovector)@.len() == old(ovector)@.len(),
        r.0 matches Err(e) ==> e.code < 0 && e.code != codes::ERROR_PARTIAL,
        r.0 matches Ok(o) ==> forall|i: int| 0 <= i < cg_pcre2::dfa::dfa_reported(final(ovector)@.len() as int, o.status, o.count)
            ==> #[trigger] final(ovector)@[i] <= subject@.len(),
{
    let mut trampoline = callout.parts().map(|_| Trampoline::new(callout, regex, subject));
    let r = dfa::dfa_match(
        regex,
        subject,
        start_offset,
        options,
        ws,
        ovector,
        trampoline.as_mut().map(|t| t as &mut dyn DfaCallout<U>),
    );
    (r, trampoline.is_some_and(|t| t.dfa_ran()))
}

/// Whether `code` is one of the errors `pcre2_dfa_match` gives before its
/// first attempt (in the engine's checks), after which libpcre2 10.49
/// leaves the match data's mark as an earlier call left it (#1770): a UTF
/// check error (`PCRE2_ERROR_UTF8_ERR1` to `PCRE2_ERROR_UTF32_ERR2`),
/// `PCRE2_ERROR_BADUTFOFFSET`, `PCRE2_ERROR_BADOFFSETLIMIT`,
/// `PCRE2_ERROR_BADOPTION` (partial matching with `PCRE2_ENDANCHORED`),
/// `PCRE2_ERROR_DFA_UINVALID_UTF` and `PCRE2_ERROR_DFA_BADRESTART`. An
/// attempt gives none of them but through a callout's return, which
/// [`run`] tells apart ([`run_dfa`]'s flag).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn dfa_early_error(code: c_int) -> bool {
    (codes::ERROR_UTF32_ERR2 <= code && code <= codes::ERROR_UTF8_ERR1) || code == codes::ERROR_BADUTFOFFSET
        || code == codes::ERROR_BADOFFSETLIMIT || code == codes::ERROR_BADOPTION || code
        == codes::ERROR_DFA_UINVALID_UTF || code == codes::ERROR_DFA_BADRESTART
}

/// The ovector entries `pcre2_dfa_match`'s return code `rc` reports (OV1):
/// `2 * rc` of them on a match (all the whole pairs for 0, the ovector
/// having been too small), pair 0 on a partial match, none on an error.
pub(crate) open spec fn dfa_rc_reported(len: int, rc: c_int) -> int {
    let pairs = 2 * (len / 2);
    if rc == codes::ERROR_PARTIAL {
        if pairs >= 2 { 2 } else { 0 }
    } else if rc == 0 || (rc > 0 && 2 * rc >= pairs) {
        pairs
    } else if rc > 0 {
        2 * rc
    } else {
        0
    }
}

/// Runs the DFA and records the outcome in the match data as upstream
/// does: the return code, `startchar`, no mark (but an earlier call's,
/// into this pattern, after an error before the first attempt, #1770),
/// the matched subject
/// (copied for `PCRE2_COPY_MATCHED_SUBJECT`), that the DFA filled it
/// ([`crate::matching::BY_DFA`]), and the start offset on a match,
/// partial match or no match, which an error leaves as it was (#1804).
fn run<U: Unit>(call: MatchCall<'_, U>, start_offset: usize, options: &MatchOptions, ws: &mut [c_int], callout: CalloutHook) -> (r: c_int)
    ensures
        final(call.md).rc == r && final(call.md).options & crate::matching::BY_DFA != 0,
        forall|i: int| 0 <= i < dfa_rc_reported(final(call.md).ovector@.len() as int, r) ==> #[trigger] final(call.md).ovector@[i]
            <= call.subject@.len(),
        r >= 0 || r == codes::ERROR_PARTIAL ==> final(call.md).start_offset == start_offset,
        final(call.md).start_offset == start_offset || final(call.md).start_offset == old(call.md).start_offset,
{
    let (subject, subject_ptr, bits) = (call.subject, call.subject_ptr, call.options);
    let regex = call.regex;
    let md = call.md;
    let regex = &regex;
    md.subject = Subject::None;
    md.startchar = 0;
    md.leftchar = 0;
    md.rightchar = 0;
    md.code = Some(Arc::clone(regex));
    md.options = bits | crate::matching::BY_DFA;
    proof {
        assert((bits | 0x0800_0000u32) & 0x0800_0000u32 != 0) by (bit_vector);
    }
    // #1807: the earlier pattern may be gone already; a panic in the DFA
    // leaves no mark into it and no earlier call's return code.
    crate::matching::before_engine(md, regex);
    crate::matching::engine_hook();
    let (result, called) = run_dfa(regex, subject, start_offset, options, ws, md.ovector.as_mut_slice(), callout);
    // #1770: an error before the first attempt keeps the mark an earlier
    // call left, as libpcre2 10.49 does; any other result leaves none. Only
    // a mark into this pattern's table is kept: the match data holds this
    // pattern from here on, and another pattern's may be freed (the
    // invariant on `MatchData::mark`, ABI-050).
    let keep = match result {
        Err(e) => !called && dfa_early_error(e.code) && crate::substitute::mark_of(regex, md.mark).is_some(),
        Ok(_) => false,
    };
    if !keep {
        md.mark = ptr::null();
    }
    let ghost written = md.ovector@;
    let rc = record_dfa(md, result, subject_ptr, subject, bits, start_offset);
    proof {
        assert(md.ovector@ == written);
        if let Ok(o) = result {
            assert(dfa_rc_reported(written.len() as int, rc) <= cg_pcre2::dfa::dfa_reported(written.len() as int, o.status, o.count));
        }
    }
    rc
}

/// Whether `pcre2_jit_compile` set `PCRE2_MATCH_INVALID_UTF` on the code
/// object at `code` (its header's record, `jit.rs`'s `record`). Upstream's
/// DFA refuses such a pattern with `PCRE2_ERROR_DFA_UINVALID_UTF`, as it
/// does one compiled with the option. A pattern `pcre2_jit_compile`
/// compiled again has the option, and the engine refuses it too; one that
/// is not UTF keeps its pattern (`code.rs`'s `wants_invalid_utf`), so this
/// is what refuses it.
///
/// # Safety
///
/// As [`crate::code::c_code`]: NULL or a live code object from this
/// library.
unsafe fn set_by_jit<U: Unit>(code: *const Code<U>) -> bool {
    // SAFETY: the caller contract above.
    let c = unsafe { crate::code::c_code(code) };
    match crate::code::header_in(code, c) {
        Ok(h) => crate::code::header_modes(h) & crate::jit::JIT_INVALID_UTF != 0,
        Err(_) => false,
    }
}

/// Upstream's check before the invalid-UTF one: a partial match with
/// `PCRE2_ENDANCHORED` (the pattern's `popts` or the call's `opts`) is
/// `PCRE2_ERROR_BADOPTION`, which the engine reports.
fn refused_partial(popts: u32, opts: u32) -> bool {
    opts & (cg_pcre2::options::PARTIAL_HARD | cg_pcre2::options::PARTIAL_SOFT) != 0 && (popts | opts)
        & cg_pcre2::options::ENDANCHORED != 0
}

/// The body of `pcre2_dfa_match`.
///
/// # Safety
///
/// As the exports below.
#[allow(clippy::too_many_arguments)]
unsafe fn dfa_match<U: Unit>(
    code: *const Code<U>,
    subject: *const U,
    length: Pcre2Size,
    start_offset: Pcre2Size,
    options: u32,
    match_data: *mut MatchData<U>,
    mcontext: *mut MatchContext<U>,
    workspace: *mut c_int,
    wscount: Pcre2Size,
) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // A NULL workspace is checked with the other NULLs: passing a NULL
        // code to `begin` gives its PCRE2_ERROR_NULL after the match data
        // check, recorded in the match data.
        let code = if workspace.is_null() {
            ptr::null()
        } else {
            code
        };
        // The start offset is checked below, after the workspace size.
        // SAFETY: caller contract.
        let call = match unsafe {
            matching::begin(code, subject, length, 0, options, dfa::PUBLIC_DFA_MATCH_OPTIONS, match_data)
        } {
            Ok(call) => call,
            Err(rc) => return rc,
        };
        if wscount < dfa::MIN_WORKSPACE {
            call.md.rc = codes::ERROR_DFA_WSSIZE;
            return codes::ERROR_DFA_WSSIZE;
        }
        if start_offset > call.subject.len() {
            call.md.rc = codes::ERROR_BADOFFSET;
            return codes::ERROR_BADOFFSET;
        }
        let mc = mcontext.cast_const();
        // SAFETY: caller contract.
        let (match_options, cx) = match unsafe { context::match_options(mc, options) } {
            Ok(o) => o,
            Err(rc) => {
                call.md.rc = rc;
                return rc;
            },
        };
        // SAFETY: caller contract; `begin` resolved `code`.
        if unsafe { set_by_jit(code) } && !refused_partial(call.regex.info_current().all_options, options) {
            call.md.rc = codes::ERROR_DFA_UINVALID_UTF;
            return codes::ERROR_DFA_UINVALID_UTF;
        }
        // SAFETY: the caller contract is c_buffer's: `wscount` writable
        // ints at `workspace`, unaliased for this call.
        let buf = unsafe { object::c_buffer(workspace, wscount) };
        // SAFETY: `buf` is the workspace's token, and `workspace` is not
        // NULL (else `begin` failed above).
        let ws = unsafe { workspace_slice(workspace, wscount, buf) };
        run(call, start_offset, &match_options, ws, context::callout_of(cx))
    })
}

} // verus!

verus! {

/// The DFA's result recorded in the match data as upstream does: the
/// return code, `startchar` and the inspected span, the matched subject
/// (copied for `PCRE2_COPY_MATCHED_SUBJECT`), and the start offset.
/// libpcre2 10.49 records the start offset (which `pcre2_next_match`
/// reads) on a match, partial match and no match, and leaves it after
/// an error (`pcre2_dfa_match.c`, the success branch and
/// `NOMATCH_EXIT`); so does this (#1804).
fn record_dfa<U: Unit>(
    md: &mut MatchData<U>,
    result: Result<DfaOutcome, MatchError>,
    subject_ptr: *const U,
    subject: &[U],
    bits: u32,
    start_offset: usize,
) -> (r: c_int)
    requires
        result matches Err(e) ==> e.offset <= subject@.len(),
    ensures
        result matches Err(e) ==> final(md).startchar <= subject@.len(),
        result is Ok ==> final(md).start_offset == start_offset,
        result is Err ==> final(md).start_offset == old(md).start_offset,
        final(md).rc == r,
        final(md).ovector == old(md).ovector,
        final(md).options & crate::matching::BY_DFA == old(md).options & crate::matching::BY_DFA,
        result matches Err(e) ==> r == e.code && final(md).startchar == e.offset,
        result matches Ok(o) ==> (o.status is NoMatch ==> r == codes::ERROR_NOMATCH),
        result matches Ok(o) ==> (o.status is Partial ==> r == codes::ERROR_PARTIAL && final(md).startchar
            == o.startchar),
        result matches Ok(o) ==> (o.status is Matched ==> (r == codes::ERROR_NOMEMORY || r == (if o.count
            > i32::MAX { 0 } else { o.count as int })) && (r != codes::ERROR_NOMEMORY ==> final(md).startchar
            == o.startchar)),
{
    let borrowed = Subject::Borrowed { ptr: subject_ptr, len: subject.len() };
    if result.is_ok() {
        md.start_offset = start_offset;
    }
    let rc = match result {
        Ok(o) => match o.status {
            MatchStatus::Matched => {
                md.startchar = o.startchar;
                md.leftchar = o.leftchar;
                md.rightchar = o.rightchar;
                if bits & COPY_MATCHED_SUBJECT != 0 {
                    match matching::copy_subject(subject) {
                        Some(c) => md.subject = Subject::Owned(c),
                        None => {
                            md.rc = codes::ERROR_NOMEMORY;
                            return codes::ERROR_NOMEMORY;
                        },
                    }
                } else {
                    md.subject = borrowed;
                }
                if o.count > i32::MAX as u32 {
                    0
                } else {
                    // At most i32::MAX, checked just above.
                    #[allow(clippy::cast_possible_wrap)]
                    let count = o.count as c_int;
                    count
                }
            },
            MatchStatus::Partial => {
                md.startchar = o.startchar;
                md.leftchar = o.leftchar;
                md.rightchar = o.rightchar;
                md.subject = borrowed;
                codes::ERROR_PARTIAL
            },
            MatchStatus::NoMatch => {
                md.subject = borrowed;
                codes::ERROR_NOMATCH
            },
        },
        Err(e) => {
            md.startchar = e.offset;
            e.code
        },
    };
    md.rc = rc;
    rc
}

} // verus!

width::exports! {
    /// `int pcre2_dfa_match(const pcre2_code *code, PCRE2_SPTR subject, PCRE2_SIZE length,
    ///   PCRE2_SIZE startoffset, uint32_t options, pcre2_match_data *match_data,
    ///   pcre2_match_context *mcontext, int *workspace, PCRE2_SIZE wscount)`
    ///
    /// Returns the number of matches stored in the ovector (longest first; 0
    /// when there were more than fit), `PCRE2_ERROR_NOMATCH`,
    /// `PCRE2_ERROR_PARTIAL` (pair 0 holds the partial match) or an error
    /// code. `workspace` holds the matcher's states; with
    /// `PCRE2_DFA_RESTART` it must hold those a partial match left. A code
    /// object of another width is `PCRE2_ERROR_BADMODE`, as upstream; other
    /// objects of another width are `PCRE2_ERROR_BADMAGIC`.
    ///
    /// # Safety
    ///
    /// `code` and `match_data` are NULL or live objects from this library,
    /// `match_data` not in use by another thread; `subject` points to
    /// `length` code units, or to a string ending in a zero unit when
    /// `length` is `PCRE2_ZERO_TERMINATED`; `mcontext` is NULL or a live
    /// match context from this library; `workspace` is NULL or points to
    /// `wscount` writable `int`s that do not overlap the other arguments.
    fn dfa_match [pcre2_dfa_match_8, pcre2_dfa_match_16, pcre2_dfa_match_32] (
        code: *const Code<U>,
        subject: *const U,
        length: Pcre2Size,
        start_offset: Pcre2Size,
        options: u32,
        match_data: *mut MatchData<U>,
        mcontext: *mut MatchContext<U>,
        workspace: *mut c_int,
        wscount: Pcre2Size,
    ) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;
    use crate::code::{pcre2_code_free_8, pcre2_compile_8};
    use crate::matching::{
        pcre2_get_ovector_pointer_8, pcre2_match_data_create_8, pcre2_match_data_free_8,
    };
    use cg_pcre2::dfa::DFA_RESTART;
    use cg_pcre2::options::PARTIAL_SOFT;

    fn compile(p: &str) -> *mut Code {
        let mut err = 0;
        let mut off = 0;
        // SAFETY: a valid pattern buffer and out pointers.
        let c =
            unsafe { pcre2_compile_8(p.as_ptr(), p.len(), 0, &mut err, &mut off, ptr::null_mut()) };
        assert!(!c.is_null(), "{p}: {err}");
        c
    }

    fn dfa(
        c: *const Code,
        s: &[u8],
        start: usize,
        options: u32,
        md: *mut MatchData,
        ws: &mut [c_int],
    ) -> c_int {
        // SAFETY: live objects; ws has ws.len() ints.
        unsafe {
            pcre2_dfa_match_8(
                c,
                s.as_ptr(),
                s.len(),
                start,
                options,
                md,
                ptr::null_mut(),
                ws.as_mut_ptr(),
                ws.len(),
            )
        }
    }

    fn pairs(md: *mut MatchData, n: usize) -> Vec<usize> {
        // SAFETY: md is live with at least n pairs.
        unsafe { core::slice::from_raw_parts(pcre2_get_ovector_pointer_8(md), 2 * n).to_vec() }
    }

    #[test]
    fn matches_longest_first() {
        let c = compile("(a|abcd|african)");
        // SAFETY: NULL general context.
        let md = unsafe { pcre2_match_data_create_8(4, ptr::null_mut()) };
        let mut ws = [0; 100];
        assert_eq!(dfa(c, b"xabcd", 0, 0, md, &mut ws), 2);
        assert_eq!(pairs(md, 2), [1, 5, 1, 2]);
        assert_eq!(dfa(c, b"xyz", 0, 0, md, &mut ws), codes::ERROR_NOMATCH);
        // Partial, then restart.
        let p = compile("^abcdef");
        assert_eq!(
            dfa(p, b"abc", 0, PARTIAL_SOFT, md, &mut ws),
            codes::ERROR_PARTIAL
        );
        assert_eq!(pairs(md, 1), [0, 3]);
        assert_eq!(dfa(p, b"def", 0, DFA_RESTART, md, &mut ws), 1);
        assert_eq!(pairs(md, 1), [0, 3]);
        // SAFETY: live objects, freed once.
        unsafe {
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(c);
            pcre2_code_free_8(p);
        }
    }

    // A block the DFA filled refuses the substring functions that
    // take a name and
    // `PCRE2_SUBSTITUTE_MATCHED` (`PCRE2_ERROR_DFA_UFUNC`), and a match
    // call into it takes that back (`BY_DFA`, a bit of the block's options).
    #[test]
    fn a_block_the_dfa_filled_refuses_names_and_substitute_matched() {
        use crate::matching::pcre2_match_8;
        use crate::substitute::pcre2_substitute_8;
        use crate::substring::pcre2_substring_length_byname_8;
        use cg_pcre2::substitute::SUBSTITUTE_MATCHED;
        let c = compile("a(?<n>b)c");
        // SAFETY: NULL general context.
        let md = unsafe { pcre2_match_data_create_8(4, ptr::null_mut()) };
        let mut ws = [0; 100];
        let subject = b"xabc";
        let length = |md| {
            let mut n = 0;
            // SAFETY: live block; `n` is writable.
            let rc = unsafe { pcre2_substring_length_byname_8(md, c"n".as_ptr().cast(), &mut n) };
            (rc, n)
        };
        let substitute = |md| {
            let mut out = [0u8; 16];
            let mut len = out.len();
            // SAFETY: live objects; the subject and replacement are valid
            // and `out` has `len` units.
            unsafe {
                pcre2_substitute_8(
                    c,
                    subject.as_ptr(),
                    subject.len(),
                    0,
                    SUBSTITUTE_MATCHED,
                    md,
                    ptr::null_mut(),
                    b"-".as_ptr(),
                    1,
                    out.as_mut_ptr(),
                    &mut len,
                )
            }
        };
        assert_eq!(dfa(c, subject, 0, 0, md, &mut ws), 1);
        assert_eq!(
            length(md).0,
            codes::ERROR_DFA_UFUNC,
            "after the DFA: length"
        );
        assert_eq!(
            substitute(md),
            codes::ERROR_DFA_UFUNC,
            "after the DFA: substitute"
        );
        // SAFETY: live objects; the subject has its length.
        let rc = unsafe {
            pcre2_match_8(
                c,
                subject.as_ptr(),
                subject.len(),
                0,
                0,
                md,
                ptr::null_mut(),
            )
        };
        assert_eq!(rc, 2);
        assert_eq!(length(md), (0, 1), "after a match: length");
        assert_eq!(substitute(md), 1, "after a match: substitute");
        // SAFETY: live objects, freed once.
        unsafe {
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(c);
        }
    }

    // Negative: upstream's argument checks, in its order, recorded in the
    // match data, with the ovector untouched.
    #[test]
    fn argument_checks() {
        let c = compile("abc");
        // SAFETY: NULL general context.
        let md = unsafe { pcre2_match_data_create_8(2, ptr::null_mut()) };
        let before = pairs(md, 2);
        let mut ws = [0; 100];
        let rc_of = |md: *mut MatchData| {
            // SAFETY: md is live and not otherwise borrowed.
            unsafe { crate::object::get_mut(md) }.unwrap().rc
        };
        // SAFETY: NULL workspace, live objects.
        let rc = unsafe {
            pcre2_dfa_match_8(
                c,
                b"abc".as_ptr(),
                3,
                0,
                0,
                md,
                ptr::null_mut(),
                ptr::null_mut(),
                100,
            )
        };
        assert_eq!((rc, rc_of(md)), (codes::ERROR_NULL, codes::ERROR_NULL));
        // SAFETY: NULL match data is refused first.
        let rc = unsafe {
            pcre2_dfa_match_8(
                c,
                b"abc".as_ptr(),
                3,
                0,
                0,
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
                0,
            )
        };
        assert_eq!(rc, codes::ERROR_NULL);
        assert_eq!(
            dfa(c, b"abc", 0, 0x0100_0000, md, &mut ws),
            codes::ERROR_BADOPTION
        );
        // The workspace size comes before the start offset.
        assert_eq!(
            dfa(c, b"abc", 9, 0, md, &mut ws[..19]),
            codes::ERROR_DFA_WSSIZE
        );
        assert_eq!(rc_of(md), codes::ERROR_DFA_WSSIZE);
        assert_eq!(dfa(c, b"abc", 9, 0, md, &mut ws), codes::ERROR_BADOFFSET);
        // pcre2_match's options are not all DFA options.
        assert_eq!(
            dfa(c, b"abc", 0, cg_pcre2::options::NO_JIT, md, &mut ws),
            codes::ERROR_BADOPTION
        );
        assert_eq!(pairs(md, 2), before);
        // SAFETY: live objects, freed once.
        unsafe {
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(c);
        }
    }

    // #1770: an error before the DFA's first attempt keeps an earlier
    // call's mark only while it points into the pattern the match data
    // then holds; another pattern's mark is dropped, even once that
    // pattern is freed, and an attempt leaves none.
    #[test]
    fn a_kept_dfa_mark_never_outlives_its_pattern() {
        use crate::matching::{pcre2_get_mark_8, pcre2_match_8};
        let compile_with = |p: &[u8], options: u32| {
            let (mut err, mut off) = (0, 0usize);
            // SAFETY: the pattern and out-parameters are valid; NULL context.
            let code = unsafe {
                pcre2_compile_8(
                    p.as_ptr(),
                    p.len(),
                    options,
                    &mut err,
                    &mut off,
                    ptr::null_mut(),
                )
            };
            assert!(!code.is_null());
            code
        };
        let name = |md: *mut MatchData| {
            // SAFETY: `md` is live; a non-NULL mark is a name in the
            // pattern the match data holds, ending in a zero unit.
            unsafe {
                let m = pcre2_get_mark_8(md);
                (!m.is_null()).then(|| core::ffi::CStr::from_ptr(m.cast()).to_bytes().to_vec())
            }
        };
        // Each branch fails before its mark on "y", which the DFA cannot run.
        let re = compile_with(b"a(*MARK:mk)|x(*MARK:old)", cg_pcre2::options::UTF);
        // SAFETY: NULL general context.
        let md = unsafe { pcre2_match_data_create_8(2, ptr::null_mut()) };
        let mut ws = [0; 100];
        // SAFETY: every object is live until freed; `old` is not used after
        // its free.
        unsafe {
            let m = |code, s: &[u8]| {
                pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut())
            };
            // Another pattern's mark, that pattern freed: a UTF error, then
            // a bad restart, give NULL.
            for (s, options, rc) in [
                (&b"\xff"[..], 0, codes::ERROR_UTF8_ERR21),
                (&b"x"[..], DFA_RESTART, codes::ERROR_DFA_BADRESTART),
            ] {
                let old = compile_with(b"(*MARK:old)x", 0);
                assert_eq!(m(old, b"x"), 1);
                assert_eq!(name(md).as_deref(), Some(&b"old"[..]));
                pcre2_code_free_8(old);
                ws.fill(0);
                assert_eq!(dfa(re, s, 0, options, md, &mut ws), rc);
                assert_eq!(name(md), None);
            }
            // `re`'s own mark stays through both, and an attempt clears it.
            assert_eq!(m(re, b"x"), 1);
            assert_eq!(name(md).as_deref(), Some(&b"old"[..]));
            assert_eq!(dfa(re, b"\xff", 0, 0, md, &mut ws), codes::ERROR_UTF8_ERR21);
            assert_eq!(name(md).as_deref(), Some(&b"old"[..]));
            ws.fill(0);
            assert_eq!(
                dfa(re, b"x", 0, DFA_RESTART, md, &mut ws),
                codes::ERROR_DFA_BADRESTART
            );
            assert_eq!(name(md).as_deref(), Some(&b"old"[..]));
            assert_eq!(dfa(re, b"y", 0, 0, md, &mut ws), codes::ERROR_NOMATCH);
            assert_eq!(name(md), None);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(re);
        }
    }

    // #1804: the DFA records its start offset on a match, partial match
    // and no match, as libpcre2 10.49 does, so pcre2_next_match after it
    // does not read an earlier pcre2_match's; an error leaves it.
    #[test]
    fn the_dfa_records_its_start_offset_for_next_match() {
        use crate::matching::pcre2_match_8;
        use crate::substitute::pcre2_next_match_8;
        let c = compile("a*");
        let k = compile("abc\\K1");
        let mut ws = [0; 100];
        let next = |md: *mut MatchData| {
            let (mut start, mut opts) = (77usize, 77u32);
            // SAFETY: a live block; both out pointers are writable.
            let r = unsafe { pcre2_next_match_8(md, &raw mut start, &raw mut opts) };
            (r, start, opts)
        };
        // SAFETY: live objects, freed once; `md` is read only between calls.
        unsafe {
            let md = pcre2_match_data_create_8(4, ptr::null_mut());
            // An empty match at 1 leaves the block's start offset at 1.
            assert_eq!(
                pcre2_match_8(c, b"a".as_ptr(), 1, 1, 0, md, ptr::null_mut()),
                1
            );
            assert_eq!(pairs(md, 1), [1, 1]);
            assert_eq!(dfa(c, b"a", 0, 0, md, &mut ws), 1);
            assert_eq!(pairs(md, 1), [0, 1]);
            assert_eq!((*md).start_offset, 0);
            assert_eq!(next(md), (1, 1, 0));
            // A partial match and a no match record theirs too.
            assert_eq!(
                dfa(k, b"xab", 1, PARTIAL_SOFT, md, &mut ws),
                codes::ERROR_PARTIAL
            );
            assert_eq!((*md).start_offset, 1);
            assert_eq!(dfa(c, b"aaa", 3, 0, md, &mut ws), 1);
            assert_eq!(dfa(k, b"xyz", 2, 0, md, &mut ws), codes::ERROR_NOMATCH);
            assert_eq!((*md).start_offset, 2);
            // An error leaves the start offset as it was.
            assert_eq!(dfa(k, b"abc1", 0, 0, md, &mut ws), codes::ERROR_DFA_UITEM);
            assert_eq!((*md).start_offset, 2);
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(c);
            pcre2_code_free_8(k);
        }
    }

    // Negative: what the DFA cannot run.
    #[test]
    fn unsupported_item() {
        let c = compile("abc\\K123");
        // SAFETY: NULL general context.
        let md = unsafe { pcre2_match_data_create_8(2, ptr::null_mut()) };
        let mut ws = [0; 100];
        assert_eq!(
            dfa(c, b"xyzabc123pqr", 0, 0, md, &mut ws),
            codes::ERROR_DFA_UITEM
        );
        // SAFETY: live objects, freed once.
        unsafe {
            pcre2_match_data_free_8(md);
            pcre2_code_free_8(c);
        }
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/dfa.rs"]
mod kani_proofs;
