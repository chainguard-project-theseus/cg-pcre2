//! General, compile and match contexts and the `pcre2_set_*` setters
//! (design 5.3).
//!
//! Each context is a magic-word object (`object`) holding upstream's
//! fields, one type per code-unit width as upstream's
//! (`pcre2_compile_context_8` and `_16` are distinct types): the magic
//! word names the width (`width::magic`), so a context of one width
//! given to another width's function is refused. A general context only
//! carries the allocator; compile and match contexts made from one
//! inherit it, and their own blocks (and their copies) come from it
//! (design 5.3 rule 8). `pcre2_compile` and `pcre2_match` turn a context
//! into the engine's [`CompileOptions`] / [`MatchOptions`] through
//! [`compile_options`] and [`match_options`]; a NULL context means
//! upstream's defaults.
//!
//! Setters return 0, or `PCRE2_ERROR_BADDATA` for a value upstream
//! refuses. Upstream dereferences any context pointer it is given; cg-pcre2
//! refuses NULL with `PCRE2_ERROR_NULL` and a pointer without the
//! context's magic word with `PCRE2_ERROR_BADMAGIC`, and copying one gives
//! NULL.

use core::ffi::{c_int, c_void};
use core::marker::PhantomData;
use core::ptr;
use std::sync::Arc;

use cg_pcre2::options::{
    BSR_ANYCRLF, BSR_UNICODE, NEWLINE_CR, NEWLINE_NUL, OPTIM_AUTO_POSSESS, OPTIM_DOTSTAR_ANCHOR,
    OPTIM_START_OPTIMIZE, OPTIMIZATION_ALL, RecursionGuard, TABLES_LENGTH, UNSET,
};
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, codes};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::object::object_memctl;
use crate::object::{self, CObj, Memctl, Object, get_in, get_mut_in, get_opt_in, into_raw};
/// `pcre2_general_context_create`'s and
/// `pcre2_set_recursion_memory_management`'s function pointer arguments.
pub use crate::object::{FreePtr, MallocPtr};
use crate::width::{self, Unit};
use crate::{Pcre2Size, guard};

/// `int (*guard)(uint32_t, void *)`
pub(crate) type RecursionGuardFn = unsafe extern "C-unwind" fn(u32, *mut c_void) -> c_int;
/// `int (*callout)(pcre2_callout_block *, void *)`; the trampoline in
/// `callout.rs` passes a [`crate::callout::CalloutBlock`]. It is also the
/// type of `int (*)(pcre2_substitute_callout_block *, void *)`, whose block
/// is `substitute::SubstituteCalloutBlock`.
pub(crate) type CalloutFn = unsafe extern "C-unwind" fn(*mut c_void, *mut c_void) -> c_int;
/// `PCRE2_SIZE (*)(PCRE2_SPTR, PCRE2_SIZE, PCRE2_UCHAR *, PCRE2_SIZE, int, void *)`,
/// in code units `U`.
pub(crate) type SubstituteCaseCalloutFn<U = u8> = unsafe extern "C-unwind" fn(
    *const U,
    Pcre2Size,
    *mut U,
    Pcre2Size,
    c_int,
    *mut c_void,
) -> Pcre2Size;

width::fn_ptr! {
    /// A [`RecursionGuardFn`] as a value verified code can store and move
    /// (`ExRecursionGuardPtr`): only `guard_calling` calls it.
    pub struct RecursionGuardPtr(RecursionGuardFn);
}

width::fn_ptr! {
    /// A [`CalloutFn`] (a callout or a substitute callout) as a value
    /// verified code can store and move (`ExCalloutPtr`).
    pub struct CalloutPtr(CalloutFn);
}

width::fn_ptr! {
    /// A [`SubstituteCaseCalloutFn`] of code units `U` as a value verified
    /// code can store and move (`ExCaseCalloutPtr`).
    pub struct CaseCalloutPtr<U>(SubstituteCaseCalloutFn<U>);
}

verus! {

// C function pointers, which Verus does not model: verified code moves
// them as opaque values (S-rf2). Ordinary builds never construct these.
// Verus asks a proxy to be as visible as its type, which is `pub` as the
// exports name it.
#[doc(hidden)]
#[allow(dead_code, missing_debug_implementations)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRecursionGuardPtr(RecursionGuardPtr);

#[doc(hidden)]
#[allow(dead_code, missing_debug_implementations)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCalloutPtr(CalloutPtr);

#[doc(hidden)]
#[allow(dead_code, missing_debug_implementations)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
pub struct ExCaseCalloutPtr<U>(CaseCalloutPtr<U>);

/// A compile recursion guard and its data
/// (`pcre2_set_compile_recursion_guard`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct GuardHook {
    pub(crate) f: Option<RecursionGuardPtr>,
    pub(crate) data: *mut c_void,
}

/// A callout or substitute callout and its data (`pcre2_set_callout`,
/// `pcre2_set_substitute_callout`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CalloutHook {
    pub(crate) f: Option<CalloutPtr>,
    pub(crate) data: *mut c_void,
}

/// A substitute case callout in code units `U` and its data
/// (`pcre2_set_substitute_case_callout`).
#[repr(C)]
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub(crate) struct CaseCalloutHook<U> {
    pub(crate) f: Option<CaseCalloutPtr<U>>,
    pub(crate) data: *mut c_void,
}

// By hand: derive would bound U: Clone and U: Copy, which a function
// pointer of U does not need.
impl<U> Clone for CaseCalloutHook<U> {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl<U> Copy for CaseCalloutHook<U> {}

/// A JIT stack callback in code units `U` and its data
/// (`pcre2_jit_stack_assign`).
#[repr(C)]
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
pub(crate) struct JitHook<U> {
    pub(crate) f: Option<crate::jit::JitCallbackPtr<U>>,
    pub(crate) data: *mut c_void,
}

// By hand, as for CaseCalloutHook.
impl<U> Clone for JitHook<U> {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl<U> Copy for JitHook<U> {}

/// No callout.
pub(crate) exec const NO_CALLOUT: CalloutHook = CalloutHook { f: None, data: ptr::null_mut() };

impl<U> MatchContext<U> {
    /// The callout and its data (`pcre2_set_callout`).
    pub(crate) fn callout_hook(&self) -> CalloutHook {
        self.callout
    }

    /// The match limits (`pcre2_set_match_limit` and the rest).
    pub(crate) fn limits(&self) -> MatchLimits {
        self.limits
    }
}

/// No case callout.
fn no_case_callout<U>() -> (r: CaseCalloutHook<U>)
    ensures
        r.f is None,
{
    CaseCalloutHook { f: None, data: ptr::null_mut() }
}

/// libc's allocator (`Memctl::DEFAULT`).
///
/// Trusted (S-ce1): a constant of an opaque type.
#[verifier::external_body]
pub(crate) const DEFAULT_MEMCTL: Memctl = Memctl::DEFAULT;

/// `cg_pcre2::defaults::MAX_VARLOOKBEHIND`, outside `verus!`: its value is
/// not stated (S-ce2, as S-cc2).
#[verifier::external_body]
const D_MAX_VARLOOKBEHIND: u32 = cg_pcre2::defaults::MAX_VARLOOKBEHIND;

// pcre2_set_optimize directives (pcre2.h).
const OPTIMIZATION_NONE: u32 = 0;
const OPTIMIZATION_FULL: u32 = 1;
const AUTO_POSSESS: u32 = 64;
const START_OPTIMIZE_OFF: u32 = 69;

/// `pcre2_general_context` of code units `U`: opaque to C.
#[repr(C)]
#[derive(Clone, Debug)]
#[verifier::reject_recursive_types(U)]
pub struct GeneralContext<U = u8> {
    magic: u64,
    memctl: Memctl,
    unit: PhantomData<U>,
}

/// `pcre2_compile_context` of code units `U`: opaque to C. The fields
/// are upstream's.
#[repr(C)]
#[derive(Clone, Debug)]
#[verifier::reject_recursive_types(U)]
pub struct CompileContext<U = u8> {
    magic: u64,
    memctl: Memctl,
    stack_guard: GuardHook,
    /// The caller's tables, read when a pattern is compiled (as upstream).
    tables: *const u8,
    max_pattern_length: Pcre2Size,
    max_pattern_compiled_length: Pcre2Size,
    bsr: u32,
    newline: u32,
    parens_nest_limit: u32,
    extra_options: u32,
    max_varlookbehind: u32,
    optimization_flags: u32,
    unit: PhantomData<U>,
}

// Unit is crate-private and sealed; the bound is the Object impl's.
#[allow(private_bounds)]
impl<U> CompileContext<U> where CompileContext<U>: Object {
    /// Upstream's `default_compile_context`, allocated with `memctl`.
    fn new(memctl: Memctl) -> (r: Self)
        ensures
            r.magic == Self::MAGIC,
            r.memctl == memctl,
            r.stack_guard.f is None && r.stack_guard.data@.addr == 0,
            r.tables == ptr::null::<u8>(),
            r.max_pattern_length == UNSET,
            r.max_pattern_compiled_length == UNSET,
            r.bsr == crate::D_BSR,
            r.newline == crate::D_NEWLINE,
            r.parens_nest_limit == crate::D_PARENS_NEST_LIMIT,
            r.extra_options == 0,
            r.max_varlookbehind == D_MAX_VARLOOKBEHIND,
            r.optimization_flags == OPTIMIZATION_ALL,
    {
        CompileContext {
            magic: Self::MAGIC,
            memctl,
            stack_guard: GuardHook { f: None, data: ptr::null_mut() },
            tables: ptr::null(),
            max_pattern_length: UNSET,
            max_pattern_compiled_length: UNSET,
            bsr: crate::D_BSR,
            newline: crate::D_NEWLINE,
            parens_nest_limit: crate::D_PARENS_NEST_LIMIT,
            extra_options: 0,
            max_varlookbehind: D_MAX_VARLOOKBEHIND,
            optimization_flags: OPTIMIZATION_ALL,
            unit: PhantomData,
        }
    }
}

/// `pcre2_match_context` of code units `U`: opaque to C. The fields are
/// upstream's.
#[repr(C)]
#[derive(Clone, Debug)]
#[verifier::reject_recursive_types(U)]
pub struct MatchContext<U = u8> {
    magic: u64,
    memctl: Memctl,
    callout: CalloutHook,
    substitute_callout: CalloutHook,
    substitute_case_callout: CaseCalloutHook<U>,
    jit_stack: JitHook<U>,
    limits: MatchLimits,
}

// Unit is crate-private and sealed; the bound is the Object impl's.
#[allow(private_bounds)]
impl<U> MatchContext<U> where MatchContext<U>: Object {
    /// Upstream's `default_match_context`, allocated with `memctl`.
    fn new(memctl: Memctl) -> (r: Self)
        ensures
            r.magic == Self::MAGIC,
            r.memctl == memctl,
            r.callout.f is None && r.callout.data@.addr == 0,
            r.substitute_callout.f is None && r.substitute_callout.data@.addr == 0,
            r.jit_stack.f is None && r.jit_stack.data@.addr == 0,
            r.limits.offset_limit == UNSET,
    {
        MatchContext {
            magic: Self::MAGIC,
            memctl,
            callout: CalloutHook { f: None, data: ptr::null_mut() },
            substitute_callout: CalloutHook { f: None, data: ptr::null_mut() },
            substitute_case_callout: no_case_callout(),
            jit_stack: JitHook { f: None, data: ptr::null_mut() },
            limits: MatchLimits::default(),
        }
    }
}

/// What a context lookup or setter returns for its context argument:
/// `PCRE2_ERROR_NULL` for NULL, `PCRE2_ERROR_BADMAGIC` for a pointer
/// without `T`'s magic word, and `ok` for a live context.
pub(crate) open spec fn context_rc<T: Object>(obj: CObj<T>, ok: c_int) -> c_int {
    if obj.ptr()@.addr == 0 {
        codes::ERROR_NULL
    } else if obj.magic() != T::MAGIC {
        codes::ERROR_BADMAGIC
    } else {
        ok
    }
}

/// A setter's effect on its context: `set` (the context before, with
/// one field changed) when it returns 0, and nothing otherwise.
pub(crate) open spec fn stores<T: Object>(before: CObj<T>, after: CObj<T>, r: c_int, set: T) -> bool {
    if r == 0 {
        after.value() == set
    } else {
        after.value() == before.value()
    }
}

/// The allocator a new object uses: the general context's, or libc's for
/// NULL. `Err(PCRE2_ERROR_BADMAGIC)` for a pointer without the general
/// context magic word of the width.
pub(crate) fn memctl_of_in<U>(
    gcontext: *const GeneralContext<U>,
    Tracked(obj): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: Result<Memctl, c_int>)
    where GeneralContext<U>: Object,
    requires
        obj.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        gcontext@.addr == 0 ==> r == Ok::<Memctl, c_int>(DEFAULT_MEMCTL),
        gcontext@.addr != 0 && obj.magic() != GeneralContext::<U>::MAGIC ==> r == Err::<
            Memctl,
            c_int,
        >(codes::ERROR_BADMAGIC),
        obj.is_live() ==> r == Ok::<Memctl, c_int>(object_memctl(obj.value())),
{
    let gc = get_opt_in(gcontext, Tracked(obj))?;
    Ok(match gc {
        Some(g) => g.memctl(),
        None => DEFAULT_MEMCTL,
    })
}

/// Copies a context with its own allocator; NULL for NULL, a foreign
/// pointer, or no memory.
pub(crate) fn copy_in<T: Object + Clone>(p: *const T, Tracked(obj): Tracked<&CObj<T>>) -> (r: *mut T)
    requires
        obj.ptr() == p as *mut T,
    ensures
        !obj.is_live() ==> r@.addr == 0,
{
    match get_in(p, Tracked(obj)) {
        Ok(cx) => into_raw(cx.clone()),
        Err(_) => ptr::null_mut(),
    }
}

/// `pcre2_general_context_create`'s body: a context for `memctl`.
fn general_context_create_in<U>(memctl: Memctl) -> *mut GeneralContext<U>
    where GeneralContext<U>: Object,
{
    into_raw(GeneralContext { magic: GeneralContext::<U>::MAGIC, memctl, unit: PhantomData })
}

/// `pcre2_compile_context_create`'s lookup: NULL for a foreign
/// `gcontext` or no memory.
fn compile_context_create_in<U>(
    gcontext: *const GeneralContext<U>,
    Tracked(obj): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: *mut CompileContext<U>)
    where GeneralContext<U>: Object, CompileContext<U>: Object,
    requires
        obj.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        gcontext@.addr != 0 && obj.magic() != GeneralContext::<U>::MAGIC ==> r@.addr == 0,
{
    match memctl_of_in(gcontext, Tracked(obj)) {
        Ok(memctl) => into_raw(CompileContext::<U>::new(memctl)),
        Err(_) => ptr::null_mut(),
    }
}

/// [`compile_context_create_in`] for a match context.
fn match_context_create_in<U>(
    gcontext: *const GeneralContext<U>,
    Tracked(obj): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: *mut MatchContext<U>)
    where GeneralContext<U>: Object, MatchContext<U>: Object,
    requires
        obj.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        gcontext@.addr != 0 && obj.magic() != GeneralContext::<U>::MAGIC ==> r@.addr == 0,
{
    match memctl_of_in(gcontext, Tracked(obj)) {
        Ok(memctl) => into_raw(MatchContext::<U>::new(memctl)),
        Err(_) => ptr::null_mut(),
    }
}

/// `pcre2_set_bsr`: `PCRE2_BSR_UNICODE` or `PCRE2_BSR_ANYCRLF`, and
/// otherwise `PCRE2_ERROR_BADDATA`, changing nothing (`stores`).
fn set_bsr_in<U>(
    ccontext: *mut CompileContext<U>,
    value: u32,
    Tracked(obj): Tracked<&mut CObj<CompileContext<U>>>,
) -> (r: c_int)
    where CompileContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(
            *old(obj),
            if value == BSR_UNICODE || value == BSR_ANYCRLF {
                0
            } else {
                codes::ERROR_BADDATA
            },
        ),
        stores(*old(obj), *final(obj), r, CompileContext { bsr: value, ..old(obj).value() }),
{
    match get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => match value {
            BSR_UNICODE | BSR_ANYCRLF => {
                cx.bsr = value;
                0
            },
            _ => codes::ERROR_BADDATA,
        },
        Err(rc) => rc,
    }
}

/// `pcre2_set_newline`: one of `PCRE2_NEWLINE_CR` .. `PCRE2_NEWLINE_NUL`,
/// and otherwise `PCRE2_ERROR_BADDATA`, changing nothing (`stores`).
fn set_newline_in<U>(
    ccontext: *mut CompileContext<U>,
    newline: u32,
    Tracked(obj): Tracked<&mut CObj<CompileContext<U>>>,
) -> (r: c_int)
    where CompileContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(
            *old(obj),
            if NEWLINE_CR <= newline <= NEWLINE_NUL {
                0
            } else {
                codes::ERROR_BADDATA
            },
        ),
        stores(*old(obj), *final(obj), r, CompileContext { newline: newline, ..old(obj).value() }),
{
    match get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => {
            if (NEWLINE_CR..=NEWLINE_NUL).contains(&newline) {
                cx.newline = newline;
                0
            } else {
                codes::ERROR_BADDATA
            }
        },
        Err(rc) => rc,
    }
}

/// The optimization flags after applying a `pcre2_set_optimize`
/// directive, or `None` for an unknown directive: the known ones are
/// exactly `PCRE2_OPTIMIZATION_NONE`, `PCRE2_OPTIMIZATION_FULL` and 64 to
/// 69.
fn apply_optimize(flags: u32, directive: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> (directive == OPTIMIZATION_NONE || directive == OPTIMIZATION_FULL
            || AUTO_POSSESS <= directive <= START_OPTIMIZE_OFF),
        directive == OPTIMIZATION_NONE ==> r == Some(0u32),
        directive == OPTIMIZATION_FULL ==> r == Some(OPTIMIZATION_ALL),
{
    match directive {
        OPTIMIZATION_NONE => Some(0),
        OPTIMIZATION_FULL => Some(OPTIMIZATION_ALL),
        AUTO_POSSESS..=START_OPTIMIZE_OFF => {
            // Even directives from 64 switch a flag on, odd ones off; the
            // flag is bit (directive / 2 - 32).
            let bit = match (directive - AUTO_POSSESS) / 2 {
                0 => OPTIM_AUTO_POSSESS,
                1 => OPTIM_DOTSTAR_ANCHOR,
                _ => OPTIM_START_OPTIMIZE,
            };
            Some(
                if directive & 1 == 0 {
                    flags | bit
                } else {
                    flags & !bit
                },
            )
        },
        _ => None,
    }
}

/// `pcre2_set_optimize`: an unknown directive is `PCRE2_ERROR_BADOPTION`
/// (not `BADDATA`), as upstream, and changes nothing (`stores`).
fn set_optimize_in<U>(
    ccontext: *mut CompileContext<U>,
    directive: u32,
    Tracked(obj): Tracked<&mut CObj<CompileContext<U>>>,
) -> (r: c_int)
    where CompileContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(
            *old(obj),
            if directive == OPTIMIZATION_NONE || directive == OPTIMIZATION_FULL || AUTO_POSSESS
                <= directive <= START_OPTIMIZE_OFF {
                0
            } else {
                codes::ERROR_BADOPTION
            },
        ),
        stores(*old(obj), *final(obj), r, CompileContext { optimization_flags: final(obj).value().optimization_flags, ..old(obj).value() }),
        r == 0 && directive == OPTIMIZATION_NONE ==> final(obj).value().optimization_flags == 0,
        r == 0 && directive == OPTIMIZATION_FULL ==> final(obj).value().optimization_flags
            == OPTIMIZATION_ALL,
{
    match get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => match apply_optimize(cx.optimization_flags, directive) {
            Some(flags) => {
                cx.optimization_flags = flags;
                0
            },
            None => codes::ERROR_BADOPTION,
        },
        Err(rc) => rc,
    }
}

/// A compile context field that a `pcre2_set_*` export stores as given,
/// with its new value.
enum CompileField {
    /// `pcre2_set_character_tables`.
    Tables(*const u8),
    /// `pcre2_set_compile_extra_options`.
    ExtraOptions(u32),
    /// `pcre2_set_parens_nest_limit`.
    ParensNestLimit(u32),
    /// `pcre2_set_max_pattern_length`.
    MaxPatternLength(Pcre2Size),
    /// `pcre2_set_max_pattern_compiled_length`.
    MaxPatternCompiledLength(Pcre2Size),
    /// `pcre2_set_max_varlookbehind`.
    MaxVarlookbehind(u32),
    /// `pcre2_set_compile_recursion_guard`.
    StackGuard(GuardHook),
}

/// `cx` with `field` stored.
spec fn with_compile_field<U>(cx: CompileContext<U>, field: CompileField) -> CompileContext<U> {
    match field {
        CompileField::Tables(v) => CompileContext { tables: v, ..cx },
        CompileField::ExtraOptions(v) => CompileContext { extra_options: v, ..cx },
        CompileField::ParensNestLimit(v) => CompileContext { parens_nest_limit: v, ..cx },
        CompileField::MaxPatternLength(v) => CompileContext { max_pattern_length: v, ..cx },
        CompileField::MaxPatternCompiledLength(v) => CompileContext {
            max_pattern_compiled_length: v,
            ..cx
        },
        CompileField::MaxVarlookbehind(v) => CompileContext { max_varlookbehind: v, ..cx },
        CompileField::StackGuard(v) => CompileContext { stack_guard: v, ..cx },
    }
}

/// A match context field that a `pcre2_set_*` export stores as given,
/// with its new value.
#[verifier::reject_recursive_types(U)]
enum MatchField<U> {
    /// `pcre2_set_match_limit`.
    MatchLimit(u32),
    /// `pcre2_set_depth_limit` and `pcre2_set_recursion_limit`.
    DepthLimit(u32),
    /// `pcre2_set_heap_limit`.
    HeapLimit(u32),
    /// `pcre2_set_offset_limit`.
    OffsetLimit(Pcre2Size),
    /// `pcre2_set_callout`.
    Callout(CalloutHook),
    /// `pcre2_set_substitute_callout`.
    SubstituteCallout(CalloutHook),
    /// `pcre2_set_substitute_case_callout`.
    SubstituteCaseCallout(CaseCalloutHook<U>),
    /// `pcre2_jit_stack_assign`.
    JitStack(JitHook<U>),
}

/// `cx` with `field` stored.
spec fn with_match_field<U>(cx: MatchContext<U>, field: MatchField<U>) -> MatchContext<U> {
    match field {
        MatchField::MatchLimit(v) => MatchContext {
            limits: MatchLimits { match_limit: v, ..cx.limits },
            ..cx
        },
        MatchField::DepthLimit(v) => MatchContext {
            limits: MatchLimits { depth_limit: v, ..cx.limits },
            ..cx
        },
        MatchField::HeapLimit(v) => MatchContext {
            limits: MatchLimits { heap_limit: v, ..cx.limits },
            ..cx
        },
        MatchField::OffsetLimit(v) => MatchContext {
            limits: MatchLimits { offset_limit: v, ..cx.limits },
            ..cx
        },
        MatchField::Callout(v) => MatchContext { callout: v, ..cx },
        MatchField::SubstituteCallout(v) => MatchContext { substitute_callout: v, ..cx },
        MatchField::SubstituteCaseCallout(v) => MatchContext { substitute_case_callout: v, ..cx },
        MatchField::JitStack(v) => MatchContext { jit_stack: v, ..cx },
    }
}

/// The compile context setters that store their value as given: 0 for a
/// live context.
fn set_compile_field_in<U>(
    ccontext: *mut CompileContext<U>,
    field: CompileField,
    Tracked(obj): Tracked<&mut CObj<CompileContext<U>>>,
) -> (r: c_int)
    where CompileContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(*old(obj), 0),
        stores(*old(obj), *final(obj), r, with_compile_field(old(obj).value(), field)),
{
    match get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => {
            match field {
                CompileField::Tables(v) => cx.tables = v,
                CompileField::ExtraOptions(v) => cx.extra_options = v,
                CompileField::ParensNestLimit(v) => cx.parens_nest_limit = v,
                CompileField::MaxPatternLength(v) => cx.max_pattern_length = v,
                CompileField::MaxPatternCompiledLength(v) => cx.max_pattern_compiled_length = v,
                CompileField::MaxVarlookbehind(v) => cx.max_varlookbehind = v,
                CompileField::StackGuard(v) => cx.stack_guard = v,
            }
            0
        },
        Err(rc) => rc,
    }
}

/// The match context setters that store their value as given: 0 for a
/// live context.
fn set_match_field_in<U>(
    mcontext: *mut MatchContext<U>,
    field: MatchField<U>,
    Tracked(obj): Tracked<&mut CObj<MatchContext<U>>>,
) -> (r: c_int)
    where MatchContext<U>: Object,
    requires
        old(obj).ptr() == mcontext,
    ensures
        r == context_rc(*old(obj), 0),
        stores(*old(obj), *final(obj), r, with_match_field(old(obj).value(), field)),
{
    match get_mut_in(mcontext, Tracked(obj)) {
        Ok(cx) => {
            match field {
                MatchField::MatchLimit(v) => cx.limits.match_limit = v,
                MatchField::DepthLimit(v) => cx.limits.depth_limit = v,
                MatchField::HeapLimit(v) => cx.limits.heap_limit = v,
                MatchField::OffsetLimit(v) => cx.limits.offset_limit = v,
                MatchField::Callout(v) => cx.callout = v,
                MatchField::SubstituteCallout(v) => cx.substitute_callout = v,
                MatchField::SubstituteCaseCallout(v) => cx.substitute_case_callout = v,
                MatchField::JitStack(v) => cx.jit_stack = v,
            }
            0
        },
        Err(rc) => rc,
    }
}


} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC on creation and only ever changed by object::free.
unsafe impl<U: Unit> Object for GeneralContext<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3gc", U::TAG);

    closed spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC on creation and only ever changed by object::free.
unsafe impl<U: Unit> Object for CompileContext<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3cc", U::TAG);

    closed spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC on creation and only ever changed by object::free.
unsafe impl<U: Unit> Object for MatchContext<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3mc", U::TAG);

    closed spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

impl GuardHook {
    fn new(f: Option<RecursionGuardPtr>, data: *mut c_void) -> (r: Self)
        ensures
            r.f == f && r.data == data,
    {
        GuardHook { f, data }
    }
}

impl CalloutHook {
    pub(crate) fn new(f: Option<CalloutPtr>, data: *mut c_void) -> (r: Self)
        ensures
            r.f == f && r.data == data,
    {
        CalloutHook { f, data }
    }

    /// The callout and its data, if one is set.
    // Verus does not support `Option::map` with a closure.
    #[allow(clippy::manual_map)]
    pub(crate) fn parts(self) -> (r: Option<(CalloutPtr, *mut c_void)>)
        ensures
            r is None <==> self.f is None,
            r matches Some(p) ==> self.f == Some(p.0) && p.1 == self.data,
    {
        match self.f {
            Some(f) => Some((f, self.data)),
            None => None,
        }
    }
}

impl<U> CaseCalloutHook<U> {
    fn new(f: Option<CaseCalloutPtr<U>>, data: *mut c_void) -> (r: Self)
        ensures
            r.f == f && r.data == data,
    {
        CaseCalloutHook { f, data }
    }
}

impl<U> MatchContext<U> {
    /// The substitute callout and its data (`pcre2_substitute`).
    pub(crate) fn substitute_callout(&self) -> (Option<CalloutPtr>, *mut c_void) {
        (self.substitute_callout.f, self.substitute_callout.data)
    }

    /// The substitute case callout and its data (`pcre2_substitute`).
    pub(crate) fn substitute_case_callout(&self) -> (Option<CaseCalloutPtr<U>>, *mut c_void) {
        (self.substitute_case_callout.f, self.substitute_case_callout.data)
    }
}

/// The allocator a new object uses ([`memctl_of_in`], minting the
/// general context's token), for the entry points of other files.
///
/// # Safety
///
/// `gcontext` is NULL or a live general context from this library.
#[cfg(test)]
pub(crate) unsafe fn memctl_of<U: Unit>(
    gcontext: *const GeneralContext<U>,
) -> Result<Memctl, c_int> {
    // SAFETY: the caller contract above is c_object's.
    memctl_of_in(gcontext, unsafe { object::c_object(gcontext) })
}

/// The caller's character tables, copied (`*tables`, `TABLES_LENGTH`
/// bytes, unaligned).
///
/// Trusted (S-cr18): upstream's contract for `pcre2_set_character_tables`:
/// tables set on a compile context point to `TABLES_LENGTH` readable
/// bytes.
///
/// # Safety
///
/// `tables` points to `TABLES_LENGTH` readable bytes, as
/// `pcre2_set_character_tables`' caller promises.
#[verifier::external_body]
#[inline(always)]
unsafe fn copy_caller_tables(tables: *const u8) -> Arc<[u8; TABLES_LENGTH]> {
    // SAFETY: the contract above; read_unaligned needs no alignment.
    Arc::new(unsafe { tables.cast::<[u8; TABLES_LENGTH]>().read_unaligned() })
}

/// The compile context's recursion guard as the engine's
/// [`RecursionGuard`] ([`guard_calling`]); `None` when none is set.
// Verus does not support `Option::map` with a closure.
#[allow(clippy::manual_map)]
fn recursion_guard_of(hook: GuardHook) -> (r: Option<RecursionGuard>)
    ensures
        r is None <==> hook.f is None,
{
    match hook.f {
        Some(f) => Some(guard_calling(f, hook.data)),
        None => None,
    }
}

/// The engine's [`RecursionGuard`] calling the caller's function `f`
/// with `data`, with cancellation disabled (design 5.3 rule 9).
///
/// Trusted (S-rf2): a closure over the caller's C function pointer, which
/// Verus does not support; upstream's contract for the guard: the
/// caller's function, called with its own data during `pcre2_compile`.
#[verifier::external_body]
#[inline(always)]
fn guard_calling(f: RecursionGuardPtr, data: *mut c_void) -> RecursionGuard {
    // An address, so the closure is Send + Sync; it is only passed back
    // to the caller's guard.
    let data = data as usize;
    RecursionGuard::new(move |depth| {
        let call = || {
            // SAFETY: the contract above.
            unsafe { (f.0)(depth, data as *mut c_void) }
        };
        crate::cancel::call_back(call) != 0
    })
}

/// [`compile_options`]' body, over the compile context's token: NULL is
/// the defaults with `options`, a foreign pointer `PCRE2_ERROR_BADMAGIC`,
/// and a live context its own settings.
pub(crate) fn compile_options_in<U>(
    ccontext: *const CompileContext<U>,
    options: u32,
    Tracked(obj): Tracked<&CObj<CompileContext<U>>>,
) -> (r: Result<CompileOptions, c_int>)
    where CompileContext<U>: Object,
    requires
        obj.ptr() == ccontext as *mut CompileContext<U>,
    ensures
        ccontext@.addr != 0 && obj.magic() != CompileContext::<U>::MAGIC ==> r == Err::<CompileOptions, c_int>(
            codes::ERROR_BADMAGIC,
        ),
        r matches Ok(o) ==> o.options == options,
        ccontext@.addr == 0 ==> (r matches Ok(o) && o.tables is None && o.recursion_guard is None),
{
    let Some(cx) = object::get_opt_in(ccontext, Tracked(obj))? else {
        return Ok(CompileOptions::with_options(options));
    };
    let tables = if cx.tables.is_null() {
        None
    } else {
        // SAFETY: a compile context's tables pointer is the one
        // pcre2_set_character_tables was given, whose caller promises
        // TABLES_LENGTH readable bytes.
        Some(unsafe { copy_caller_tables(cx.tables) })
    };
    Ok(CompileOptions {
        options,
        extra_options: cx.extra_options,
        newline: cx.newline,
        bsr: cx.bsr,
        parens_nest_limit: cx.parens_nest_limit,
        max_pattern_length: cx.max_pattern_length,
        max_pattern_compiled_length: cx.max_pattern_compiled_length,
        max_varlookbehind: cx.max_varlookbehind,
        optimization_flags: cx.optimization_flags,
        tables,
        recursion_guard: recursion_guard_of(cx.stack_guard),
    })
}

/// The engine's compile options for a `pcre2_compile` call: the options
/// word plus the compile context's settings (upstream's defaults for a
/// NULL context). The character tables are copied here, as upstream reads
/// them at compile time. `Err(PCRE2_ERROR_BADMAGIC)` for a pointer without
/// the compile context magic word of the width.
///
/// # Safety
///
/// `ccontext` is NULL or a live compile context from this library; tables
/// set on it point to `TABLES_LENGTH` readable bytes (upstream's contract
/// for `pcre2_set_character_tables`).
#[cfg(test)]
pub(crate) unsafe fn compile_options<U: Unit>(
    ccontext: *const CompileContext<U>,
    options: u32,
) -> Result<CompileOptions, c_int> {
    // SAFETY: the caller contract above is c_object's.
    compile_options_in(ccontext, options, unsafe { object::c_object(ccontext) })
}


/// [`match_options`]' body, over the match context's token: NULL is the
/// default limits, a foreign pointer `PCRE2_ERROR_BADMAGIC`, and a live
/// context its own limits.
fn match_options_in<U>(
    mcontext: *const MatchContext<U>,
    options: u32,
    Tracked(obj): Tracked<&CObj<MatchContext<U>>>,
) -> (r: Result<(MatchOptions, Option<&MatchContext<U>>), c_int>)
    where MatchContext<U>: Object,
    requires
        obj.ptr() == mcontext as *mut MatchContext<U>,
    ensures
        mcontext@.addr != 0 && obj.magic() != MatchContext::<U>::MAGIC ==> r == Err::<(MatchOptions, Option<&MatchContext<U>>), c_int>(
            codes::ERROR_BADMAGIC,
        ),
        r matches Ok(o) ==> o.0.options == options,
        r matches Ok(o) ==> (obj.is_live() ==> o.0.limits == obj.value().limits),
        r matches Ok(o) ==> (o.1 is Some <==> obj.is_live()),
        r matches Ok(o) ==> (o.1 matches Some(c) ==> *c == obj.value()),
{
    let cx = object::get_opt_in(mcontext, Tracked(obj))?;
    Ok(match cx {
        Some(c) => (MatchOptions { options, limits: c.limits }, Some(c)),
        None => (MatchOptions { options, limits: MatchLimits::default() }, None),
    })
}

/// The engine's match options for a match call: the options word plus the
/// match context's limits (upstream's defaults for a NULL context), and the
/// context itself (`None` for NULL) for [`callout_of`], from one read of
/// the context.
/// `Err(PCRE2_ERROR_BADMAGIC)` for a pointer without the match context
/// magic word of the width.
///
/// # Safety
///
/// `mcontext` is NULL or a live match context from this library.
pub(crate) unsafe fn match_options<'a, U: Unit>(
    mcontext: *const MatchContext<U>,
    options: u32,
) -> (r: Result<(MatchOptions, Option<&'a MatchContext<U>>), c_int>)
    ensures
        r matches Ok(o) ==> o.0.options == options,
{
    // SAFETY: the caller contract above is c_object's.
    match_options_in(mcontext, options, unsafe { object::c_object(mcontext) })
}

/// The callout and its data of a match call's context, as [`match_options`]
/// returned it: none for NULL. Read only when the matcher runs, so a call
/// the native code answers never loads it.
pub(crate) fn callout_of<U>(cx: Option<&MatchContext<U>>) -> CalloutHook {
    match cx {
        Some(c) => c.callout_hook(),
        None => NO_CALLOUT,
    }
}

/// The JIT stack callback and its data of a match call's context, as
/// [`match_options`] returned it: none for NULL.
pub(crate) fn jit_stack_of<U>(cx: Option<&MatchContext<U>>) -> (r: JitHook<U>)
    ensures
        cx is None ==> r.f is None,
{
    match cx {
        Some(c) => c.jit_stack,
        None => JitHook { f: None, data: ptr::null_mut() },
    }
}

/// Stores `pcre2_jit_stack_assign`'s callback and data in the match
/// context at `mcontext`; NULL and foreign pointers are ignored, as the
/// function returns nothing.
///
/// # Safety
///
/// `mcontext` is NULL or a live match context from this library.
pub(crate) unsafe fn set_jit_stack<U: Unit>(
    mcontext: *mut MatchContext<U>,
    f: Option<crate::jit::JitCallbackPtr<U>>,
    data: *mut c_void,
) {
    // SAFETY: caller contract.
    let _ = unsafe { set_match_field(mcontext, MatchField::JitStack(JitHook { f, data })) };
}

} // verus!

verus! {

/// Copies a context with its own allocator ([`copy_in`], minting its
/// token); NULL for NULL, a foreign pointer, or no memory.
///
/// # Safety
///
/// `p` is NULL or a live `T` from this library.
pub(crate) unsafe fn copy<T: Object + Clone>(p: *const T) -> *mut T {
    guard(ptr::null_mut(), || {
        // SAFETY: the caller contract above is c_object's.
        copy_in(p, unsafe { object::c_object(p) })
    })
}

/// Frees an object ([`object::free_in`], minting its token); NULL and
/// foreign pointers are ignored.
///
/// # Safety
///
/// `p` is NULL or a `T` from this library that is not used again.
pub(crate) unsafe fn free<T: Object>(p: *mut T) {
    guard((), || {
        // SAFETY: the caller contract above is c_object_owned's.
        object::free_in(p, unsafe { object::c_object_owned(p) })
    })
}

// ---- General context ----

/// The body of `pcre2_general_context_create`.
///
/// # Safety
///
/// As the exports below.
unsafe fn general_context_create<U: Unit>(
    private_malloc: Option<MallocPtr>,
    private_free: Option<FreePtr>,
    memory_data: *mut c_void,
) -> *mut GeneralContext<U> {
    guard(ptr::null_mut(), || {
        general_context_create_in(Memctl::new(private_malloc, private_free, memory_data))
    })
}

/// The body of `pcre2_general_context_copy`.
///
/// # Safety
///
/// As the exports below.
unsafe fn general_context_copy<U: Unit>(
    gcontext: *mut GeneralContext<U>,
) -> *mut GeneralContext<U> {
    // SAFETY: caller contract.
    unsafe { copy(gcontext.cast_const()) }
}

/// The body of `pcre2_general_context_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn general_context_free<U: Unit>(gcontext: *mut GeneralContext<U>) {
    // SAFETY: caller contract.
    unsafe { free(gcontext) }
}

// ---- Compile context ----

/// The body of `pcre2_compile_context_create`.
///
/// # Safety
///
/// As the exports below.
unsafe fn compile_context_create<U: Unit>(
    gcontext: *mut GeneralContext<U>,
) -> *mut CompileContext<U> {
    let gcontext = gcontext.cast_const();
    guard(ptr::null_mut(), || {
        // SAFETY: the caller contract is c_object's.
        compile_context_create_in(gcontext, unsafe { object::c_object(gcontext) })
    })
}

/// The body of `pcre2_compile_context_copy`.
///
/// # Safety
///
/// As the exports below.
unsafe fn compile_context_copy<U: Unit>(
    ccontext: *mut CompileContext<U>,
) -> *mut CompileContext<U> {
    // SAFETY: caller contract.
    unsafe { copy(ccontext.cast_const()) }
}

/// The body of `pcre2_compile_context_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn compile_context_free<U: Unit>(ccontext: *mut CompileContext<U>) {
    // SAFETY: caller contract.
    unsafe { free(ccontext) }
}

/// The body of `pcre2_set_bsr`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_bsr<U: Unit>(ccontext: *mut CompileContext<U>, value: u32) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_bsr_in(ccontext, value, obj)
    })
}

/// The body of `pcre2_set_newline`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_newline<U: Unit>(ccontext: *mut CompileContext<U>, newline: u32) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_newline_in(ccontext, newline, obj)
    })
}

/// The shell of the compile context setters that store their value as
/// given ([`set_compile_field_in`], minting the context's token).
///
/// # Safety
///
/// `ccontext` is NULL or a live compile context from this library.
unsafe fn set_compile_field<U: Unit>(
    ccontext: *mut CompileContext<U>,
    field: CompileField,
) -> c_int {
    guard(codes::ERROR_INTERNAL, move || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_compile_field_in(ccontext, field, obj)
    })
}

/// The body of `pcre2_set_character_tables`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_character_tables<U: Unit>(
    ccontext: *mut CompileContext<U>,
    tables: *const u8,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::Tables(tables)) }
}

/// The body of `pcre2_set_compile_extra_options`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_compile_extra_options<U: Unit>(
    ccontext: *mut CompileContext<U>,
    options: u32,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::ExtraOptions(options)) }
}

/// The body of `pcre2_set_parens_nest_limit`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_parens_nest_limit<U: Unit>(ccontext: *mut CompileContext<U>, limit: u32) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::ParensNestLimit(limit)) }
}

/// The body of `pcre2_set_max_pattern_length`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_max_pattern_length<U: Unit>(
    ccontext: *mut CompileContext<U>,
    length: Pcre2Size,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::MaxPatternLength(length)) }
}

/// The body of `pcre2_set_max_pattern_compiled_length`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_max_pattern_compiled_length<U: Unit>(
    ccontext: *mut CompileContext<U>,
    length: Pcre2Size,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::MaxPatternCompiledLength(length)) }
}

/// The body of `pcre2_set_max_varlookbehind`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_max_varlookbehind<U: Unit>(ccontext: *mut CompileContext<U>, limit: u32) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::MaxVarlookbehind(limit)) }
}

/// The body of `pcre2_set_compile_recursion_guard`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_compile_recursion_guard<U: Unit>(
    ccontext: *mut CompileContext<U>,
    guard_fn: Option<RecursionGuardPtr>,
    user_data: *mut c_void,
) -> c_int {
    let hook = GuardHook::new(guard_fn, user_data);
    // SAFETY: caller contract.
    unsafe { set_compile_field(ccontext, CompileField::StackGuard(hook)) }
}

/// The body of `pcre2_set_optimize`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_optimize<U: Unit>(ccontext: *mut CompileContext<U>, directive: u32) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_optimize_in(ccontext, directive, obj)
    })
}

// ---- Match context ----

/// The body of `pcre2_match_context_create`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_context_create<U: Unit>(gcontext: *mut GeneralContext<U>) -> *mut MatchContext<U> {
    let gcontext = gcontext.cast_const();
    guard(ptr::null_mut(), || {
        // SAFETY: the caller contract is c_object's.
        match_context_create_in(gcontext, unsafe { object::c_object(gcontext) })
    })
}

/// The body of `pcre2_match_context_copy`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_context_copy<U: Unit>(mcontext: *mut MatchContext<U>) -> *mut MatchContext<U> {
    // SAFETY: caller contract.
    unsafe { copy(mcontext.cast_const()) }
}

/// The body of `pcre2_match_context_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn match_context_free<U: Unit>(mcontext: *mut MatchContext<U>) {
    // SAFETY: caller contract.
    unsafe { free(mcontext) }
}

/// The shell of the match context setters that store their value as
/// given ([`set_match_field_in`], minting the context's token).
///
/// # Safety
///
/// `mcontext` is NULL or a live match context from this library.
unsafe fn set_match_field<U: Unit>(
    mcontext: *mut MatchContext<U>,
    field: MatchField<U>,
) -> c_int {
    guard(codes::ERROR_INTERNAL, move || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(mcontext) };
        set_match_field_in(mcontext, field, obj)
    })
}

/// The body of `pcre2_set_match_limit`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_match_limit<U: Unit>(mcontext: *mut MatchContext<U>, limit: u32) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::MatchLimit(limit)) }
}

/// The body of `pcre2_set_depth_limit` and `pcre2_set_recursion_limit`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_depth_limit<U: Unit>(mcontext: *mut MatchContext<U>, limit: u32) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::DepthLimit(limit)) }
}

/// The body of `pcre2_set_heap_limit`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_heap_limit<U: Unit>(mcontext: *mut MatchContext<U>, limit: u32) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::HeapLimit(limit)) }
}

/// The body of `pcre2_set_offset_limit`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_offset_limit<U: Unit>(mcontext: *mut MatchContext<U>, limit: Pcre2Size) -> c_int {
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::OffsetLimit(limit)) }
}

/// The body of `pcre2_set_recursion_memory_management`: nothing.
///
/// # Safety
///
/// None: no argument is read.
unsafe fn set_recursion_memory_management<U: Unit>(
    _mcontext: *mut MatchContext<U>,
    _mymalloc: Option<MallocPtr>,
    _myfree: Option<FreePtr>,
    _mydata: *mut c_void,
) -> c_int {
    0
}

/// The body of `pcre2_set_callout`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_callout<U: Unit>(
    mcontext: *mut MatchContext<U>,
    callout: Option<CalloutPtr>,
    callout_data: *mut c_void,
) -> c_int {
    let hook = CalloutHook::new(callout, callout_data);
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::Callout(hook)) }
}

/// The body of `pcre2_set_substitute_callout`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_substitute_callout<U: Unit>(
    mcontext: *mut MatchContext<U>,
    substitute_callout: Option<CalloutPtr>,
    substitute_callout_data: *mut c_void,
) -> c_int {
    let hook = CalloutHook::new(substitute_callout, substitute_callout_data);
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::SubstituteCallout(hook)) }
}

/// The body of `pcre2_set_substitute_case_callout`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_substitute_case_callout<U: Unit>(
    mcontext: *mut MatchContext<U>,
    substitute_case_callout: Option<CaseCalloutPtr<U>>,
    substitute_case_callout_data: *mut c_void,
) -> c_int {
    let hook = CaseCalloutHook::new(substitute_case_callout, substitute_case_callout_data);
    // SAFETY: caller contract.
    unsafe { set_match_field(mcontext, MatchField::SubstituteCaseCallout(hook)) }
}

} // verus!

width::exports! {
    /// `pcre2_general_context *pcre2_general_context_create(void *(*private_malloc)(size_t, void *),
    ///   void (*private_free)(void *, void *), void *memory_data)`
    ///
    /// A NULL function means libc's, each independently, as upstream. The
    /// context's own block comes from `private_malloc`. NULL if it fails.
    ///
    /// # Safety
    ///
    /// The functions, if given, behave like `malloc` and `free` for blocks
    /// of the sizes asked, given `memory_data`.
    fn general_context_create [
        pcre2_general_context_create_8,
        pcre2_general_context_create_16,
        pcre2_general_context_create_32
    ] (
        private_malloc: Option<MallocPtr>,
        private_free: Option<FreePtr>,
        memory_data: *mut c_void,
    ) -> *mut GeneralContext<U>;

    /// `pcre2_general_context *pcre2_general_context_copy(pcre2_general_context *gcontext)`
    ///
    /// The copy's block comes from the context's own allocator. NULL for a
    /// NULL or foreign `gcontext` (upstream dereferences it).
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn general_context_copy [
        pcre2_general_context_copy_8,
        pcre2_general_context_copy_16,
        pcre2_general_context_copy_32
    ] (gcontext: *mut GeneralContext<U>) -> *mut GeneralContext<U>;

    /// `void pcre2_general_context_free(pcre2_general_context *gcontext)`
    ///
    /// NULL and foreign pointers are ignored.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a general context from this library that is
    /// not used again.
    fn general_context_free [
        pcre2_general_context_free_8,
        pcre2_general_context_free_16,
        pcre2_general_context_free_32
    ] (gcontext: *mut GeneralContext<U>);

    /// `pcre2_compile_context *pcre2_compile_context_create(pcre2_general_context *gcontext)`
    ///
    /// Upstream's defaults; the block comes from `gcontext`'s allocator
    /// (libc's for NULL), which the context keeps. NULL for a foreign
    /// `gcontext` or no memory.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn compile_context_create [
        pcre2_compile_context_create_8,
        pcre2_compile_context_create_16,
        pcre2_compile_context_create_32
    ] (gcontext: *mut GeneralContext<U>) -> *mut CompileContext<U>;

    /// `pcre2_compile_context *pcre2_compile_context_copy(pcre2_compile_context *ccontext)`
    ///
    /// NULL for a NULL or foreign `ccontext`, or no memory.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn compile_context_copy [
        pcre2_compile_context_copy_8,
        pcre2_compile_context_copy_16,
        pcre2_compile_context_copy_32
    ] (ccontext: *mut CompileContext<U>) -> *mut CompileContext<U>;

    /// `void pcre2_compile_context_free(pcre2_compile_context *ccontext)`
    ///
    /// NULL and foreign pointers are ignored.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a compile context from this library that is
    /// not used again.
    fn compile_context_free [
        pcre2_compile_context_free_8,
        pcre2_compile_context_free_16,
        pcre2_compile_context_free_32
    ] (ccontext: *mut CompileContext<U>);

    /// `int pcre2_set_bsr(pcre2_compile_context *ccontext, uint32_t value)`
    ///
    /// `PCRE2_BSR_UNICODE` or `PCRE2_BSR_ANYCRLF`; anything else is
    /// `PCRE2_ERROR_BADDATA` and changes nothing.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_bsr [pcre2_set_bsr_8, pcre2_set_bsr_16, pcre2_set_bsr_32]
        (ccontext: *mut CompileContext<U>, value: u32) -> c_int;

    /// `int pcre2_set_newline(pcre2_compile_context *ccontext, uint32_t newline)`
    ///
    /// One of `PCRE2_NEWLINE_CR` .. `PCRE2_NEWLINE_NUL`; anything else is
    /// `PCRE2_ERROR_BADDATA` and changes nothing.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_newline [pcre2_set_newline_8, pcre2_set_newline_16, pcre2_set_newline_32]
        (ccontext: *mut CompileContext<U>, newline: u32) -> c_int;

    /// `int pcre2_set_character_tables(pcre2_compile_context *ccontext, const uint8_t *tables)`
    ///
    /// The pointer is stored and the tables are read (copied into the
    /// pattern) by each `pcre2_compile` that uses the context, as upstream;
    /// NULL means the built-in tables.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library;
    /// `tables` is NULL or points to `PCRE2_CONFIG_TABLES_LENGTH` bytes that
    /// stay valid while compiles use the context.
    fn set_character_tables [
        pcre2_set_character_tables_8,
        pcre2_set_character_tables_16,
        pcre2_set_character_tables_32
    ] (ccontext: *mut CompileContext<U>, tables: *const u8) -> c_int;

    /// `int pcre2_set_compile_extra_options(pcre2_compile_context *ccontext, uint32_t options)`
    ///
    /// Stored as given; `pcre2_compile` checks the bits (error 117), as
    /// upstream.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_compile_extra_options [
        pcre2_set_compile_extra_options_8,
        pcre2_set_compile_extra_options_16,
        pcre2_set_compile_extra_options_32
    ] (ccontext: *mut CompileContext<U>, options: u32) -> c_int;

    /// `int pcre2_set_parens_nest_limit(pcre2_compile_context *ccontext, uint32_t limit)`
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_parens_nest_limit [
        pcre2_set_parens_nest_limit_8,
        pcre2_set_parens_nest_limit_16,
        pcre2_set_parens_nest_limit_32
    ] (ccontext: *mut CompileContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_max_pattern_length(pcre2_compile_context *ccontext, PCRE2_SIZE length)`
    ///
    /// The length is in code units.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_max_pattern_length [
        pcre2_set_max_pattern_length_8,
        pcre2_set_max_pattern_length_16,
        pcre2_set_max_pattern_length_32
    ] (ccontext: *mut CompileContext<U>, length: Pcre2Size) -> c_int;

    /// `int pcre2_set_max_pattern_compiled_length(pcre2_compile_context *ccontext, PCRE2_SIZE length)`
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_max_pattern_compiled_length [
        pcre2_set_max_pattern_compiled_length_8,
        pcre2_set_max_pattern_compiled_length_16,
        pcre2_set_max_pattern_compiled_length_32
    ] (ccontext: *mut CompileContext<U>, length: Pcre2Size) -> c_int;

    /// `int pcre2_set_max_varlookbehind(pcre2_compile_context *ccontext, uint32_t limit)`
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_max_varlookbehind [
        pcre2_set_max_varlookbehind_8,
        pcre2_set_max_varlookbehind_16,
        pcre2_set_max_varlookbehind_32
    ] (ccontext: *mut CompileContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_compile_recursion_guard(pcre2_compile_context *ccontext,
    ///   int (*guard)(uint32_t, void *), void *user_data)`
    ///
    /// Stored; each compile that uses the context hands it to the compiler
    /// (`CompileOptions::recursion_guard`). NULL removes it.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library;
    /// `guard`, if given, may be called with `user_data` during compiles
    /// that use the context.
    fn set_compile_recursion_guard [
        pcre2_set_compile_recursion_guard_8,
        pcre2_set_compile_recursion_guard_16,
        pcre2_set_compile_recursion_guard_32
    ] (
        ccontext: *mut CompileContext<U>,
        guard_fn: Option<RecursionGuardPtr>,
        user_data: *mut c_void,
    ) -> c_int;

    /// `int pcre2_set_optimize(pcre2_compile_context *ccontext, uint32_t directive)`
    ///
    /// `PCRE2_OPTIMIZATION_NONE`, `PCRE2_OPTIMIZATION_FULL`, or one of the
    /// `PCRE2_AUTO_POSSESS` .. `PCRE2_START_OPTIMIZE_OFF` switches;
    /// anything else is `PCRE2_ERROR_BADOPTION` (not `BADDATA`), as
    /// upstream.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live compile context from this library.
    fn set_optimize [pcre2_set_optimize_8, pcre2_set_optimize_16, pcre2_set_optimize_32]
        (ccontext: *mut CompileContext<U>, directive: u32) -> c_int;

    /// `pcre2_match_context *pcre2_match_context_create(pcre2_general_context *gcontext)`
    ///
    /// Upstream's defaults; the block comes from `gcontext`'s allocator
    /// (libc's for NULL), which the context keeps. NULL for a foreign
    /// `gcontext` or no memory.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn match_context_create [
        pcre2_match_context_create_8,
        pcre2_match_context_create_16,
        pcre2_match_context_create_32
    ] (gcontext: *mut GeneralContext<U>) -> *mut MatchContext<U>;

    /// `pcre2_match_context *pcre2_match_context_copy(pcre2_match_context *mcontext)`
    ///
    /// NULL for a NULL or foreign `mcontext`, or no memory.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn match_context_copy [
        pcre2_match_context_copy_8,
        pcre2_match_context_copy_16,
        pcre2_match_context_copy_32
    ] (mcontext: *mut MatchContext<U>) -> *mut MatchContext<U>;

    /// `void pcre2_match_context_free(pcre2_match_context *mcontext)`
    ///
    /// NULL and foreign pointers are ignored.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a match context from this library that is not
    /// used again.
    fn match_context_free [
        pcre2_match_context_free_8,
        pcre2_match_context_free_16,
        pcre2_match_context_free_32
    ] (mcontext: *mut MatchContext<U>);

    /// `int pcre2_set_match_limit(pcre2_match_context *mcontext, uint32_t limit)`
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn set_match_limit [pcre2_set_match_limit_8, pcre2_set_match_limit_16, pcre2_set_match_limit_32]
        (mcontext: *mut MatchContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_depth_limit(pcre2_match_context *mcontext, uint32_t limit)`
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn set_depth_limit [pcre2_set_depth_limit_8, pcre2_set_depth_limit_16, pcre2_set_depth_limit_32]
        (mcontext: *mut MatchContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_recursion_limit(pcre2_match_context *mcontext, uint32_t limit)`
    ///
    /// The obsolete name of `pcre2_set_depth_limit`, as upstream.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn set_depth_limit [
        pcre2_set_recursion_limit_8,
        pcre2_set_recursion_limit_16,
        pcre2_set_recursion_limit_32
    ] (mcontext: *mut MatchContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_heap_limit(pcre2_match_context *mcontext, uint32_t limit)`
    ///
    /// The limit is in KiB.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn set_heap_limit [pcre2_set_heap_limit_8, pcre2_set_heap_limit_16, pcre2_set_heap_limit_32]
        (mcontext: *mut MatchContext<U>, limit: u32) -> c_int;

    /// `int pcre2_set_offset_limit(pcre2_match_context *mcontext, PCRE2_SIZE limit)`
    ///
    /// A match with a limit set needs a pattern compiled with
    /// `PCRE2_USE_OFFSET_LIMIT` (`PCRE2_ERROR_BADOFFSETLIMIT` otherwise).
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library.
    fn set_offset_limit [
        pcre2_set_offset_limit_8,
        pcre2_set_offset_limit_16,
        pcre2_set_offset_limit_32
    ] (mcontext: *mut MatchContext<U>, limit: Pcre2Size) -> c_int;

    /// `int pcre2_set_recursion_memory_management(pcre2_match_context *mcontext,
    ///   void *(*mymalloc)(size_t, void *), void (*myfree)(void *, void *), void *mydata)`
    ///
    /// Obsolete since 10.30: does nothing and returns 0, touching no
    /// argument (NULL included), as upstream.
    ///
    /// # Safety
    ///
    /// None: no argument is read.
    fn set_recursion_memory_management [
        pcre2_set_recursion_memory_management_8,
        pcre2_set_recursion_memory_management_16,
        pcre2_set_recursion_memory_management_32
    ] (
        mcontext: *mut MatchContext<U>,
        mymalloc: Option<MallocPtr>,
        myfree: Option<FreePtr>,
        mydata: *mut c_void,
    ) -> c_int;

    /// `int pcre2_set_callout(pcre2_match_context *mcontext,
    ///   int (*callout)(pcre2_callout_block *, void *), void *callout_data)`
    ///
    /// Stored for the matcher's callouts. NULL removes it.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library;
    /// `callout`, if given, may be called with `callout_data` during
    /// matches that use the context.
    fn set_callout [pcre2_set_callout_8, pcre2_set_callout_16, pcre2_set_callout_32] (
        mcontext: *mut MatchContext<U>,
        callout: Option<CalloutPtr>,
        callout_data: *mut c_void,
    ) -> c_int;

    /// `int pcre2_set_substitute_callout(pcre2_match_context *mcontext,
    ///   int (*)(pcre2_substitute_callout_block *, void *), void *substitute_callout_data)`
    ///
    /// Stored for `pcre2_substitute`. NULL removes it.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library; the
    /// callout, if given, may be called with its data during substitutions
    /// that use the context.
    fn set_substitute_callout [
        pcre2_set_substitute_callout_8,
        pcre2_set_substitute_callout_16,
        pcre2_set_substitute_callout_32
    ] (
        mcontext: *mut MatchContext<U>,
        substitute_callout: Option<CalloutPtr>,
        substitute_callout_data: *mut c_void,
    ) -> c_int;

    /// `int pcre2_set_substitute_case_callout(pcre2_match_context *mcontext,
    ///   PCRE2_SIZE (*)(PCRE2_SPTR, PCRE2_SIZE, PCRE2_UCHAR *, PCRE2_SIZE, int, void *),
    ///   void *substitute_case_callout_data)`
    ///
    /// Stored for `pcre2_substitute`. NULL removes it.
    ///
    /// # Safety
    ///
    /// `mcontext` is NULL or a live match context from this library; the
    /// callout, if given, may be called with its data during substitutions
    /// that use the context.
    fn set_substitute_case_callout [
        pcre2_set_substitute_case_callout_8,
        pcre2_set_substitute_case_callout_16,
        pcre2_set_substitute_case_callout_32
    ] (
        mcontext: *mut MatchContext<U>,
        substitute_case_callout: Option<CaseCalloutPtr<U>>,
        substitute_case_callout_data: *mut c_void,
    ) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;
