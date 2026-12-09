use super::*;
use crate::object::DEAD_MAGIC;
use crate::object::tests::{Counts, counting_free, counting_malloc};
use cg_pcre2::defaults;
use cg_pcre2::options::{EXTRA_ASCII_BSD, NO_AUTO_POSSESS};

unsafe extern "C-unwind" fn guard_over_two(depth: u32, data: *mut c_void) -> c_int {
    // SAFETY: the tests pass a live u32 counter.
    unsafe { *data.cast::<u32>() += 1 };
    c_int::from(depth > 2)
}

unsafe extern "C-unwind" fn callout(_block: *mut c_void, _data: *mut c_void) -> c_int {
    0
}

unsafe extern "C-unwind" fn case_callout(
    _s: *const u8,
    _l: Pcre2Size,
    _o: *mut u8,
    _ol: Pcre2Size,
    _to: c_int,
    _data: *mut c_void,
) -> Pcre2Size {
    0
}

#[test]
fn null_contexts_are_the_defaults() {
    // SAFETY: NULL contexts.
    unsafe {
        assert!(match_options::<u8>(ptr::null(), 3).unwrap().1.is_none());
        assert_eq!(
            compile_options::<u8>(ptr::null(), 5),
            Ok(CompileOptions::with_options(5))
        );
        assert_eq!(
            match_options::<u8>(ptr::null(), 3).map(|o| o.0),
            Ok(MatchOptions::with_options(3))
        );
    }
}

#[test]
fn fresh_contexts_are_the_defaults() {
    // SAFETY: the contexts are live until freed at the end.
    unsafe {
        let cc = pcre2_compile_context_create_8(ptr::null_mut());
        let mc = pcre2_match_context_create_8(ptr::null_mut());
        assert_eq!(compile_options(cc, 0), Ok(CompileOptions::default()));
        assert_eq!(
            match_options(mc, 0).map(|o| o.0),
            Ok(MatchOptions::default())
        );
        assert!(
            match_options(mc, 0)
                .map(|o| callout_of(o.1))
                .unwrap()
                .parts()
                .is_none()
        );
        pcre2_compile_context_free_8(cc);
        pcre2_match_context_free_8(mc);
    }
}

// Every compile setter round-trips into the options the engine sees.
#[test]
fn compile_setters_reach_the_options() {
    let tables: Vec<u8> = (0..=255u8).cycle().take(TABLES_LENGTH).collect();
    let mut calls = 0u32;
    // SAFETY: the context is live until freed; `tables` and `calls`
    // outlive every use.
    unsafe {
        let cc = pcre2_compile_context_create_8(ptr::null_mut());
        assert_eq!(pcre2_set_bsr_8(cc, BSR_ANYCRLF), 0);
        assert_eq!(pcre2_set_newline_8(cc, NEWLINE_NUL), 0);
        assert_eq!(pcre2_set_character_tables_8(cc, tables.as_ptr()), 0);
        assert_eq!(pcre2_set_compile_extra_options_8(cc, EXTRA_ASCII_BSD), 0);
        assert_eq!(pcre2_set_parens_nest_limit_8(cc, 7), 0);
        assert_eq!(pcre2_set_max_pattern_length_8(cc, 11), 0);
        assert_eq!(pcre2_set_max_pattern_compiled_length_8(cc, 13), 0);
        assert_eq!(pcre2_set_max_varlookbehind_8(cc, 17), 0);
        assert_eq!(pcre2_set_optimize_8(cc, 65), 0); // AUTO_POSSESS_OFF
        assert_eq!(
            pcre2_set_compile_recursion_guard_8(
                cc,
                Some(RecursionGuardPtr(guard_over_two)),
                (&raw mut calls).cast()
            ),
            0
        );
        let got = compile_options(cc, NO_AUTO_POSSESS).unwrap();
        let guard = got.recursion_guard.clone().unwrap();
        assert!(!guard.check(2));
        assert!(guard.check(3));
        assert_eq!(calls, 2);
        let want = CompileOptions {
            options: NO_AUTO_POSSESS,
            extra_options: EXTRA_ASCII_BSD,
            newline: NEWLINE_NUL,
            bsr: BSR_ANYCRLF,
            parens_nest_limit: 7,
            max_pattern_length: 11,
            max_pattern_compiled_length: 13,
            max_varlookbehind: 17,
            optimization_flags: OPTIM_DOTSTAR_ANCHOR | OPTIM_START_OPTIMIZE,
            // Copied from a borrow: cc and its copy still point into
            // `tables`, so it must outlive them.
            tables: Some(Arc::new(tables.as_slice().try_into().unwrap())),
            recursion_guard: Some(guard),
        };
        assert_eq!(got, want);
        // The copy carries every setting.
        let copy = pcre2_compile_context_copy_8(cc);
        pcre2_compile_context_free_8(cc);
        let mut got = compile_options(copy, NO_AUTO_POSSESS).unwrap();
        got.recursion_guard = want.recursion_guard.clone();
        assert_eq!(got, want);
        // NULL guard and tables restore the defaults.
        assert_eq!(pcre2_set_character_tables_8(copy, ptr::null()), 0);
        assert_eq!(
            pcre2_set_compile_recursion_guard_8(copy, None, ptr::null_mut()),
            0
        );
        let got = compile_options(copy, 0).unwrap();
        assert_eq!((got.tables, got.recursion_guard), (None, None));
        pcre2_compile_context_free_8(copy);
    }
}

// Every match setter round-trips into the options the engine sees, and
// the callouts are stored.
#[test]
fn match_setters_reach_the_options() {
    let mut data = 0u8;
    let d: *mut c_void = (&raw mut data).cast();
    // SAFETY: the contexts are live until freed.
    unsafe {
        let mc = pcre2_match_context_create_8(ptr::null_mut());
        assert_eq!(pcre2_set_match_limit_8(mc, 1), 0);
        assert_eq!(pcre2_set_depth_limit_8(mc, 2), 0);
        assert_eq!(pcre2_set_heap_limit_8(mc, 3), 0);
        assert_eq!(pcre2_set_offset_limit_8(mc, 4), 0);
        let want = MatchOptions {
            options: 9,
            limits: MatchLimits {
                match_limit: 1,
                depth_limit: 2,
                heap_limit: 3,
                offset_limit: 4,
            },
        };
        assert_eq!(match_options(mc, 9).map(|o| o.0), Ok(want));
        assert_eq!(pcre2_set_recursion_limit_8(mc, 5), 0);
        assert_eq!(match_options(mc, 9).unwrap().0.limits.depth_limit, 5);
        assert_eq!(
            pcre2_set_recursion_memory_management_8(mc, None, None, ptr::null_mut()),
            0
        );
        assert_eq!(pcre2_set_callout_8(mc, Some(CalloutPtr(callout)), d), 0);
        assert_eq!(
            pcre2_set_substitute_callout_8(mc, Some(CalloutPtr(callout)), d),
            0
        );
        assert_eq!(
            pcre2_set_substitute_case_callout_8(mc, Some(CaseCalloutPtr(case_callout)), d),
            0
        );
        let copy = pcre2_match_context_copy_8(mc);
        pcre2_match_context_free_8(mc);
        let cx = object::get(copy).unwrap();
        assert_eq!(cx.callout_hook().parts().map(|p| p.1), Some(d));
        assert!(cx.callout_hook().parts().is_some());
        assert_eq!(cx.substitute_callout().1, d);
        assert!(cx.substitute_callout().0.is_some());
        assert_eq!(cx.substitute_case_callout().1, d);
        assert!(cx.substitute_case_callout().0.is_some());
        assert_eq!(match_options(copy, 0).unwrap().0.limits.match_limit, 1);
        assert_eq!(
            match_options(copy, 0)
                .map(|o| callout_of(o.1))
                .unwrap()
                .parts()
                .map(|p| p.1),
            Some(d)
        );
        assert_eq!(pcre2_set_callout_8(copy, None, ptr::null_mut()), 0);
        assert!(object::get(copy).unwrap().callout_hook().parts().is_none());
        assert!(
            match_options(copy, 0)
                .map(|o| callout_of(o.1))
                .unwrap()
                .parts()
                .is_none()
        );
        pcre2_match_context_free_8(copy);
    }
}

#[test]
fn optimize_directives() {
    let all = OPTIMIZATION_ALL;
    assert_eq!(apply_optimize(all, OPTIMIZATION_NONE), Some(0));
    assert_eq!(apply_optimize(0, OPTIMIZATION_FULL), Some(all));
    assert_eq!(apply_optimize(all, 65), Some(all & !OPTIM_AUTO_POSSESS));
    assert_eq!(apply_optimize(0, 64), Some(OPTIM_AUTO_POSSESS));
    assert_eq!(apply_optimize(all, 67), Some(all & !OPTIM_DOTSTAR_ANCHOR));
    assert_eq!(apply_optimize(0, 66), Some(OPTIM_DOTSTAR_ANCHOR));
    assert_eq!(apply_optimize(all, 69), Some(all & !OPTIM_START_OPTIMIZE));
    assert_eq!(apply_optimize(0, 68), Some(OPTIM_START_OPTIMIZE));
    for bad in [2, 63, 70, u32::MAX] {
        assert_eq!(apply_optimize(all, bad), None);
    }
}

// Negative: bad newline, bsr and optimize values are refused and
// change nothing.
#[test]
fn setters_refuse_bad_values() {
    // SAFETY: the context is live until freed.
    unsafe {
        let cc = pcre2_compile_context_create_8(ptr::null_mut());
        for bad in [0, 3, u32::MAX] {
            assert_eq!(pcre2_set_bsr_8(cc, bad), codes::ERROR_BADDATA);
        }
        for bad in [0, 7, u32::MAX] {
            assert_eq!(pcre2_set_newline_8(cc, bad), codes::ERROR_BADDATA);
        }
        for nl in 1..=6 {
            assert_eq!(pcre2_set_newline_8(cc, nl), 0);
        }
        assert_eq!(pcre2_set_newline_8(cc, 2), 0);
        assert_eq!(pcre2_set_optimize_8(cc, 70), codes::ERROR_BADOPTION);
        assert_eq!(compile_options(cc, 0), Ok(CompileOptions::default()));
        pcre2_compile_context_free_8(cc);
    }
}

// Negative: NULL and foreign contexts are refused by every setter, by
// copy (NULL result) and by the option builders; free ignores them.
#[test]
fn contexts_refuse_bad_pointers() {
    let mut foreign_cc = CompileContext::new(Memctl::DEFAULT);
    foreign_cc.magic = 0x1234;
    let mut dead_mc = MatchContext::new(Memctl::DEFAULT);
    dead_mc.magic = DEAD_MAGIC;
    let mut foreign_gc = GeneralContext {
        magic: MatchContext::<u8>::MAGIC,
        memctl: Memctl::DEFAULT,
        unit: PhantomData,
    };
    let fcc = &raw mut foreign_cc;
    let dmc = &raw mut dead_mc;
    let fgc = &raw mut foreign_gc;
    let ncc: *mut CompileContext = ptr::null_mut();
    let nmc: *mut MatchContext = ptr::null_mut();
    // A match context passed as a compile context.
    let mc = pcre2_match_context_create_8_safe();
    let mc_as_cc = mc.cast::<CompileContext>();
    // SAFETY: every pointer is NULL or a live object with a wrong
    // magic word, which nothing reads beyond the magic or frees.
    unsafe {
        for (cc, rc) in [
            (ncc, codes::ERROR_NULL),
            (fcc, codes::ERROR_BADMAGIC),
            (mc_as_cc, codes::ERROR_BADMAGIC),
        ] {
            assert_eq!(pcre2_set_bsr_8(cc, 1), rc);
            assert_eq!(pcre2_set_newline_8(cc, 9), rc);
            assert_eq!(pcre2_set_character_tables_8(cc, ptr::null()), rc);
            assert_eq!(pcre2_set_compile_extra_options_8(cc, 0), rc);
            assert_eq!(pcre2_set_parens_nest_limit_8(cc, 0), rc);
            assert_eq!(pcre2_set_max_pattern_length_8(cc, 0), rc);
            assert_eq!(pcre2_set_max_pattern_compiled_length_8(cc, 0), rc);
            assert_eq!(pcre2_set_max_varlookbehind_8(cc, 0), rc);
            assert_eq!(pcre2_set_optimize_8(cc, 0), rc);
            assert_eq!(
                pcre2_set_compile_recursion_guard_8(cc, None, ptr::null_mut()),
                rc
            );
            assert!(pcre2_compile_context_copy_8(cc).is_null());
            pcre2_compile_context_free_8(cc);
        }
        for (mc, rc) in [(nmc, codes::ERROR_NULL), (dmc, codes::ERROR_BADMAGIC)] {
            assert_eq!(pcre2_set_match_limit_8(mc, 0), rc);
            assert_eq!(pcre2_set_depth_limit_8(mc, 0), rc);
            assert_eq!(pcre2_set_recursion_limit_8(mc, 0), rc);
            assert_eq!(pcre2_set_heap_limit_8(mc, 0), rc);
            assert_eq!(pcre2_set_offset_limit_8(mc, 0), rc);
            assert_eq!(pcre2_set_callout_8(mc, None, ptr::null_mut()), rc);
            assert_eq!(
                pcre2_set_substitute_callout_8(mc, None, ptr::null_mut()),
                rc
            );
            assert_eq!(
                pcre2_set_substitute_case_callout_8(mc, None, ptr::null_mut()),
                rc
            );
            assert!(pcre2_match_context_copy_8(mc).is_null());
            pcre2_match_context_free_8(mc);
        }
        assert_eq!(compile_options(fcc, 0), Err(codes::ERROR_BADMAGIC));
        assert_eq!(
            match_options(dmc, 0).map(|o| o.0),
            Err(codes::ERROR_BADMAGIC)
        );
        assert!(pcre2_general_context_copy_8(ptr::null_mut()).is_null());
        assert!(pcre2_general_context_copy_8(fgc).is_null());
        assert!(pcre2_compile_context_create_8(fgc).is_null());
        assert!(pcre2_match_context_create_8(fgc).is_null());
        assert_eq!(memctl_of(fgc).unwrap_err(), codes::ERROR_BADMAGIC);
        pcre2_general_context_free_8(ptr::null_mut());
        pcre2_general_context_free_8(fgc);
        pcre2_match_context_free_8(mc);
    }
    assert_eq!(foreign_cc.magic, 0x1234);
    assert_eq!(foreign_cc.bsr, defaults::BSR);
    assert_eq!(dead_mc.magic, DEAD_MAGIC);
    assert_eq!(dead_mc.limits, MatchLimits::default());
    assert_eq!(foreign_gc.magic, MatchContext::<u8>::MAGIC);
}

fn pcre2_match_context_create_8_safe() -> *mut MatchContext {
    // SAFETY: NULL general context.
    unsafe { pcre2_match_context_create_8(ptr::null_mut()) }
}

// A general context's allocator serves the context blocks made from
// it and their copies, and gets every block back.
#[test]
fn general_context_allocator_is_used() {
    let counts = Counts::default();
    let data: *mut c_void = counts.data();
    // SAFETY: every object is live until freed; `counts` outlives them.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        assert!(!gc.is_null());
        assert_eq!(object::get(gc).unwrap().memctl().data(), data);
        let gc2 = pcre2_general_context_copy_8(gc);
        let cc = pcre2_compile_context_create_8(gc);
        let cc2 = pcre2_compile_context_copy_8(cc);
        let mc = pcre2_match_context_create_8(gc2);
        let mc2 = pcre2_match_context_copy_8(mc);
        assert!(![gc2.is_null(), cc.is_null(), cc2.is_null()].contains(&true));
        assert!(!mc.is_null() && !mc2.is_null());
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (6, 0));
        pcre2_general_context_free_8(gc);
        pcre2_general_context_free_8(gc2);
        // Contexts keep the allocator after the general context goes.
        pcre2_compile_context_free_8(cc);
        pcre2_compile_context_free_8(cc2);
        pcre2_match_context_free_8(mc);
        pcre2_match_context_free_8(mc2);
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (6, 6));

        // NULL functions fall back to libc's, each independently.
        let gc = pcre2_general_context_create_8(None, None, ptr::null_mut());
        assert!(!gc.is_null());
        pcre2_general_context_free_8(gc);
    }
}

// Negative: an allocator that fails gives NULL from every create and
// copy.
#[test]
fn allocator_failure_gives_null() {
    let counts = Counts::default();
    let data: *mut c_void = counts.data();
    // SAFETY: as above.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let cc = pcre2_compile_context_create_8(gc);
        counts.fail.set(true);
        assert!(pcre2_general_context_copy_8(gc).is_null());
        assert!(pcre2_compile_context_copy_8(cc).is_null());
        assert!(pcre2_compile_context_create_8(gc).is_null());
        assert!(pcre2_match_context_create_8(gc).is_null());
        assert!(
            pcre2_general_context_create_8(Some(MallocPtr(counting_malloc)), None, data).is_null()
        );
        counts.fail.set(false);
        pcre2_compile_context_free_8(cc);
        pcre2_general_context_free_8(gc);
        assert_eq!(counts.mallocs.get(), counts.frees.get());
    }
}
