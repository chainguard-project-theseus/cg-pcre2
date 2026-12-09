//! UTF programs with non-atomic lookaheads (BT-napl-u part c, #2365) or
//! scan_substrings (BT-scs-u route, #2380); proof only.
//!
//! `vm::bt::utf_looks` admits a non-atomic lookahead the state model runs
//! (`spec_napl::look_n_at`, which in UTF mode takes no lookbehind), and a
//! scan_substring (`spec_scs::scs_at`), only in a program with no
//! recursion and no verb but an unnamed `(*COMMIT)`, `(*PRUNE)` or
//! `(*SKIP)` outside every negative lookaround and assertion condition
//! (`spec_scs::verbs_cps_only`, BT-look-verb-u, #2426; before it, no verb
//! of any kind). [`lemma_utf_okn`] and [`lemma_utf_oks`]
//! show such a program, with no variable-length lookbehind
//! (`spec_napl::napl_prog`'s and `spec_scs::scs_prog`'s `no_vlb`) and
//! single-unit newlines for its anchors, is one the read-set bridge over
//! non-atomic lookarounds and scan_substrings takes (`btutf_scsb::cv_okn`,
//! and `btutf_scs::has_nsl` of `nonutf(p)`): the twins of
//! `btutf::lemma_utf_okw`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf_scs::has_nsl;
#[cfg(verus_keep_ghost)]
use super::btutf_scsb::{anchors_okn, cv_okn, lemma_okn_kinds};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_napl::{look_n_at, no_look_n};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_scs::scs_at;
#[cfg(verus_keep_ghost)]
use crate::vm::spec_vlb::{look_v_at, no_vlb};

verus! {

/// A UTF program `vm::bt::utf_looks` admits, with a non-atomic lookahead
/// (`spec_napl::look_n_at`), no variable-length lookbehind and
/// single-unit newlines for its anchors, is a `btutf_scsb::cv_okn` one
/// with a non-atomic lookaround outside UTF mode too
/// (`btutf_scs::has_nsl`): utf_looks' arm at the lookahead gives
/// `spec_scs::verbs_cps_only` and no recursion (it may hold a scan_substring too since BT-scs-u
/// route, #2380).
pub(crate) proof fn lemma_utf_okn(p: Program<u8>)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        !no_look_n(p),
        no_vlb(p),
        forall|k: int|
            0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
                p.newline,
            ) < 256)),
    ensures
        cv_okn(p),
        has_nsl(nonutf(p)),
{
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] look_n_at(p, k);
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    assert(!look_v_at(p, k));
    assert(p.insts@[k] is LookStart);
    assert(crate::vm::spec_scs::verbs_cps_only(p) && crate::vm::spec::no_recurse(p));
    assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is Verb ==> crate::vm::spec_scs::cps_inst(
        p.insts@[j],
    ) && crate::vm::spec::rv_free(p, j)) && !crate::vm::spec::recurse_inst(
        p.insts@[j],
    ) && !(p.insts@[j] is AnyNewline) by {}
    assert(anchors_okn(p)) by {
        assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is LookStart ==> super::btutf::look1_utf_at(p, j)
            || crate::vm::spec::look_g_at(p, j) || crate::vm::spec::look_c_at(p, j) || scs_at(p, j) || look_n_at(p, j))
            && super::btutf::ref_ok_u(p, p.insts@[j]) by {
            assert(!look_v_at(p, j));
        }
    }
    lemma_okn_kinds(p, k);
    assert(look_n_at(nonutf(p), k));
}

/// A UTF program `vm::bt::utf_looks` admits, with a scan_substring
/// (`spec_scs::scs_at`), no variable-length lookbehind and single-unit
/// newlines for its anchors, is a `btutf_scsb::cv_okn` one with a
/// scan_substring outside UTF mode too (`btutf_scs::has_nsl`), which the
/// read-set bridge over scan_substrings takes (`btutf_scsc::scs_ok`;
/// BT-scs-u route, #2380): utf_looks' arm at the scan_substring gives
/// `spec_scs::verbs_cps_only` and no recursion. The twin of [`lemma_utf_okn`].
pub(crate) proof fn lemma_utf_oks(p: Program<u8>)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        !crate::vm::spec_scs::no_scs(p),
        no_vlb(p),
        forall|k: int|
            0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
                p.newline,
            ) < 256)),
    ensures
        cv_okn(p),
        has_nsl(nonutf(p)),
{
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] scs_at(p, k);
    crate::vm::spec_scs::lemma_scs_apart(p, k);
    assert(!look_v_at(p, k));
    assert(p.insts@[k] is LookStart);
    assert(crate::vm::spec_scs::verbs_cps_only(p) && crate::vm::spec::no_recurse(p));
    assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is Verb ==> crate::vm::spec_scs::cps_inst(
        p.insts@[j],
    ) && crate::vm::spec::rv_free(p, j)) && !crate::vm::spec::recurse_inst(
        p.insts@[j],
    ) && !(p.insts@[j] is AnyNewline) by {}
    assert(anchors_okn(p)) by {
        assert forall|j: int| 0 <= j < p.insts@.len() implies (#[trigger] p.insts@[j] is LookStart ==> super::btutf::look1_utf_at(p, j)
            || crate::vm::spec::look_g_at(p, j) || crate::vm::spec::look_c_at(p, j) || scs_at(p, j) || look_n_at(p, j))
            && super::btutf::ref_ok_u(p, p.insts@[j]) by {
            assert(!look_v_at(p, j));
        }
    }
    lemma_okn_kinds(p, k);
    assert(scs_at(nonutf(p), k));
}

} // verus!
