//! An in-place heap sort with a proof: the result is a permutation of the
//! input, in order.
//!
//! The standard library's sorts have no Verus specification, so the
//! compile-time sorts (a class's ranges, the name table, the class tables a
//! program verifies, the repeats auto-possessification visits) use this
//! one. It takes O(n log n) comparisons and no allocation, as
//! `sort_unstable` does. It is not stable: callers whose order has ties
//! between different values break them in the [`Order`] they pass (a
//! stable sort's order is the key, then the position).

use vstd::prelude::*;

verus! {

/// A total preorder on `T`, with the comparison that decides it.
pub trait Order<T> {
    /// `a` sorts no later than `b`.
    spec fn le(&self, a: T, b: T) -> bool;

    proof fn lemma_total(&self, a: T, b: T)
        ensures
            self.le(a, b) || self.le(b, a),
    ;

    proof fn lemma_trans(&self, a: T, b: T, c: T)
        requires
            self.le(a, b),
            self.le(b, c),
        ensures
            self.le(a, c),
    ;

    /// `a` sorts strictly before `b`.
    fn lt(&self, a: &T, b: &T) -> (r: bool)
        ensures
            r == !self.le(*b, *a),
    ;
}

/// `s` is in `o`'s order.
pub open spec fn sorted_by<T, O: Order<T>>(o: &O, s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> o.le(#[trigger] s[i], #[trigger] s[j])
}

spec fn parent(k: int) -> int {
    (k - 1) / 2
}

/// Every node of `s[..end]` whose parent is at `start` or later is at most
/// its parent: below `start`, `s[..end]` is a max-heap.
spec fn heap_from<T, O: Order<T>>(o: &O, s: Seq<T>, start: int, end: int) -> bool {
    forall|k: int| 0 < k < end && parent(k) >= start ==> o.le(#[trigger] s[k], s[parent(k)])
}

/// Swaps `v[i]` and `v[j]` with `<[T]>::swap`, and states the multiset
/// fact the heap sort's permutation proof needs.
pub fn swap<T>(v: &mut [T], i: usize, j: usize)
    requires
        i < j < old(v)@.len(),
    ensures
        final(v)@ == old(v)@.update(i as int, old(v)@[j as int]).update(j as int, old(v)@[i as int]),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
{
    proof {
        broadcast use vstd::multiset::group_multiset_axioms;

        let s = old(v)@;
        let t = s.update(i as int, s[j as int]);
        vstd::seq_lib::to_multiset_update(s, i as int, s[j as int]);
        vstd::seq_lib::to_multiset_update(t, j as int, s[i as int]);
        vstd::seq_lib::to_multiset_contains(s, s[i as int]);
        assert(t.len() == s.len() && t[j as int] == s[j as int]);
        assert(s.contains(s[i as int]));
        let m = s.to_multiset();
        let m1 = m.insert(s[j as int]).remove(s[i as int]);
        assert(m.count(s[i as int]) > 0);
        assert(m1.count(s[j as int]) > 0 || s[i as int] == s[j as int]);
        assert(m1.insert(s[i as int]).remove(s[j as int]) =~= m);
    }
    v.swap(i, j);
}

/// Moves `v[start]` down the heap `v[..end]` until it is at least its
/// children, so that `v[..end]` is a heap from `start` on. Only
/// `v[start..end]` moves, among themselves, so whatever `p` says of each of
/// them it says of each afterwards. Its rounds (PW8): at most
/// `lg(end) + 1`, as `i` more than doubles each round.
fn sift_down<T, O: Order<T>>(
    o: &O,
    v: &mut [T],
    start: usize,
    end: usize,
    Ghost(p): Ghost<spec_fn(T) -> bool>,
    Tracked(s): Tracked<&mut Steps>,
)
    requires
        start < end <= old(v)@.len(),
        heap_from(o, old(v)@, start + 1, end as int),
        forall|k: int| start <= k < end ==> p(#[trigger] old(v)@[k]),
    ensures
        final(v)@.len() == old(v)@.len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        heap_from(o, final(v)@, start as int, end as int),
        forall|k: int| start <= k < end ==> p(#[trigger] final(v)@[k]),
        forall|k: int|
            0 <= k < old(v)@.len() && !(start <= k < end) ==> #[trigger] final(v)@[k] == old(v)@[k],
        final(s).n <= old(s).n + lg(end as int) + 1,
{
    let ghost s0 = v@;
    let mut i = start;
    proof {
        lemma_sift_start(o, v@, start as int, end as int);
    }
    loop
        invariant_except_break
            s.n + lg(start as int + 1) <= old(s).n + lg(i as int + 1),
        invariant
            start <= i < end <= v@.len(),
            v@.len() == s0.len(),
            v@.to_multiset() == s0.to_multiset(),
            sift_heap(o, v@, start as int, end as int, i as int),
            forall|k: int| start <= k < end ==> p(#[trigger] v@[k]),
            forall|k: int| 0 <= k < s0.len() && !(start <= k < end) ==> #[trigger] v@[k] == s0[k],
        ensures
            s.n <= old(s).n + lg(end as int) + 1,
            v@.len() == s0.len(),
            v@.to_multiset() == s0.to_multiset(),
            heap_from(o, v@, start as int, end as int),
            forall|k: int| start <= k < end ==> p(#[trigger] v@[k]),
            forall|k: int| 0 <= k < s0.len() && !(start <= k < end) ==> #[trigger] v@[k] == s0[k],
        decreases end - i,
    {
        proof {
            s.n = s.n + 1;
            lemma_lg_mono(i as int + 1, end as int);
            lemma_lg_mono(0, start as int + 1);
        }
        // `2 * i + 1 < end`, without overflow.
        let room = end - i;
        if room <= i + 1 {
            proof {
                lemma_sift_leaf(o, v@, start as int, end as int, i as int);
            }
            break;
        }
        let l = i + (i + 1);
        let mut c = l;
        if l + 1 < end && o.lt(&v[l], &v[l + 1]) {
            c = l + 1;
        }
        proof {
            lemma_sift_child(o, v@, end as int, i as int, c as int);
        }
        if !o.lt(&v[i], &v[c]) {
            proof {
                lemma_sift_done(o, v@, start as int, end as int, i as int, c as int);
            }
            break;
        }
        let ghost b = v@;
        swap(v, i, c);
        proof {
            lemma_sift_swap(o, b, v@, start as int, end as int, i as int, c as int);
            lemma_lg_double(i as int, c as int);
        }
        i = c;
    }
}

/// [`sift_down`]'s heap at `i`: the heap holds from `start` except
/// between `i` and its children, which are at most `i`'s parent. Opaque,
/// so the loop carries one fact and the lemmas below do the work.
#[verifier::opaque]
spec fn sift_heap<T, O: Order<T>>(o: &O, s: Seq<T>, start: int, end: int, i: int) -> bool {
    &&& forall|k: int|
        0 < k < end && parent(k) >= start && parent(k) != i ==> o.le(#[trigger] s[k], s[parent(k)])
    &&& i > start ==> forall|k: int| 0 < k < end && parent(k) == i ==> o.le(#[trigger] s[k], s[parent(i)])
}

/// A heap from `start + 1` is [`sift_heap`] at `start`.
proof fn lemma_sift_start<T, O: Order<T>>(o: &O, s: Seq<T>, start: int, end: int)
    requires
        heap_from(o, s, start + 1, end),
    ensures
        sift_heap(o, s, start, end, start),
{
    reveal(sift_heap);
}

/// `i` has no child below `end`: the heap holds from `start`.
proof fn lemma_sift_leaf<T, O: Order<T>>(o: &O, s: Seq<T>, start: int, end: int, i: int)
    requires
        0 <= start <= i < end,
        end - i <= i + 1,
        sift_heap(o, s, start, end, i),
    ensures
        heap_from(o, s, start, end),
{
    reveal(sift_heap);
    assert forall|k: int| 0 < k < end && parent(k) >= start implies o.le(#[trigger] s[k], s[parent(k)]) by {
        if parent(k) == i {
            assert(k >= 2 * i + 1);
        }
    }
}

/// `c`, the child of `i` that [`sift_down`] picks, is at least each child
/// of `i`.
proof fn lemma_sift_child<T, O: Order<T>>(o: &O, s: Seq<T>, end: int, i: int, c: int)
    requires
        0 <= i,
        2 * i + 1 < end <= s.len(),
        c == 2 * i + 1 || c == 2 * i + 2,
        c < end,
        c == 2 * i + 2 ==> !o.le(s[2 * i + 2], s[2 * i + 1]),
        c == 2 * i + 1 ==> (2 * i + 2 >= end || o.le(s[2 * i + 2], s[2 * i + 1])),
    ensures
        forall|k: int| 0 < k < end && parent(k) == i ==> o.le(#[trigger] s[k], s[c]),
{
    let l = 2 * i + 1;
    o.lemma_total(s[l], s[c]);
    if c == l + 1 {
        o.lemma_total(s[l], s[l + 1]);
    }
    assert forall|k: int| 0 < k < end && parent(k) == i implies o.le(#[trigger] s[k], s[c]) by {
        assert(k == l || k == l + 1);
        o.lemma_total(s[k], s[c]);
    }
}

/// `i` is at least its larger child `c`: the heap holds from `start`.
proof fn lemma_sift_done<T, O: Order<T>>(o: &O, s: Seq<T>, start: int, end: int, i: int, c: int)
    requires
        0 <= start <= i < c < end <= s.len(),
        sift_heap(o, s, start, end, i),
        forall|k: int| 0 < k < end && parent(k) == i ==> o.le(#[trigger] s[k], s[c]),
        o.le(s[c], s[i]),
    ensures
        heap_from(o, s, start, end),
{
    reveal(sift_heap);
    assert forall|k: int| 0 < k < end && parent(k) >= start implies o.le(#[trigger] s[k], s[parent(k)]) by {
        if parent(k) == i {
            o.lemma_trans(s[k], s[c], s[i]);
        }
    }
}

/// Swapping `i` with its larger child `c`, which sorts after it, moves
/// [`sift_heap`] from `i` to `c`.
proof fn lemma_sift_swap<T, O: Order<T>>(o: &O, b: Seq<T>, v: Seq<T>, start: int, end: int, i: int, c: int)
    requires
        0 <= start <= i < c < end <= b.len(),
        parent(c) == i,
        sift_heap(o, b, start, end, i),
        forall|k: int| 0 < k < end && parent(k) == i ==> o.le(#[trigger] b[k], b[c]),
        !o.le(b[c], b[i]),
        v == b.update(i, b[c]).update(c, b[i]),
    ensures
        sift_heap(o, v, start, end, c),
{
    reveal(sift_heap);
    o.lemma_total(b[i], b[c]);
    assert forall|k: int| 0 < k < end && parent(k) >= start && parent(k) != c implies o.le(
        #[trigger] v[k],
        v[parent(k)],
    ) by {
        if k == c {
            assert(parent(k) == i);
        } else if k == i {
            assert(b[c] == v[k]);
        } else if parent(k) == i {
            assert(v[parent(k)] == b[c]);
            assert(b[k] == v[k]);
        } else {
            assert(b[k] == v[k]);
            assert(b[parent(k)] == v[parent(k)]);
        }
    }
    assert forall|k: int| 0 < k < end && parent(k) == c implies o.le(#[trigger] v[k], v[parent(c)]) by {
        assert(b[k] == v[k]);
    }
}

/// The steps a sort takes (PW8, verus/theorems/PW8.md): one per round of
/// each loop. Ghost: ordinary builds keep the type but erase the code that
/// reads it.
#[allow(dead_code, missing_debug_implementations)]
pub tracked struct Steps {
    pub ghost n: nat,
}

/// `floor(log2(n))` (0 below 2).
pub open spec fn lg(n: int) -> int {
    vstd::arithmetic::logarithm::log(2, n)
}

/// [`heap_sort`]'s rounds for `n` elements: `n / 2` heap-building rounds
/// and `n - 1` sorting rounds, each with a [`sift_down`] of at most
/// `lg(n) + 1` rounds.
pub open spec fn sort_bound(n: int) -> int {
    2 * n * (lg(n) + 2)
}

/// [`lg`] is non-negative and grows with `n`.
pub proof fn lemma_lg_mono(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        0 <= lg(a) <= lg(b),
{
    vstd::arithmetic::logarithm::lemma_log_nonnegative(2, a);
    vstd::arithmetic::logarithm::lemma_log_is_ordered(2, a, b);
}

/// A child's index plus one is at least twice its parent's: one more
/// [`lg`].
proof fn lemma_lg_double(i: int, c: int)
    requires
        0 <= i,
        2 * (i + 1) <= c + 1,
    ensures
        lg(i + 1) + 1 <= lg(c + 1),
{
    let d = 2 * (i + 1);
    vstd::arithmetic::logarithm::lemma_log_s(2, d);
    assert(d / 2 == i + 1);
    vstd::arithmetic::logarithm::lemma_log_is_ordered(2, d, c + 1);
}

/// [`sort_bound`] grows with `n`.
pub proof fn lemma_sort_bound_mono(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        0 <= sort_bound(a) <= sort_bound(b),
{
    lemma_lg_mono(a, b);
    let (x, y) = (lg(a) + 2, lg(b) + 2);
    assert(2 * a * x <= 2 * b * y) by (nonlinear_arith)
        requires
            0 <= a <= b,
            0 <= x <= y,
    ;
    assert(0 <= 2 * a * x) by (nonlinear_arith)
        requires
            0 <= a,
            0 <= x,
    ;
}

/// The root of a heap is at least every node in it.
proof fn lemma_root_max<T, O: Order<T>>(o: &O, s: Seq<T>, end: int, k: int)
    requires
        0 <= k < end <= s.len(),
        heap_from(o, s, 0, end),
    ensures
        o.le(s[k], s[0]),
    decreases k,
{
    if k == 0 {
        o.lemma_total(s[0], s[0]);
    } else {
        lemma_root_max(o, s, end, parent(k));
        o.lemma_trans(s[k], s[parent(k)], s[0]);
    }
}

/// The sorting phase's state at `end`: `s[..end]` is a heap, `s[end..]`
/// is sorted, and no element before `end` sorts later than any after it.
/// Opaque, so the sorting loop carries one fact.
#[verifier::opaque]
spec fn tail_sorted<T, O: Order<T>>(o: &O, s: Seq<T>, end: int) -> bool {
    &&& heap_from(o, s, 0, end)
    &&& forall|i: int, j: int| end <= i < j < s.len() ==> o.le(#[trigger] s[i], #[trigger] s[j])
    &&& forall|i: int, j: int| 0 <= i < end <= j < s.len() ==> o.le(#[trigger] s[i], #[trigger] s[j])
}

/// A heap of all of `s` is the sorting phase's start.
proof fn lemma_tail_sorted_start<T, O: Order<T>>(o: &O, s: Seq<T>)
    requires
        heap_from(o, s, 0, s.len() as int),
    ensures
        tail_sorted(o, s, s.len() as int),
{
    reveal(tail_sorted);
}

/// At most one element left in the heap: `s` is sorted.
proof fn lemma_tail_sorted_done<T, O: Order<T>>(o: &O, s: Seq<T>, end: int)
    requires
        tail_sorted(o, s, end),
        0 <= end <= 1,
    ensures
        sorted_by(o, s),
{
    reveal(tail_sorted);
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies o.le(#[trigger] s[i], #[trigger] s[j]) by {
        if i < end {
            assert(i == 0 && j >= end);
        }
    }
}

/// Swapping the root of the heap `b[..e + 1]` with its last element
/// leaves `a[1..e]` a heap, and every element of `a[..e]` at most every
/// element of `a[e..]`.
proof fn lemma_pop_swap<T, O: Order<T>>(o: &O, b: Seq<T>, a: Seq<T>, e: int)
    requires
        1 <= e < b.len(),
        tail_sorted(o, b, e + 1),
        a == b.update(0, b[e]).update(e, b[0]),
    ensures
        heap_from(o, a, 1, e),
        forall|k: int, j: int| 0 <= k < e <= j < a.len() ==> o.le(#[trigger] a[k], #[trigger] a[j]),
{
    reveal(tail_sorted);
    assert forall|k: int| 0 < k < e && parent(k) >= 1 implies o.le(#[trigger] a[k], a[parent(k)]) by {
        assert(a[k] == b[k]);
        assert(a[parent(k)] == b[parent(k)]);
    }
    assert forall|k: int, j: int| 0 <= k < e <= j < a.len() implies o.le(#[trigger] a[k], #[trigger] a[j]) by {
        let k2 = if k == 0 { e } else { k };
        assert(a[k] == b[k2]);
        if j == e {
            lemma_root_max(o, b, e + 1, k2);
        } else {
            assert(a[j] == b[j]);
        }
    }
}

/// After the sift, `c` is the sorting phase's state at `e`.
proof fn lemma_pop_sift<T, O: Order<T>>(o: &O, b: Seq<T>, a: Seq<T>, c: Seq<T>, e: int)
    requires
        1 <= e < b.len(),
        tail_sorted(o, b, e + 1),
        a == b.update(0, b[e]).update(e, b[0]),
        c.len() == a.len(),
        heap_from(o, c, 0, e),
        forall|k: int|
            #![trigger c[k]]
            0 <= k < e ==> forall|j: int| e <= j < a.len() ==> o.le(c[k], #[trigger] a[j]),
        forall|k: int| 0 <= k < a.len() && !(0 <= k < e) ==> #[trigger] c[k] == a[k],
    ensures
        tail_sorted(o, c, e),
{
    reveal(tail_sorted);
    assert forall|i: int, j: int| e <= i < j < c.len() implies o.le(#[trigger] c[i], #[trigger] c[j]) by {
        assert(c[i] == a[i] && c[j] == a[j]);
        assert(a[j] == b[j]);
        if i == e {
            assert(a[i] == b[0]);
        } else {
            assert(a[i] == b[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < e <= j < c.len() implies o.le(#[trigger] c[i], #[trigger] c[j]) by {
        assert(c[j] == a[j]);
    }
}

/// One round of the sorting phase: moves the heap's root, the largest of
/// `v[..end]`, to `v[end - 1]` and sifts the new root down. Its own
/// function so that each round's proof is small (PW6, #1168: inline, its
/// loop went past its resource limit on CI).
fn pop_max<T, O: Order<T>>(o: &O, v: &mut [T], end: usize, Tracked(s): Tracked<&mut Steps>)
    requires
        1 < end <= old(v)@.len(),
        tail_sorted(o, old(v)@, end as int),
    ensures
        final(v)@.len() == old(v)@.len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        tail_sorted(o, final(v)@, end - 1),
        final(s).n <= old(s).n + lg(end - 1) + 1,
{
    let e = end - 1;
    let ghost b = v@;
    swap(v, 0, e);
    let ghost a = v@;
    proof {
        lemma_pop_swap(o, b, a, e as int);
    }
    sift_down(o, v, 0, e, Ghost(|x: T| forall|j: int| e <= j < a.len() ==> o.le(x, #[trigger] a[j])), Tracked(s));
    proof {
        lemma_pop_sift(o, b, a, v@, e as int);
    }
}

/// Sorts `v` in `o`'s order (heap sort).
pub fn heap_sort<T, O: Order<T>>(o: &O, v: &mut [T])
    ensures
        final(v)@.len() == old(v)@.len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        sorted_by(o, final(v)@),
        forall|k: int| 0 <= k < final(v)@.len() ==> old(v)@.contains(#[trigger] final(v)@[k]),
{
    let tracked mut s = Steps { n: 0 };
    heap_sort_counted(o, v, Tracked(&mut s));
}

/// [`heap_sort`], its rounds counted (PW8): at most
/// [`sort_bound`]`(v.len())`.
pub fn heap_sort_counted<T, O: Order<T>>(o: &O, v: &mut [T], Tracked(s): Tracked<&mut Steps>)
    ensures
        final(v)@.len() == old(v)@.len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        sorted_by(o, final(v)@),
        forall|k: int| 0 <= k < final(v)@.len() ==> old(v)@.contains(#[trigger] final(v)@[k]),
        final(s).n <= old(s).n + sort_bound(old(v)@.len() as int),
{
    let n = v.len();
    let ghost s0 = v@;
    // Each round's steps: itself and its sift's.
    let ghost w = lg(n as int) + 2;
    proof {
        lemma_lg_mono(0, n as int);
        lemma_times_zero(w);
    }
    let mut start = n / 2;
    while start > 0
        invariant
            start <= n / 2,
            n == v@.len(),
            v@.to_multiset() == s0.to_multiset(),
            heap_from(o, v@, start as int, n as int),
            w == lg(n as int) + 2,
            w >= 2,
            s.n <= old(s).n + times(n / 2 - start, w),
        decreases start,
    {
        proof {
            s.n = s.n + 1;
            lemma_times_step(n / 2 - start, w);
        }
        start -= 1;
        sift_down(o, v, start, n, Ghost(|x: T| true), Tracked(s));
    }
    let mut end = n;
    proof {
        lemma_tail_sorted_start(o, v@);
    }
    while end > 1
        invariant
            s.n <= old(s).n + times(n / 2 + n - end, w),
            w == lg(n as int) + 2,
            w >= 2,
            end <= n == v@.len(),
            v@.to_multiset() == s0.to_multiset(),
            tail_sorted(o, v@, end as int),
        decreases end,
    {
        proof {
            s.n = s.n + 1;
            lemma_times_step(n / 2 + n - end, w);
            lemma_lg_mono(end as int - 1, n as int);
        }
        pop_max(o, v, end, Tracked(s));
        end -= 1;
    }
    proof {
        lemma_tail_sorted_done(o, v@, end as int);
        lemma_drawn(v@, s0);
        lemma_times_le(n / 2 + n - end, 2 * n, w);
    }
}

/// `a * b`, opaque so that the sort's loops see no product (closed alone
/// hides it only outside this module: the loops saw it, and a change
/// elsewhere in the crate took `heap_sort_counted` past its resource
/// limit, PW6).
#[verifier::opaque]
closed spec fn times(a: int, b: int) -> int {
    a * b
}

proof fn lemma_times_zero(b: int)
    ensures
        times(0, b) == 0,
{
    reveal(times);
}

proof fn lemma_times_step(a: int, b: int)
    ensures
        times(a + 1, b) == times(a, b) + b,
{
    reveal(times);
    assert((a + 1) * b == a * b + b) by (nonlinear_arith);
}

proof fn lemma_times_le(a: int, c: int, b: int)
    requires
        0 <= a <= c,
        0 <= b,
    ensures
        times(a, b) <= c * b,
{
    reveal(times);
    assert(a * b <= c * b) by (nonlinear_arith)
        requires
            0 <= a <= c,
            0 <= b,
    ;
}

/// Every element of a permutation of `b` is an element of `b`.
proof fn lemma_drawn<T>(a: Seq<T>, b: Seq<T>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        forall|k: int| 0 <= k < a.len() ==> b.contains(#[trigger] a[k]),
{
    assert forall|k: int| 0 <= k < a.len() implies b.contains(#[trigger] a[k]) by {
        let x = a[k];
        vstd::seq_lib::to_multiset_contains(a, x);
        vstd::seq_lib::to_multiset_contains(b, x);
        assert(a[k] == x);
    }
}

/// The lexicographic order of pairs (the tuples' `Ord`), of `usize` or of
/// `u32`. Pairs tie only when they are equal.
#[derive(Clone, Copy, Debug)]
pub struct PairOrder;

impl Order<(usize, usize)> for PairOrder {
    open spec fn le(&self, a: (usize, usize), b: (usize, usize)) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
    }

    proof fn lemma_total(&self, a: (usize, usize), b: (usize, usize)) {
    }

    proof fn lemma_trans(&self, a: (usize, usize), b: (usize, usize), c: (usize, usize)) {
    }

    #[inline(always)]
    fn lt(&self, a: &(usize, usize), b: &(usize, usize)) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
    }
}

impl Order<(u32, u32)> for PairOrder {
    open spec fn le(&self, a: (u32, u32), b: (u32, u32)) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
    }

    proof fn lemma_total(&self, a: (u32, u32), b: (u32, u32)) {
    }

    proof fn lemma_trans(&self, a: (u32, u32), b: (u32, u32), c: (u32, u32)) {
    }

    #[inline(always)]
    fn lt(&self, a: &(u32, u32), b: &(u32, u32)) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
    }
}

/// The order of `u32` values.
#[derive(Clone, Copy, Debug)]
pub struct ValueOrder;

impl Order<u32> for ValueOrder {
    open spec fn le(&self, a: u32, b: u32) -> bool {
        a <= b
    }

    proof fn lemma_total(&self, a: u32, b: u32) {
    }

    proof fn lemma_trans(&self, a: u32, b: u32, c: u32) {
    }

    #[inline(always)]
    fn lt(&self, a: &u32, b: &u32) -> bool {
        *a < *b
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    /// xorshift64: a deterministic generator.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// Values in this order tie only when they are equal, so the heap sort
    /// gives `sort_unstable`'s result.
    #[test]
    // Every value is below `modulus`, at most 1000.
    #[allow(clippy::cast_possible_truncation)]
    fn heap_sort_is_sort_unstable() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for len in 0..200 {
            for modulus in [1u64, 2, 5, 1000] {
                let mut v: Vec<(usize, usize)> = (0..len)
                    .map(|_| {
                        (
                            (rng.next() % modulus) as usize,
                            (rng.next() % modulus) as usize,
                        )
                    })
                    .collect();
                let mut want = v.clone();
                want.sort_unstable();
                heap_sort(&PairOrder, &mut v);
                assert_eq!(v, want, "usize pairs: len {len}, modulus {modulus}");
                let mut v: Vec<(u32, u32)> = (0..len)
                    .map(|_| ((rng.next() % modulus) as u32, (rng.next() % modulus) as u32))
                    .collect();
                let mut want = v.clone();
                want.sort_unstable();
                heap_sort(&PairOrder, &mut v);
                assert_eq!(v, want, "u32 pairs: len {len}, modulus {modulus}");
                let mut v: Vec<u32> = (0..len).map(|_| (rng.next() % modulus) as u32).collect();
                let mut want = v.clone();
                want.sort_unstable();
                heap_sort(&ValueOrder, &mut v);
                assert_eq!(v, want, "values: len {len}, modulus {modulus}");
            }
        }
    }
}
