//! `Option`, `Result` and `bool` combinators on `u32`, with arbitrary
//! deterministic closures (a closure's `ensures` is its result, and the
//! harness compares with a second call).

/// An arbitrary deterministic map `u32 -> u32`.
fn any_map() -> impl Fn(u32) -> u32 {
    let k: u32 = kani::any();
    let m: u32 = kani::any();
    move |x: u32| x.wrapping_mul(k) ^ m
}

/// An arbitrary deterministic predicate on `u32`.
fn any_pred() -> impl Fn(u32) -> bool {
    let k: u32 = kani::any();
    move |x: u32| x < k
}

/// S3 (vstd's): `Option::<&T>::copied` is the value behind the reference.
#[kani::proof]
fn option_copied() {
    let v: u32 = kani::any();
    let o: Option<&u32> = if kani::any() { Some(&v) } else { None };
    let r = o.copied();
    assert!(
        r == match o {
            Some(x) => Some(*x),
            None => None,
        }
    );
}

/// S4: `Option::is_some_and`: `false` for `None`, the predicate's result
/// for `Some`.
#[kani::proof]
fn option_is_some_and() {
    let o: Option<u32> = kani::any();
    let p = any_pred();
    let r = o.is_some_and(&p);
    match o {
        None => assert!(!r),
        Some(x) => assert!(r == p(x)),
    }
}

/// S-cc7: `Result::unwrap_or` is the `Ok` value or the default.
#[kani::proof]
fn result_unwrap_or() {
    let r: Result<u32, u32> = kani::any();
    let d: u32 = kani::any();
    let t = r.unwrap_or(d);
    assert!(
        t == match r {
            Ok(v) => v,
            Err(_) => d,
        }
    );
}

/// S-vu3: `bool::then_some` is `Some(t)` for `true`, `None` for `false`.
#[kani::proof]
fn bool_then_some() {
    let b: bool = kani::any();
    let t: u32 = kani::any();
    assert!(b.then_some(t) == if b { Some(t) } else { None });
}

/// S-ce4: `Result::map_or`: the default for `Err`, the function's result
/// for `Ok`.
#[kani::proof]
fn result_map_or() {
    let r: Result<u32, u32> = kani::any();
    let d: u32 = kani::any();
    let f = any_map();
    let u = r.map_or(d, &f);
    match r {
        Err(_) => assert!(u == d),
        Ok(t) => assert!(u == f(t)),
    }
}

/// S-ts34: `Result::or_else`: `Ok(t)` for `Ok(t)`, the function's result
/// for `Err(e)`.
#[kani::proof]
fn result_or_else() {
    let r: Result<u32, u32> = kani::any();
    let k: u32 = kani::any();
    let op = move |e: u32| -> Result<u32, u8> { if e < k { Ok(e ^ k) } else { Err(e as u8) } };
    let res = r.or_else(op);
    match r {
        Ok(t) => assert!(res == Ok(t)),
        Err(e) => assert!(res == op(e)),
    }
}

/// S-ts37: `Result::is_ok_and`: `false` for `Err`, the predicate's result
/// for `Ok`.
#[kani::proof]
fn result_is_ok_and() {
    let r: Result<u32, u32> = kani::any();
    let p = any_pred();
    let res = r.is_ok_and(&p);
    match r {
        Err(_) => assert!(!res),
        Ok(t) => assert!(res == p(t)),
    }
}

/// S-pa6: `Option::map_or`: the default for `None`, the function's result
/// for `Some`.
#[kani::proof]
fn option_map_or() {
    let o: Option<u32> = kani::any();
    let d: u32 = kani::any();
    let f = any_map();
    let r = o.map_or(d, &f);
    match o {
        None => assert!(r == d),
        Some(t) => assert!(r == f(t)),
    }
}

/// S-pa10: `Option::or` is the option if it holds a value, else `optb`.
#[kani::proof]
fn option_or() {
    let o: Option<u32> = kani::any();
    let b: Option<u32> = kani::any();
    assert!(o.or(b) == if o.is_some() { o } else { b });
}

/// S-pa10: `Option::<Option<T>>::flatten`.
#[kani::proof]
fn option_flatten() {
    let o: Option<Option<u32>> = kani::any();
    assert!(
        o.flatten()
            == match o {
                Some(x) => x,
                None => None,
            }
    );
}

/// S-pa10: `Option::filter`: `None` for `None`; a `Some` result is the
/// option, with the predicate true on its value; and a `Some` the filter
/// drops has the predicate false on its value.
#[kani::proof]
fn option_filter() {
    let o: Option<u32> = kani::any();
    let k: u32 = kani::any();
    let p = move |x: &u32| *x < k;
    let r = o.filter(p);
    if o.is_none() {
        assert!(r.is_none());
    }
    if let Some(y) = r {
        assert!(r == o && p(&y));
    }
    if let (Some(x), None) = (o, r) {
        assert!(!p(&x));
    }
}
