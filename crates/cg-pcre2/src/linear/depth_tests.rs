//! RN2's bound on the `Hir`s regex-syntax really builds: S-rn2-1 takes
//! regex-syntax 0.8.11's constructors to build no deeper than the
//! `ensures` on them say, `Hir::alternation` at most two levels over its
//! branches. These tests compute the depth of the lowered `Hir` with the
//! measure `hir_depth` names (leaves 0, every other node one over its
//! deepest child) and check `lower`'s proved bound, `4 * MAX_DEPTH + 1`,
//! on each construct nested as deep as the linear engine takes it,
//! including alternations whose branches share a prefix at every level,
//! which regex-syntax lifts (`lift_common_prefix`). A release that built
//! deeper `Hir`s would fail here.

use super::*;
use crate::options::CompileOptions;
use regex_syntax::hir::HirKind;

/// `hir_depth` (RN2.md) of `h`, walked with a stack of its own.
fn hir_depth(h: &Hir) -> usize {
    let mut deepest = 0;
    let mut todo = vec![(h, 0)];
    while let Some((h, level)) = todo.pop() {
        match h.kind() {
            HirKind::Empty | HirKind::Literal(_) | HirKind::Class(_) | HirKind::Look(_) => {
                deepest = deepest.max(level);
            }
            HirKind::Capture(c) => todo.push((&c.sub, level + 1)),
            HirKind::Repetition(r) => todo.push((&r.sub, level + 1)),
            HirKind::Concat(hs) | HirKind::Alternation(hs) => {
                deepest = deepest.max(level + 1);
                todo.extend(hs.iter().map(|k| (k, level + 1)));
            }
        }
    }
    deepest
}

/// The depth of the `Hir` `lower` builds for `pattern`, or `None` when the
/// linear engine does not take it.
fn lowered_depth(pattern: &str) -> Option<usize> {
    let re = Regex::new_tiered_up(pattern.as_bytes(), &CompileOptions::default()).ok()?;
    let lin = re.program().linear()?;
    let lowered = lower::lower(&lin.ir, &lin.tables)?;
    Some(hir_depth(&lowered.hir))
}

#[test]
fn hir_depth_walk_counts_levels() {
    let leaf = Hir::literal(*b"a");
    assert_eq!(hir_depth(&leaf), 0, "a literal");
    let rep = Hir::repetition(regex_syntax::hir::Repetition {
        min: 0,
        max: None,
        greedy: true,
        sub: Box::new(leaf),
    });
    assert_eq!(hir_depth(&rep), 1, "a repetition of a literal");
    let alt = Hir::alternation(vec![Hir::literal(*b"b"), rep]);
    assert_eq!(hir_depth(&alt), 2, "an alternation over a repetition");
}

/// A construct nested around a pattern, and whether each level adds at
/// least one to the lowered `Hir`'s depth (the others flatten).
type Wrap = (&'static str, fn(&str) -> String, bool);

#[test]
fn lowered_hir_is_within_the_proved_depth() {
    let bound = usize::try_from(4 * lower::MAX_DEPTH + 1).unwrap();
    let wraps: [Wrap; 7] = [
        ("captures", |p| format!("({p})"), true),
        ("alternations", |p| format!("(?:b|{p})"), false),
        ("sequences", |p| format!("(?:b?{p})"), false),
        (
            "prefixed alternations",
            |p| format!("(?:\\S+b|\\S+{p})"),
            true,
        ),
        // Branches sharing a prefix at every level, which regex-syntax
        // lifts out of the alternation (`lift_common_prefix`).
        ("lifted class prefix", |p| format!("(?:[x]b|[x]{p})"), true),
        ("lifted literal prefix", |p| format!("(?:xyb|xy{p})"), true),
        ("loops", |p| format!("(?:x{p})*"), true),
    ];
    for (what, wrap, nests) in wraps {
        let mut inner = "a".to_string();
        let mut levels = 0;
        let mut deepest = 0;
        while let Some(depth) = lowered_depth(&inner) {
            assert!(
                depth <= bound,
                "{what}: {levels} levels lower to depth {depth}, over {bound}"
            );
            deepest = deepest.max(depth);
            inner = wrap(&inner);
            levels += 1;
            assert!(
                levels < 1_000,
                "{what}: the linear engine's depth limit did not hold"
            );
        }
        assert!(levels >= 2, "{what}: only {levels} levels lower");
        if nests {
            assert!(
                deepest + 1 >= levels,
                "{what}: {levels} levels lower to depth {deepest} only"
            );
        }
    }
}
