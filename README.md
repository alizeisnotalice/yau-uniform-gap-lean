# A Uniform Gap above n/2 toward Yau's Conjecture

Lean 4 formalization of the fixed-dimensional strict improvement of the Choi–Wang lower bound in [A Uniform Gap above n/2 toward Yau's Conjecture](https://hexagonmath.org/2612.09263v1), by Zimo Liu, Yibo Peng, Haotian Tang and Zhihao Zheng.

For each integer $n\ge2$, `YauGap.uniform_gap` asserts that there is a constant $c_n>0$ such that every smooth closed connected embedded minimal hypersurface $M^n\subset \mathbb S^{n+1}(1)$ satisfies

$$\lambda_1(M)\ge n/2+c_n.$$

The constant is chosen before the hypersurface. No additional common geometric bound is imposed. This does not assert the full Yau equality $\lambda_1=n$, or a dimension-independent relative improvement. The exact Lean formulation also asserts that the least positive spectral value exists.

## Entry points

- `Challenge.lean`: fixed independent statements, with the six intentional theorem proof placeholders used exclusively for comparison.
- `Solution.lean`: unconditional main theorem and the original six comparison targets. No proof module imports `Challenge`.
- `YauGap.lean`: umbrella of the proof development; `STATEMENT-ALIGNMENT.md` maps the manuscript's numbered results to source producers and documents the representative convention.
- `comparator.json`: six target theorem names. The concrete definitions in the challenge are ordinary declarations, not definition holes, and are compared recursively.

## Verify

Pinned Lean `4.38.0-rc2` and Mathlib commit `b388042a3844422c2f0c29bb40a8c3c0595befce`.

```sh
lake exe cache get
lake build
lake comparator --paranoid --json
python3 -B scripts/audit.py
```

A clean build of all 1,791 explicit Lean source modules completed successfully on 2026-12-28. A separate named-axiom audit of 7,027 declarations completed successfully; each declaration uses only the permitted standard axioms (or a subset). A second independent Comparator run, including strict kernel rechecking, is in progress; no completed Comparator result is claimed by this release.

The source manifest and named axiom ledger in `verification/` bind the proof files and reported checks. The only allowed proof axioms are `propext`, `Classical.choice`, `Quot.sound`. The original statement module has intentionally unproved comparison targets; it is not an input to the solution proof.

**Scope:** the local Lemma 4.3 pointwise conclusion is for the continuous representative used in the proof. The arbitrary bounded measurable point-value interpretation is false; see `STATEMENT-ALIGNMENT.md`. The constructive common-tail form of Lemma 2.1 is proved separately. The full-index comparison target follows from the main theorem ruling out its approaching-sequence hypotheses. No independent human peer review or Palomar registry acceptance is claimed.

Lean project maintainer: Zhihao Zheng. Proof development and formalization were AI-assisted. Lean code is licensed Apache-2.0.
