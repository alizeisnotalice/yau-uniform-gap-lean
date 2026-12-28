module

public import YauGap.Definitions
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! # Passage between the sequential obstruction and the uniform bound

The equivalence includes the existence of the smallest positive eigenvalue.
The sequence is allowed to have a different embedded hypersurface at each index. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace YauGap

/-- The entire fixed-dimension assertion in Theorem 1.1. -/
def Gap (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : Set (E (n + 2)), Hypersurface M →
    ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (n : ℝ) / 2 + c ≤ l

/-- The limiting configuration excluded in Sections 2–6. -/
def ApproachesThreshold (n : ℕ) : Prop :=
  ∃ (M : ℕ → Set (E (n + 2))) (l : ℕ → ℝ),
    (∀ i, Hypersurface (M i) ∧ IsLeast (positiveSpectrum (M i)) (l i)) ∧
    Tendsto l atTop (𝓝 ((n : ℝ) / 2))

/-- Exact logical reduction. A pointwise lower bound alone does not give a gap. -/
theorem gap_iff_no_threshold_sequence (n : ℕ) :
    Gap n ↔
      (∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (n : ℝ) / 2 ≤ l) ∧
      ¬ ApproachesThreshold n := by
  constructor
  · rintro ⟨c, hc, h⟩
    constructor
    · intro M hM
      obtain ⟨l, hl, hle⟩ := h M hM
      exact ⟨l, hl, by linarith⟩
    · rintro ⟨M, l, hM, ht⟩
      have hbound : ∀ i, (n : ℝ) / 2 + c ≤ l i := by
        intro i
        obtain ⟨a, ha, ha'⟩ := h (M i) (hM i).1
        rw [(hM i).2.unique ha]
        exact ha'
      have := ge_of_tendsto ht (Eventually.of_forall hbound)
      linarith
  · rintro ⟨hbase, hexclude⟩
    by_contra hgap
    apply hexclude
    have near : ∀ δ : ℝ, 0 < δ → ∃ (M : Set (E (n + 2))) (l : ℝ),
        Hypersurface M ∧ IsLeast (positiveSpectrum M) l ∧
        (n : ℝ) / 2 ≤ l ∧ l < (n : ℝ) / 2 + δ := by
      intro δ hδ
      by_contra hnone
      apply hgap
      refine ⟨δ, hδ, fun M hM => ?_⟩
      obtain ⟨l, hl, hle⟩ := hbase M hM
      exact ⟨l, hl, le_of_not_gt fun hlt => hnone ⟨M, l, hM, hl, hle, hlt⟩⟩
    have hpos (i : ℕ) : 0 < (1 : ℝ) / (i + 1 : ℝ) :=
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    choose M l h using fun i : ℕ => near _ (hpos i)
    refine ⟨M, l, fun i => ⟨(h i).1, (h i).2.1⟩, ?_⟩
    have ht : Tendsto (fun i : ℕ => (n : ℝ) / 2 + 1 / (i + 1 : ℝ))
        atTop (𝓝 ((n : ℝ) / 2)) := by
      simpa using (tendsto_const_nhds (x := (n : ℝ) / 2)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.le)

end YauGap
