module

public import YauGap.Sampling.VolumeMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The uncapped infimum is unchanged when a smaller cap is imposed. -/
theorem densityRadius_smaller_cap (μ : Measure X) (n : ℕ) (σ : ℝ) (x : X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    densityRadius μ n σ a x = min a (densityRadius μ n σ b x) := by
  by_cases h : (criticalRadii μ n σ x).Nonempty
  · rw [densityRadius_eq_min_of_critical_nonempty ha h,
      densityRadius_eq_min_of_critical_nonempty (ha.trans hab) h, ← min_assoc, min_eq_left hab]
  · have h_empty : criticalRadii μ n σ x = ∅ := Set.not_nonempty_iff_eq_empty.1 h
    rw [densityRadius_eq_cap_of_no_critical h_empty,
      densityRadius_eq_cap_of_no_critical h_empty, min_eq_left hab]

/-- The weighted cost gets no larger when the cap is decreased. On the
new integration set the two weights agree pointwise. -/
theorem volumeCost_smaller_cap (μ ν : Measure X) (n : ℕ) (σ : ℝ) (z : X → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h_meas : Measurable (densityRadius μ n σ a))
    (h_int : IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ b x ^ 2)
      {x | densityRadius μ n σ b x < b / 4} ν) :
    IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ a x ^ 2)
      {x | densityRadius μ n σ a x < a / 4} ν ∧
    (∫ x in {x | densityRadius μ n σ a x < a / 4}, z x ^ 2 / densityRadius μ n σ a x ^ 2 ∂ν) ≤
      ∫ x in {x | densityRadius μ n σ b x < b / 4}, z x ^ 2 / densityRadius μ n σ b x ^ 2 ∂ν := by
  let A := {x | densityRadius μ n σ a x < a / 4}
  let B := {x | densityRadius μ n σ b x < b / 4}
  have hAm : MeasurableSet A := measurableSet_lt h_meas measurable_const
  have h_equal (x : X) (hx : x ∈ A) : densityRadius μ n σ a x = densityRadius μ n σ b x := by
    have h := densityRadius_smaller_cap μ n σ x ha.le hab
    have hlt : densityRadius μ n σ a x < a := (show _ < a / 4 from hx).trans (by linarith)
    have hba : densityRadius μ n σ b x < a := by
      by_contra! hn
      rw [h, min_eq_left hn] at hlt
      exact lt_irrefl _ hlt
    exact h.trans (min_eq_right hba.le)
  have h_sub : A ⊆ B := by
    intro x hx
    change densityRadius μ n σ b x < b / 4
    rw [← h_equal x hx]
    exact (show _ < a / 4 from hx).trans_le (by linarith)
  have h_eq : EqOn (fun x => z x ^ 2 / densityRadius μ n σ a x ^ 2)
      (fun x => z x ^ 2 / densityRadius μ n σ b x ^ 2) A := by
    intro x hx
    change z x ^ 2 / densityRadius μ n σ a x ^ 2 = z x ^ 2 / densityRadius μ n σ b x ^ 2
    rw [h_equal x hx]
  refine ⟨(h_int.mono_set h_sub).congr_fun h_eq.symm hAm, ?_⟩
  change (∫ x in A, z x ^ 2 / densityRadius μ n σ a x ^ 2 ∂ν) ≤
    ∫ x in B, z x ^ 2 / densityRadius μ n σ b x ^ 2 ∂ν
  rw [setIntegral_congr_fun hAm h_eq]
  exact setIntegral_mono_set h_int (ae_of_all _ (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (ae_of_all _ h_sub)

end YauGap.Sampling
