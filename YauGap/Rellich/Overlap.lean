module

public import YauGap.Poincare.Variance
import Mathlib.Tactic.Positivity

/-! # Integration on a finite cover -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open MeasureTheory Set Filter
open scoped Classical

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
  {s : Finset ι} {A : ι → Set X} {h : X → ℝ}

omit [MeasurableSpace X] in
/-- The sum of indicators with a common weight is multiplicity times the weight. -/
theorem sum_indicator_eq (s : Finset ι) (A : ι → Set X) (h : X → ℝ) (x : X) :
    (∑ i ∈ s, (A i).indicator h x) =
      ((s.filter fun i => x ∈ A i).card : ℝ) * h x := by
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem integral_le_sum_of_cover {U : Set X} (hU : MeasurableSet U)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hi : Integrable h μ)
    (hn : ∀ x, 0 ≤ h x) (hcov : ∀ x ∈ U, ∃ i ∈ s, x ∈ A i) :
    (∫ x in U, h x ∂μ) ≤ ∑ i ∈ s, ∫ x in A i, h x ∂μ := by
  have hj (i) (hsi : i ∈ s) : Integrable ((A i).indicator h) μ := hi.indicator (hA i hsi)
  calc
    _ = ∫ x, U.indicator h x ∂μ := (integral_indicator hU).symm
    _ ≤ ∫ x, ∑ i ∈ s, (A i).indicator h x ∂μ := by
      apply integral_mono (hi.indicator hU) (integrable_finsetSum s hj)
      intro x
      dsimp only
      rw [sum_indicator_eq]
      by_cases hx : x ∈ U
      · obtain ⟨i, his, hiA⟩ := hcov x hx
        have hcard : 0 < (s.filter fun j => x ∈ A j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hiA⟩⟩
        rw [indicator_of_mem hx]
        exact le_mul_of_one_le_left (hn x) (by exact_mod_cast (Nat.succ_le_of_lt hcard))
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (by positivity) (hn x)
    _ = _ := by
      rw [integral_finsetSum s hj]
      exact Finset.sum_congr rfl fun i hsi => integral_indicator (hA i hsi)

/-- A pointwise overlap bound controls the sum of localized energies. -/
theorem sum_integral_le_of_overlap {N : ℕ}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hi : Integrable h μ)
    (hn : ∀ x, 0 ≤ h x)
    (hbound : ∀ (t : Finset ι), t ⊆ s → ∀ x, (∀ i ∈ t, x ∈ A i) → t.card ≤ N) :
    (∑ i ∈ s, ∫ x in A i, h x ∂μ) ≤ N * (∫ x, h x ∂μ) := by
  have hj (i) (hsi : i ∈ s) : Integrable ((A i).indicator h) μ := hi.indicator (hA i hsi)
  calc
    _ = ∫ x, ∑ i ∈ s, (A i).indicator h x ∂μ := by
      rw [integral_finsetSum s hj]
      exact Finset.sum_congr rfl fun i hsi => (integral_indicator (hA i hsi)).symm
    _ ≤ ∫ x, (N : ℝ) * h x ∂μ := by
      apply integral_mono (integrable_finsetSum s hj) (hi.const_mul _)
      intro x
      dsimp only
      rw [sum_indicator_eq]
      refine mul_le_mul_of_nonneg_right ?_ (hn x)
      exact_mod_cast hbound _ (Finset.filter_subset _ s) x
        (fun _ hmem => (Finset.mem_filter.mp hmem).2)
    _ = _ := integral_const_mul _ _

end YauGap.Rellich
