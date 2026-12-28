module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite localization of the compactly supported Hessian tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Function Set
open scoped BigOperators Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compactly supported smooth test is a finite sum of nonnegative
cutoff multiples supported in the individual open charts. Smoothness and
the support of the original test are preserved for each term. -/
theorem exists_finite_smooth_test_partition {ι : Type*} {U : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ (I : Finset ι) (ψ : ι → E → ℝ), φ = (fun x => ∑ i ∈ I, ψ i x) ∧
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ U i ∩ tsupport φ) ∧
      (∀ x, 0 ≤ φ x → ∀ i, 0 ≤ ψ i x) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport φ) U hU hcover
  let A := {i : ι | (support (ρ i) ∩ tsupport φ).Nonempty}
  have hA : A.Finite := ρ.locallyFinite.finite_nonempty_inter_compact hcs
  let I := hA.toFinset
  let ψ (i : ι) (x : E) := ρ i x * φ x
  refine ⟨I, ψ, ?_, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ tsupport φ
    · have hsub : ρ.finsupport x ⊆ I := by
        intro i hi
        have hp : x ∈ support (ρ i) := mem_support.mpr (mem_support.mp ((ρ.mem_finsupport x).mp hi))
        exact hA.mem_toFinset.mpr ⟨x, hp, hx⟩
      have hpart := ρ.sum_finsupport' x hx hsub
      simp only [ψ, ← Finset.sum_mul, hpart, one_mul]
    · have hzero := image_eq_zero_of_notMem_tsupport hx
      simp [ψ, hzero]
  · intro i
    have hi : ContDiff ℝ ∞ (ρ i) := (ρ i).contMDiff.contDiff
    change ContDiff ℝ ∞ ((ρ i : E → ℝ) * φ) ∧ HasCompactSupport ((ρ i : E → ℝ) * φ) ∧
      tsupport ((ρ i : E → ℝ) * φ) ⊆ U i ∩ tsupport φ
    exact ⟨hi.mul hφ, hcs.mul_left, subset_inter
      (tsupport_mul_subset_left.trans (hρ i)) tsupport_mul_subset_right⟩
  · exact fun x hx i => mul_nonneg (ρ.nonneg i x) hx

end YauGap.Limit
