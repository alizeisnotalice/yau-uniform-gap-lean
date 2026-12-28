module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

namespace YauGap.Sampling

open Function Metric Set
open scoped BigOperators ContDiff Manifold Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A compact set admits a finite smooth partition subordinate to any
open cover, with compact supports in the chart neighborhoods. -/
theorem exists_finite_smooth_cutoffs_of_isCompact {ι : Type*} {K : Set F} (hK : IsCompact K)
    (U : ι → Set F) (h_open : ∀ i, IsOpen (U i)) (h_cover : K ⊆ ⋃ i, U i) :
    ∃ (s : Finset ι) (ψ : s → F → ℝ),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ IsCompact (tsupport (ψ i)) ∧ tsupport (ψ i) ⊆ U i.1) ∧
      (∀ i x, 0 ≤ ψ i x) ∧ (∀ x ∈ K, ∑ i, ψ i x = 1) := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : F)
  let V (i : ι) := U i ∩ ball 0 R
  have h_Vopen (i : ι) : IsOpen (V i) := (h_open i).inter isOpen_ball
  have h_Vcover : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h_cover hx)
    exact mem_iUnion.2 ⟨i, hi, hR hx⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V h_Vopen h_Vcover
  have h_fin : K ⊆ ⋃ i : s, V i.1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, his⟩, hxi⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, F)) hK.isClosed
    (fun i : s => V i.1) (fun i => h_Vopen i.1) h_fin
  refine ⟨s, fun i => ψ i, ?_, fun i x => ψ.nonneg i x, ?_⟩
  · intro i
    have hsub : tsupport (ψ i) ⊆ U i.1 ∩ ball (0 : F) R := hψ i
    exact ⟨contMDiff_iff_contDiff.1 (ψ i).contMDiff,
      (isCompact_closedBall (0 : F) R).of_isClosed_subset (isClosed_tsupport _)
        (hsub.trans (inter_subset_right.trans ball_subset_closedBall)),
      hsub.trans inter_subset_left⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ψ.sum_eq_one hx

end YauGap.Sampling
