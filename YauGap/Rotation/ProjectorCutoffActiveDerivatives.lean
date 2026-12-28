module

public import YauGap.Rotation.ProjectorUnionCutoff

@[expose] public section

open Set
open scoped Classical ContDiff

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On an active enlarged patch the union cutoff has both derivatives
at the patch scale. The overlap bounds the number of derivative terms, and
the size comparison applies only at actual intersections. -/
theorem projector_union_cutoff_active_derivatives (I : Finset ι) (p : ι → F → ℝ)
    (S : ι → Set F) (r : ι → ℝ) (N : ℕ) {B C K : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : ∀ i ∈ I, ContDiff ℝ 2 (p i)) (hr : ∀ i ∈ I, 0 < r i)
    (hSupp : ∀ i ∈ I, tsupport (p i) ⊆ S i)
    (hN : ∀ x : F, (I.filter fun i ↦ x ∈ S i).card ≤ N)
    (hComp : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ S i ∩ S j, r i ≤ K * r j)
    (hBump : ∀ i ∈ I, ∀ x ∈ S i,
      ‖fderiv ℝ (p i) x‖ ≤ B / r i ∧ ‖fderiv ℝ (fderiv ℝ (p i)) x‖ ≤ B / r i ^ 2)
    (hTrunc : ∀ a : ℝ, |deriv Real.smoothTransition a| ≤ C ∧
      |deriv (deriv Real.smoothTransition) a| ≤ C)
    (i : ι) (hi : i ∈ I) (x : F) (hx : x ∈ S i) :
    ‖fderiv ℝ (projectorUnionCutoff I p) x‖ ≤ C * ((N : ℝ) * B * K) / r i ∧
    ‖fderiv ℝ (fderiv ℝ (projectorUnionCutoff I p)) x‖ ≤
      (C * ((N : ℝ) * B * K) ^ 2 + C * ((N : ℝ) * B * K ^ 2)) / r i ^ 2 := by
  let J := I.filter fun j ↦ x ∈ S j
  have hjI : J ⊆ I := Finset.filter_subset _ _
  have hjS (j : ι) (hj : j ∈ J) : x ∈ S j := (Finset.mem_filter.mp hj).2
  have hjNot (j : ι) (hj : j ∈ I) (hj' : j ∉ J) : x ∉ tsupport (p j) :=
    fun h ↦ hj' (Finset.mem_filter.mpr ⟨hj, hSupp j hj h⟩)
  have hFirst : ∑ j ∈ I, ‖fderiv ℝ (p j) x‖ ≤ (N : ℝ) * B * K / r i := by
    calc
      _ = ∑ j ∈ J, ‖fderiv ℝ (p j) x‖ := by
        symm
        apply Finset.sum_subset hjI
        intro j hj hj'
        rw [fderiv_of_notMem_tsupport ℝ (hjNot j hj hj'), norm_zero]
      _ ≤ ∑ _j ∈ J, B * K / r i := by
        apply Finset.sum_le_sum
        intro j hj
        refine ((hBump j (hjI hj) x (hjS j hj)).1).trans ?_
        apply (div_le_div_iff₀ (hr j (hjI hj)) (hr i hi)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (hComp i hi j (hjI hj) x ⟨hx, hjS j hj⟩) hB]
      _ = (J.card : ℝ) * (B * K / r i) := by simp
      _ ≤ (N : ℝ) * (B * K / r i) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN x)
        (div_nonneg (mul_nonneg hB hK) (hr i hi).le)
      _ = _ := by ring
  have hSecond : ∑ j ∈ I, ‖fderiv ℝ (fderiv ℝ (p j)) x‖ ≤ (N : ℝ) * B * K ^ 2 / r i ^ 2 := by
    calc
      _ = ∑ j ∈ J, ‖fderiv ℝ (fderiv ℝ (p j)) x‖ := by
        symm
        apply Finset.sum_subset hjI
        intro j hj hj'
        have hj'' : x ∉ tsupport (fderiv ℝ (p j)) := fun h ↦
          hjNot j hj hj' ((tsupport_fderiv_subset ℝ) h)
        exact congrArg norm (fderiv_of_notMem_tsupport ℝ hj'') |>.trans ContinuousLinearMap.opNorm_zero
      _ ≤ ∑ _j ∈ J, B * K ^ 2 / r i ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        refine ((hBump j (hjI hj) x (hjS j hj)).2).trans ?_
        apply (div_le_div_iff₀ (pow_pos (hr j (hjI hj)) _) (pow_pos (hr i hi) _)).mpr
        have hc := pow_le_pow_left₀ (hr i hi).le (hComp i hi j (hjI hj) x ⟨hx, hjS j hj⟩) 2
        rw [mul_pow] at hc
        nlinarith only [mul_le_mul_of_nonneg_left hc hB]
      _ = (J.card : ℝ) * (B * K ^ 2 / r i ^ 2) := by simp
      _ ≤ (N : ℝ) * (B * K ^ 2 / r i ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hN x)
        (div_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _))
      _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := projectorUnionCutoff_deriv_bounds I p hp x hC hTrunc
  constructor
  · exact (h₁.trans (mul_le_mul_of_nonneg_left hFirst hC)).trans_eq (by ring)
  · refine (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hFirst 2) hC)
      (mul_le_mul_of_nonneg_left hSecond hC))).trans_eq ?_
    · positivity
    · rw [div_pow]
      ring

omit [NormedSpace ℝ F] in
theorem projectorUnionCutoff_tsupport_subset (I : Finset ι) (p : ι → F → ℝ) (S : ι → Set F)
    (hS : ∀ i ∈ I, IsClosed (S i)) (hp : ∀ i ∈ I, tsupport (p i) ⊆ S i) :
    tsupport (projectorUnionCutoff I p) ⊆ ⋃ i ∈ I, S i := by
  apply closure_minimal _ (isClosed_biUnion_finset hS)
  intro x hx
  by_contra hn
  have hn' : ∀ i ∈ I, x ∉ S i := fun i hi hxS ↦ hn (mem_iUnion₂.mpr ⟨i, hi, hxS⟩)
  apply hx
  exact projectorUnionCutoff_zero_outside I p S
    (fun i hi _ hxS ↦ image_eq_zero_of_notMem_tsupport (fun hz ↦ hxS (hp i hi hz))) hn'

end

end YauGap.Rotation
