module

public import YauGap.Rotation.Angular
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem skew_inner {A : F →L[ℝ] F} (hA : star A = -A) (x y : F) :
    ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, (star A) y⟫_ℝ = _
  rw [hA]
  exact inner_neg_right _ _

/-- The squared speed of the bi-invariant rotation metric. -/
def rotationSpeedSq (A : F →L[ℝ] F) : ℝ :=
  -(LinearMap.trace ℝ F (A.toLinearMap * A.toLinearMap)) / 2

omit [FiniteDimensional ℝ F] in
theorem twice_rotationSpeedSq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    {A : F →L[ℝ] F} (hA : star A = -A) :
    2 * rotationSpeedSq A = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [rotationSpeedSq, mul_div_cancel₀ _ (by norm_num), LinearMap.trace_eq_sum_inner _ b,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -⟪b i, A (A (b i))⟫_ℝ = ‖A (b i)‖ ^ 2
  rw [← real_inner_self_eq_norm_sq]
  exact (skew_inner hA (b i) (A (b i))).symm

theorem rotationSpeedSq_nonneg {A : F →L[ℝ] F} (hA : star A = -A) :
    0 ≤ rotationSpeedSq A := by
  have h := twice_rotationSpeedSq_eq_sum (stdOrthonormalBasis ℝ F) hA
  linarith [Finset.sum_nonneg (f := fun i ↦ ‖A (stdOrthonormalBasis ℝ F i)‖ ^ 2)
    (s := Finset.univ) fun _ _ ↦ sq_nonneg _]

/-- Evaluation at a unit vector is a contraction for the bi-invariant rotation metric. -/
theorem norm_eval_sq_le_rotationSpeedSq {A : F →L[ℝ] F} (hA : star A = -A)
    {x : F} (hx : ‖x‖ = 1) :
    ‖A x‖ ^ 2 ≤ rotationSpeedSq A := by
  classical
  by_cases hzero : A x = 0
  · simpa [hzero] using rotationSpeedSq_nonneg hA
  have hnorm : 0 < ‖A x‖ := norm_pos_iff.mpr hzero
  let v := ‖A x‖⁻¹ • A x
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hnorm.ne']
  have hs := skew_inner hA x x
  rw [real_inner_comm x (A x)] at hs
  have hAz : ⟪A x, x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    linarith
  have hvx : ⟪v, x⟫_ℝ = 0 := by simp [v, real_inner_smul_left, hAz]
  have hxv : ⟪x, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hAv : ⟪A v, x⟫_ℝ = -‖A x‖ := by
    rw [skew_inner hA]
    change -⟪‖A x‖⁻¹ • A x, A x⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hnn : ‖A x‖ ≤ ‖A v‖ := by
    simpa [Real.norm_eq_abs, hAv, abs_of_nonneg hnorm.le, hx] using
      (norm_inner_le_norm (𝕜 := ℝ) (A v) x)
  let f : Fin 2 → F := ![x, v]
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hx, hv, hxv, hvx]
  have hf' : Orthonormal ℝ ((↑) : Set.range f → F) :=
    (orthonormal_subtype_range hf.linearIndependent.injective).2 hf
  obtain ⟨s, b, hs, hb⟩ := hf'.exists_orthonormalBasis_extension
  let ix : s := ⟨x, hs (show x ∈ Set.range f from ⟨0, rfl⟩)⟩
  let iv : s := ⟨v, hs (show v ∈ Set.range f from ⟨1, rfl⟩)⟩
  have hne : ix ≠ iv := by
    intro h
    have h' : x = v := congrArg Subtype.val h
    rw [← h', real_inner_self_eq_norm_sq, hx, one_pow] at hxv
    exact one_ne_zero hxv
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i : s ↦ ‖A (b i)‖ ^ 2)
    (Finset.subset_univ ({ix, iv} : Finset s)) (fun _ _ _ ↦ sq_nonneg _)
  have hix : b ix = x := congrFun hb ix
  have hiv : b iv = v := congrFun hb iv
  rw [Finset.sum_pair hne, hix, hiv, ← twice_rotationSpeedSq_eq_sum b hA] at hpair
  have hp := pow_le_pow_left₀ (norm_nonneg _) hnn 2
  linarith

/-- The operator norm of a skew endomorphism is controlled by its rotation speed. -/
theorem opNorm_le_rotationSpeed {A : F →L[ℝ] F} (hA : star A = -A) :
    ‖A‖ ≤ Real.sqrt (rotationSpeedSq A) := by
  refine A.opNorm_le_bound (Real.sqrt_nonneg _) ?_
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : F := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hnorm.le, inv_mul_cancel₀ hnorm.ne']
  have hs := norm_eval_sq_le_rotationSpeedSq hA hu
  have h : ‖A u‖ ≤ Real.sqrt (rotationSpeedSq A) := by
    rw [← Real.sqrt_sq (norm_nonneg (A u))]
    exact Real.sqrt_le_sqrt hs
  rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hnorm.le, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hnorm).mp h

end

end YauGap.Rotation
