module

public import YauGap.Rotation.ExponentialGeometry

@[expose] public section

open NormedSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem unitary_inner_apply {U : F →L[ℝ] F} (hU : U ∈ unitary (F →L[ℝ] F)) (x y : F) :
    ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, (star U * U) y⟫_ℝ = _
  rw [(Unitary.mem_iff.mp hU).1]
  rfl

/-- Left translation of the velocity of a differentiable orthogonal curve is skew-adjoint. -/
theorem orthogonalCurve_bodyVelocity_skew {g : ℝ → F →L[ℝ] F} {t : ℝ} {g' : F →L[ℝ] F}
    (hg : HasDerivAt g g' t) (hgU : ∀ s, g s ∈ unitary (F →L[ℝ] F)) :
    star (star (g t) * g') = -(star (g t) * g') := by
  let A := star (g t) * g'
  have hd (x : F) : HasDerivAt (fun s ↦ g s x) (g' x) t :=
    (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt t hg
  have hskew (x y : F) :
      ⟪g' x, g t y⟫_ℝ + ⟪g t x, g' y⟫_ℝ = 0 := by
    have h := (hd x).inner ℝ (hd y)
    have hfun : (fun s ↦ ⟪g s x, g s y⟫_ℝ) = fun _ : ℝ ↦ ⟪x, y⟫_ℝ :=
      funext fun s ↦ unitary_inner_apply (hgU s) x y
    rw [hfun, add_comm] at h
    exact h.unique (hasDerivAt_const _ _)
  have hAx (x y : F) : ⟪x, A y⟫_ℝ = ⟪g t x, g' y⟫_ℝ := by
    change ⟪x, (g t).adjoint (g' y)⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
  change star A = -A
  ext y
  apply ext_inner_left ℝ
  intro x
  change ⟪x, A.adjoint y⟫_ℝ = ⟪x, -(A y)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right, real_inner_comm y (A x),
    hAx y x, hAx x y, real_inner_comm (g' x) (g t y)]
  linarith [hskew x y]

/-- An actual orthogonal curve moves a unit vector at speed at most its group speed. -/
theorem orthogonalCurve_eval_velocity_le [FiniteDimensional ℝ F]
    {g : ℝ → F →L[ℝ] F} {t : ℝ} {g' : F →L[ℝ] F}
    (hg : HasDerivAt g g' t) (hgU : ∀ s, g s ∈ unitary (F →L[ℝ] F))
    {y : F} (hy : ‖y‖ = 1) :
    ‖g' y‖ ^ 2 ≤ rotationSpeedSq (star (g t) * g') := by
  let A := star (g t) * g'
  have hA : star A = -A := orthogonalCurve_bodyVelocity_skew hg hgU
  have hgg : g t * A = g' := by
    change g t * (star (g t) * g') = g'
    rw [← mul_assoc, (Unitary.mem_iff.mp (hgU t)).2, one_mul]
  have hEval : g t (A y) = g' y := congrArg (fun T : F →L[ℝ] F ↦ T y) hgg
  have hnorm : ‖g' y‖ ^ 2 = ‖A y‖ ^ 2 := by
    rw [← hEval, ← real_inner_self_eq_norm_sq, unitary_inner_apply (hgU t),
      real_inner_self_eq_norm_sq]
  rw [hnorm]
  exact norm_eval_sq_le_rotationSpeedSq hA hy

/-- For a skew exponential path, the left-translated derivative is its constant generator. -/
theorem skew_exp_bodyVelocity (A : F →L[ℝ] F) (hA : star A = -A) (t : ℝ) :
    star (exp (t • A)) * deriv (fun s : ℝ ↦ exp (s • A)) t = A := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hsk : star (t • A) = -(t • A) := by rw [star_smul, star_trivial, hA, smul_neg]
  have hu : exp (t • A) ∈ unitary (F →L[ℝ] F) :=
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hsk)
  rw [(hasDerivAt_exp_smul_const A t).deriv, ← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]

/-- The planar rotation arc is unit speed for the trace-normalized group metric. -/
theorem planar_exp_bodyVelocity_speed_sq [FiniteDimensional ℝ F] {y w : F}
    (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hwy : ⟪w, y⟫_ℝ = 0) (t : ℝ) :
    rotationSpeedSq (star (exp (t • planarGenerator y w)) *
      deriv (fun s : ℝ ↦ exp (s • planarGenerator y w)) t) = 1 := by
  rw [skew_exp_bodyVelocity _ (star_planarGenerator y w)]
  exact planarGenerator_trace_normalization hy hw hwy

end

end YauGap.Rotation
