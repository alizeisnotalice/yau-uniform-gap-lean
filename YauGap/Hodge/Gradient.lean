module

public import YauGap.Hodge.CovariantDerivative

@[expose] public section

open scoped ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem inner_sphereTangentProjection_comm (q v w : LocalAmbient n) :
    ⟪v, sphereTangentProjection q w⟫_ℝ = ⟪sphereTangentProjection q v, w⟫_ℝ := by
  rw [sphereTangentProjection_apply, sphereTangentProjection_apply,
    inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm q v, mul_comm ⟪q, w⟫_ℝ]

theorem inner_sphereTangentProjection_position {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (w : LocalAmbient n) : ⟪sphereTangentProjection q w, q⟫_ℝ = 0 := by
  rw [sphereTangentProjection_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hq, one_pow, mul_one, real_inner_comm q w, sub_self]

/-- The covariant derivative of a spherical gradient is symmetric, including when
displayed as an ambient matrix with zero radial row and column. -/
theorem covariantDerivative_gradient_symm {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) (hq : ‖q‖ = 1) (v w : LocalAmbient n) :
    ⟪v, covariantDerivative (gradient f) q w⟫_ℝ =
      ⟪w, covariantDerivative (gradient f) q v⟫_ℝ := by
  let G := gradient f
  let P := sphereTangentProjection q
  let R := fun y => ⟪G y, y⟫_ℝ
  have hG : DifferentiableAt ℝ G q := by
    let T : (LocalAmbient n →L[ℝ] ℝ) →L[ℝ] LocalAmbient n :=
      (InnerProductSpace.toDual ℝ (LocalAmbient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact T.differentiableAt.comp q ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
  have hR : DifferentiableAt ℝ R q := hG.inner ℝ differentiableAt_id
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hR₁ := (contDiffAt_radialRetraction (k := 1) hq0).differentiableAt_one
  have hPR (x : LocalAmbient n) : fderiv ℝ radialRetraction q x = P x := by
    rw [fderiv_radialRetraction_eq_roundProjection hq]
    change roundProjection q x = _
    rw [sphereTangentProjection_apply, roundProjection, real_inner_comm q x]
  have hProj : HasFDerivAt (fun y => roundProjection y (G y))
      (fderiv ℝ G q - (R q • ContinuousLinearMap.id ℝ _ + (fderiv ℝ R q).smulRight q)) q := by
    exact hG.hasFDerivAt.sub (hR.hasFDerivAt.smul (hasFDerivAt_id q))
  have hProj₀ : HasFDerivAt (fun y => roundProjection y (G y))
      (fderiv ℝ G q - (R q • ContinuousLinearMap.id ℝ _ + (fderiv ℝ R q).smulRight q))
      (radialRetraction q) := by
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hProj
  have hProj' := hProj₀.comp q hR₁.hasFDerivAt
  have hCov (x y : LocalAmbient n) :
      ⟪x, covariantDerivative G q y⟫_ℝ =
        ⟪P x, fderiv ℝ G q (P y)⟫_ℝ - R q * ⟪P x, P y⟫_ℝ := by
    change ⟪x, P (fderiv ℝ (radialTangentField G) q y)⟫_ℝ = _
    rw [show ⟪x, P (fderiv ℝ (radialTangentField G) q y)⟫_ℝ =
      ⟪P x, fderiv ℝ (radialTangentField G) q y⟫_ℝ from inner_sphereTangentProjection_comm q _ _]
    have he := DFunLike.congr_fun hProj'.fderiv y
    change fderiv ℝ (radialTangentField G) q y =
      fderiv ℝ G q (fderiv ℝ radialRetraction q y) -
        (R q • fderiv ℝ radialRetraction q y +
          fderiv ℝ R q (fderiv ℝ radialRetraction q y) • q) at he
    rw [he, hPR, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sphereTangentProjection_position hq, mul_zero, add_zero]
  rw [hCov v w, hCov w v]
  have he :
      ⟪P v, fderiv ℝ G q (P w)⟫_ℝ = ⟪P w, fderiv ℝ G q (P v)⟫_ℝ := by
    rw [real_inner_comm (fderiv ℝ G q (P w)) (P v),
      real_inner_comm (fderiv ℝ G q (P v)) (P w)]
    exact (inner_fderiv_gradient_eq_second hf (P w) (P v)).trans
      ((hf.isSymmSndFDerivAt (by simp) (P w) (P v)).trans
        (inner_fderiv_gradient_eq_second hf (P v) (P w)).symm)
  rw [he, real_inner_comm (P v) (P w)]

end

end YauGap.Hodge
