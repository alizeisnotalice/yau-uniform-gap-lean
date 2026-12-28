module

public import YauGap.Rotation.Exponential
public import YauGap.Rotation.ExponentialMetric
public import YauGap.Rotation.PlanarTransport
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

open NormedSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_skew_exp_apply (A : F →L[ℝ] F) (z : F) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (t • A) z) (A (exp (s • A) z)) s := by
  let ev : (F →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F z
  exact ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)

/-- Uniqueness for the autonomous linear equation of an infinitesimal rotation. -/
theorem eq_exp_of_skew_ode {A : F →L[ℝ] F} (hA : star A = -A) {f : ℝ → F}
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    exp (t • A) (f 0) = f t := by
  let d (s : ℝ) := exp (s • A) (f 0) - f s
  have hd (s : ℝ) : HasDerivAt d (A (d s)) s := by
    have hAd : A (d s) = A (exp (s • A) (f 0)) - A (f s) := A.map_sub _ _
    rw [hAd]
    change HasDerivAt ((fun q : ℝ ↦ exp (q • A) (f 0)) - f) _ s
    exact (hasDerivAt_skew_exp_apply A (f 0) s).sub (hf s)
  have hzero (s : ℝ) : HasDerivAt (fun q : ℝ ↦ ‖d q‖ ^ 2) 0 s := by
    have hskew := skew_inner hA (d s) (d s)
    have hs := real_inner_comm (A (d s)) (d s)
    convert (hd s).norm_sq using 1
    linarith
  have h := is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
    (fun s ↦ (hzero s).deriv) t 0
  have hd₀ : d 0 = 0 := by
    dsimp only [d]
    rw [zero_smul, exp_zero]
    exact sub_self _
  rw [hd₀, norm_zero, zero_pow (by norm_num)] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem star_planarGenerator (y w : F) :
    star (planarGenerator y w) = -(planarGenerator y w) := by
  ext x
  apply ext_inner_left ℝ
  intro z
  change ⟪z, (planarGenerator y w).adjoint x⟫_ℝ = ⟪z, -(planarGenerator y w x)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, planarGenerator_skew, inner_neg_right]

omit [CompleteSpace F] in
theorem planarGenerator_apply_tangentDirection {y w : F} (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) : planarGenerator y w w = -y := by
  simp [hyw, hw]

omit [CompleteSpace F] in
theorem planarGenerator_apply_arc {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) :
    planarGenerator y w (planarArc y w s) = planarArcTangent y w s := by
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [planarArc, map_add, map_smul, map_smul, planarGenerator_moves_normal hy hwy,
    planarGenerator_apply_tangentDirection hw hyw, planarArcTangent, smul_neg, neg_smul, add_comm]

omit [CompleteSpace F] in
theorem planarGenerator_apply_arcTangent {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) :
    planarGenerator y w (planarArcTangent y w s) = -planarArc y w s := by
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [planarArcTangent, map_add, map_smul, map_smul, planarGenerator_moves_normal hy hwy,
    planarGenerator_apply_tangentDirection hw hyw, planarArc, smul_neg, neg_smul, neg_add, add_comm]

/-- The exponential of the unit planar generator realizes the great-circle arc. -/
theorem exp_planarGenerator_apply_base {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) :
    exp (s • planarGenerator y w) y = planarArc y w s := by
  have h (t : ℝ) : HasDerivAt (planarArc y w) (planarGenerator y w (planarArc y w t)) t := by
    rw [planarGenerator_apply_arc hy hw hyw]
    exact hasDerivAt_planarArc y w t
  simpa only [planarArc, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
    eq_exp_of_skew_ode (star_planarGenerator y w) h s

/-- The same exponential acts by spherical parallel transport on the starting tangent space. -/
theorem exp_planarGenerator_eq_planarTransport {y w z : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (hyz : ⟪y, z⟫_ℝ = 0) (s : ℝ) :
    exp (s • planarGenerator y w) z = planarTransport y w z s := by
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hfix : planarGenerator y w (z - ⟪w, z⟫_ℝ • w) = 0 := by
    rw [map_sub, map_smul, planarGenerator_apply_tangentDirection hw hyw]
    simp [hyz, smul_neg]
  have h (t : ℝ) : HasDerivAt (planarTransport y w z)
      (planarGenerator y w (planarTransport y w z t)) t := by
    have hD := hasDerivAt_planarTransport y w z t
    convert hD using 1
    rw [planarTransport, map_add, map_smul, hfix, zero_add, planarGenerator_apply_arcTangent hy hw hyw]
    rw [smul_neg, neg_smul]
  simpa only [planarTransport_zero] using eq_exp_of_skew_ode (star_planarGenerator y w) h s

end

end YauGap.Rotation
