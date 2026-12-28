module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import YauGap.Rotation.PlanarTransport
public import YauGap.Geometry.ReillyDivergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace YauGap.Rotation

open YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
@[simp]
theorem planarArc_zero (y w : F) : planarArc y w 0 = y := by
  simp [planarArc]

omit [CompleteSpace F] in
theorem inner_pole_planarArc {y w : F} (hy : ‖y‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    (a : ℝ) : ⟪y, planarArc y w a⟫_ℝ = Real.cos a := by
  rw [planarArc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hy, hyw]
  ring

omit [CompleteSpace F] in
theorem arccos_inner_planarArc {y w : F} (hy : ‖y‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    {a : ℝ} (ha : a ∈ Icc 0 π) : Real.arccos ⟪y, planarArc y w a⟫_ℝ = a := by
  rw [inner_pole_planarArc hy hyw, Real.arccos_cos ha.1 ha.2]

omit [CompleteSpace F] in
theorem roundProjection_pole_planarArc {y w : F} (hy : ‖y‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    (a : ℝ) : roundProjection (planarArc y w a) y = (-Real.sin a) • planarArcTangent y w a := by
  rw [roundProjection, inner_pole_planarArc hy hyw]
  unfold planarArc planarArcTangent
  have h := Real.sin_sq_add_cos_sq a
  calc
    _ = (1 - (Real.cos a) ^ 2) • y + (-(Real.cos a * Real.sin a)) • w := by module
    _ = _ := by
      rw [show 1 - (Real.cos a) ^ 2 = (Real.sin a) ^ 2 by linarith only [h]]
      module

omit [CompleteSpace F] in
private theorem inner_roundProjection_swap (x u v : F) :
    ⟪u, roundProjection x v⟫_ℝ = ⟪roundProjection x u, v⟫_ℝ := by
  simp only [roundProjection, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x v]
  ring

/-- An ordinary ambient test differentiates along the true unit meridian
by pairing its spherical gradient with the meridian velocity. -/
theorem deriv_meridian_test {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    {φ : F → ℝ} {a : ℝ} (hφ : DifferentiableAt ℝ φ (planarArc y w a)) :
    deriv (fun b ↦ φ (planarArc y w b)) a =
      ⟪sphereProjectedGradient φ (planarArc y w a), planarArcTangent y w a⟫_ℝ := by
  rw [sphereProjectedGradient_inner_of_tangent φ
    ((real_inner_comm _ _).trans (inner_planarArcTangent_planarArc_eq_zero hy hw hyw a))]
  exact (hφ.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_planarArc y w a)).deriv

/-- The angular derivative of a radial function pairs with the meridian derivative
of an arbitrary ambient test through the genuine spherical gradient. -/
theorem inner_sphericalGradient_radial_meridian {y w : F}
    (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    {K : ℝ → ℝ} {φ : F → ℝ} {a k' : ℝ} (ha : a ∈ Ioo 0 π)
    (hK : HasDerivAt K k' a) (hφ : DifferentiableAt ℝ φ (planarArc y w a)) :
    ⟪sphereProjectedGradient (fun z ↦ K (Real.arccos ⟪y, z⟫_ℝ)) (planarArc y w a),
        sphereProjectedGradient φ (planarArc y w a)⟫_ℝ =
      k' * deriv (fun b ↦ φ (planarArc y w b)) a := by
  let x := planarArc y w a
  let u := sphereProjectedGradient φ x
  have hx : ‖x‖ = 1 := norm_planarArc_eq_one hy hw hyw a
  have hxu : ⟪x, u⟫_ℝ = 0 := inner_roundProjection_eq_zero hx _
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hcos₀ : Real.cos a ≠ -1 := by
    intro h
    have hh := Real.sin_sq_add_cos_sq a
    rw [h] at hh
    nlinarith only [hh, sq_pos_of_ne_zero hsin.ne']
  have hcos₁ : Real.cos a ≠ 1 := by
    intro h
    have hh := Real.sin_sq_add_cos_sq a
    rw [h] at hh
    nlinarith only [hh, sq_pos_of_ne_zero hsin.ne']
  have hangle : Real.arccos ⟪y, x⟫_ℝ = a := arccos_inner_planarArc hy hyw ⟨ha.1.le, ha.2.le⟩
  have hsqrt : √(1 - ⟪y, x⟫_ℝ ^ 2) = Real.sin a := by
    rw [inner_pole_planarArc hy hyw]
    rw [show 1 - Real.cos a ^ 2 = Real.sin a ^ 2 by linarith [Real.sin_sq_add_cos_sq a],
      Real.sqrt_sq hsin.le]
  have hAngle : HasFDerivAt (fun z : F ↦ Real.arccos ⟪y, z⟫_ℝ)
      ((-(1 / Real.sin a)) • innerSL ℝ y) x := by
    have hh : ⟪y, x⟫_ℝ = Real.cos a := inner_pole_planarArc hy hyw a
    have hd := (Real.hasDerivAt_arccos (hh.trans_ne hcos₀) (hh.trans_ne hcos₁)).comp_hasFDerivAt x
      ((innerSL ℝ y).hasFDerivAt (x := x))
    simpa only [hsqrt, Function.comp_def, innerSL_apply_apply] using hd
  have hK' : HasDerivAt K k' (Real.arccos ⟪y, x⟫_ℝ) := by rwa [hangle]
  have hd := hK'.comp_hasFDerivAt x hAngle
  change ⟪sphereProjectedGradient _ x, u⟫_ℝ = _
  rw [sphereProjectedGradient_inner_of_tangent _ hxu]
  change fderiv ℝ (K ∘ fun z ↦ Real.arccos ⟪y, z⟫_ℝ) x u = _
  rw [hd.fderiv]
  change k' * (-(1 / Real.sin a) * ⟪y, u⟫_ℝ) = _
  have hinner : ⟪y, u⟫_ℝ = (-Real.sin a) * ⟪planarArcTangent y w a, gradient φ x⟫_ℝ := by
    unfold u sphereProjectedGradient
    rw [inner_roundProjection_swap, roundProjection_pole_planarArc hy hyw, real_inner_smul_left]
  rw [hinner, deriv_meridian_test hy hw hyw hφ]
  have htu : ⟪planarArcTangent y w a, x⟫_ℝ = 0 :=
    inner_planarArcTangent_planarArc_eq_zero hy hw hyw a
  have hp : ⟪sphereProjectedGradient φ x, planarArcTangent y w a⟫_ℝ =
      ⟪planarArcTangent y w a, gradient φ x⟫_ℝ := by
    unfold sphereProjectedGradient roundProjection
    have hz : ⟪x, planarArcTangent y w a⟫_ℝ = 0 := (real_inner_comm _ _).trans htu
    rw [inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero]
    exact real_inner_comm _ _
  change _ = k' * ⟪sphereProjectedGradient φ x, planarArcTangent y w a⟫_ℝ
  rw [hp]
  field_simp [hsin.ne']

omit [CompleteSpace F] in
/-- Pullback of a continuously differentiable test by the actual meridian is
absolutely continuous on each closed radial interval. -/
theorem meridian_test_absolutelyContinuous (y w : F) {φ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    AbsolutelyContinuousOnInterval (fun a ↦ φ (planarArc y w a)) 0 t := by
  have hArc : ContDiff ℝ 1 (planarArc y w) := by
    unfold planarArc
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  exact (hφ.comp hArc).contDiffOn.absolutelyContinuousOnInterval

end

end YauGap.Rotation
