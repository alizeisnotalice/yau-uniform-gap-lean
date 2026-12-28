module

public import YauGap.Geometry.ReillyRadialExtension
public import YauGap.Geometry.ReillySphereField
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

theorem fderiv_radialRetraction_eq_roundProjection {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (v : LocalAmbient n) : fderiv ℝ radialRetraction q v = roundProjection q v := by
  have hS : ‖q‖ ^ 2 ≠ 0 := by rw [hq, one_pow]; exact one_ne_zero
  have hRoot := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt hS
  have hNorm : HasFDerivAt (fun z : LocalAmbient n => ‖z‖) (innerSL ℝ q) q := by
    have he : (1 / (2 * Real.sqrt (‖q‖ ^ 2))) • (2 • innerSL ℝ q) = innerSL ℝ q := by
      ext v
      rw [hq, one_pow, Real.sqrt_one, mul_one]
      simp only [two_smul]
      change (1 / 2 : ℝ) * (⟪q, v⟫_ℝ + ⟪q, v⟫_ℝ) = ⟪q, v⟫_ℝ
      ring
    rw [he] at hRoot
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hRoot
  have hInv := (hasFDerivAt_inv (show ‖q‖ ≠ 0 from hq.symm ▸ one_ne_zero)).comp q hNorm
  have hD := hInv.smul (hasFDerivAt_id (𝕜 := ℝ) q)
  change HasFDerivAt (radialRetraction : LocalAmbient n → LocalAmbient n) _ q at hD
  rw [hD.fderiv]
  change ‖q‖⁻¹ • v + (⟪q, v⟫_ℝ • (-(‖q‖ ^ 2)⁻¹)) • q = v - ⟪v, q⟫_ℝ • q
  simp [hq, smul_eq_mul, mul_neg, neg_smul, real_inner_comm, sub_eq_add_neg]

/-- Radial normalization preserves the tangential gradient and removes its radial component. -/
theorem gradient_radialExtension_eq_sphereProjectedGradient {f : LocalAmbient n → ℝ}
    {q : LocalAmbient n} (hq : ‖q‖ = 1) (hf : DifferentiableAt ℝ f q) :
    gradient (radialExtension f) q = sphereProjectedGradient f q := by
  apply ext_inner_right ℝ
  intro v
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hf' : DifferentiableAt ℝ f (radialRetraction q) := by
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hf
  rw [inner_gradient_left, radialExtension,
    fderiv_comp q hf' ((contDiffAt_radialRetraction (k := 1) hq0).differentiableAt_one),
    ContinuousLinearMap.comp_apply, fderiv_radialRetraction_eq_roundProjection hq,
    radialRetraction_eq_self_of_norm_eq_one hq, ← inner_gradient_left, sphereProjectedGradient]
  rw [roundProjection, roundProjection, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm q v]
  ring

/-- Unit-sphere normal derivatives are unchanged by radial normalization. -/
theorem normalDerivative_radialExtension_of_unit {X ν : LocalModel n → LocalAmbient n}
    {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (hX : ‖X x‖ = 1) (hν : ν x ∈ sphericalNormalSpace X x)
    (hf : DifferentiableAt ℝ f (X x)) :
    normalDerivative X ν (radialExtension f) x = normalDerivative X ν f x := by
  have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hν.2
  change fderiv ℝ (radialExtension f) (X x) (ν x) = fderiv ℝ f (X x) (ν x)
  rw [← inner_gradient_left, gradient_radialExtension_eq_sphereProjectedGradient hX hf]
  exact sphereProjectedGradient_inner_of_tangent f hOrth

end

end YauGap.Geometry
