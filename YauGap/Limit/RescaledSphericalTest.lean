module

public import YauGap.Limit.RescaledConnectionTest
public import YauGap.Geometry.ReillySphereField
public import Mathlib.Tactic.LinearCombination

/-! # The intrinsic sphere divergence test in blow-up coordinates -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Function
open YauGap.Geometry
open scoped InnerProductSpace Topology

variable {n : ℕ}

/-- The divergence of a tangent sphere field with constant coordinate
components is exactly the logarithmic derivative of the volume
density. -/
theorem sphereDivergence_constant_chart_frame
    {X : LocalModel (n + 1) → LocalAmbient n} {x v : LocalModel (n + 1)}
    {W : LocalAmbient n → LocalAmbient n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) (hW : DifferentiableAt ℝ W (X x))
    (hframe : W ∘ X =ᶠ[𝓝 x] fun y => fderiv ℝ X y v) :
    Area.jacobian X x * sphereDivergence W (X x) = fderiv ℝ (Area.jacobian X) x v := by
  rw [← chartDivergence_comp_ambientSphere (hX.differentiableAt (by norm_num)) hs himm hW,
    chartDivergence_congr hframe]
  exact chartDivergence_constant_frame hX himm v

/-- The intrinsic divergence of the tested covector component becomes
the derivative of the product with the chart density. This is the exact
term to which the test `φ / J` is applied. -/
theorem sphereDivergence_covector_test_chart
    {X : LocalModel (n + 1) → LocalAmbient n} {x v : LocalModel (n + 1)}
    {W : LocalAmbient n → LocalAmbient n} {p φ : LocalAmbient n → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) (hW : DifferentiableAt ℝ W (X x))
    (hp : DifferentiableAt ℝ p (X x)) (hφ : DifferentiableAt ℝ φ (X x))
    (hWt : ⟪W (X x), X x⟫_ℝ = 0)
    (hframe : W ∘ X =ᶠ[𝓝 x] fun y => fderiv ℝ X y v) :
    Area.jacobian X x * sphereDivergence (fun q => (p q * φ q) • W q) (X x) =
      (fderiv ℝ (p ∘ X) x v) * φ (X x) * Area.jacobian X x +
        p (X x) * ((fderiv ℝ (φ ∘ X) x v) * Area.jacobian X x +
          φ (X x) * fderiv ℝ (Area.jacobian X) x v) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hdiv := sphereDivergence_constant_chart_frame hX hs himm hW hframe
  have hframe₀ : W (X x) = fderiv ℝ X x v := hframe.self_of_nhds
  have hprod : DifferentiableAt ℝ (fun q => p q * φ q) (X x) := hp.mul hφ
  have hD := congrArg (fun L : LocalAmbient n →L[ℝ] ℝ => L (W (X x)))
    (hp.hasFDerivAt.mul hφ.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => p q * φ q) (X x) (W (X x)) = _ at hD
  rw [sphereDivergence_smul hW hprod hWt, hD, fderiv_comp x hp hXd, fderiv_comp x hφ hXd]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  rw [← hframe₀, ← hdiv]
  ring


/-- Cancelling the dimension factor in the sphere volume density gives
the exact weak test expression for the normalized rescaled metric. -/
theorem sphereDivergence_covector_test_normalized
    {X : LocalModel (n + 1) → LocalAmbient n} {x v : LocalModel (n + 1)}
    {W : LocalAmbient n → LocalAmbient n} {p φ : LocalAmbient n → ℝ}
    {r : ℝ} (hr : 0 < r) (hX : ContDiffAt ℝ 2 X (r • x))
    (hs : ∀ᶠ y in 𝓝 x, ‖X (r • y)‖ = 1)
    (himm : Injective (fderiv ℝ X (r • x)))
    (hW : DifferentiableAt ℝ W (X (r • x))) (hp : DifferentiableAt ℝ p (X (r • x)))
    (hφ : DifferentiableAt ℝ φ (X (r • x))) (hWt : ⟪W (X (r • x)), X (r • x)⟫_ℝ = 0)
    (hframe : (fun y => W (X (r • y))) =ᶠ[𝓝 x] fun y => fderiv ℝ (fun z => X (r • z)) y v) :
    (let Y := fun y : LocalModel (n + 1) => X (r • y)
     let J := fun y : LocalModel (n + 1) => Area.jacobian X (r • y)
     J x * sphereDivergence (fun q => (p q * φ q) • W q) (Y x) =
       (fderiv ℝ (p ∘ Y) x v) * φ (Y x) * J x +
         p (Y x) * ((fderiv ℝ (φ ∘ Y) x v) * J x + φ (Y x) * fderiv ℝ J x v)) := by
  let Y := fun y : LocalModel (n + 1) => X (r • y)
  let J := fun y : LocalModel (n + 1) => Area.jacobian X (r • y)
  let C := r ^ (n + 1)
  let T := r • ContinuousLinearMap.id ℝ (LocalModel (n + 1))
  have hY : ContDiffAt ℝ 2 Y x := hX.comp x T.contDiff.contDiffAt
  have hYinj : Injective (fderiv ℝ Y x) := by
    change Injective (fderiv ℝ (fun y => X (r • y)) x)
    rw [fderiv_comp_smul]
    intro u w h
    exact himm ((smul_right_injective _ hr.ne') h)
  have hJac : Area.jacobian Y = fun y => C * J y :=
    funext fun y => chartJacobian_dilate X r hr.le y
  have hJd : DifferentiableAt ℝ J x :=
    (differentiableAt_chartJacobian hX himm).comp x T.differentiableAt
  have hh := sphereDivergence_covector_test_chart hY hs hYinj hW hp hφ hWt hframe
  rw [hJac, fderiv_const_mul hJd] at hh
  simp only [smul_apply, smul_eq_mul] at hh
  have hC : C ≠ 0 := pow_ne_zero _ hr.ne'
  change J x * sphereDivergence (fun q => (p q * φ q) • W q) (Y x) =
    fderiv ℝ (p ∘ Y) x v * φ (Y x) * J x +
      p (Y x) * (fderiv ℝ (φ ∘ Y) x v * J x + φ (Y x) * fderiv ℝ J x v)
  apply mul_left_cancel₀ hC
  linear_combination hh

end YauGap.Limit
