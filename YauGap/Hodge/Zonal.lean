module

public import YauGap.Hodge.AmbientDivergence
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open scoped ContDiff InnerProductSpace
open Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The round Laplacian expressed as spherical divergence of the projected gradient. -/
def roundLaplacian (f : LocalAmbient n → ℝ) (q : LocalAmbient n) : ℝ :=
  sphereDivergence (roundGradient f) q

theorem gradient_zonal {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (u q : LocalAmbient n) :
    gradient (fun y => φ ⟪u, y⟫_ℝ) q = deriv φ ⟪u, q⟫_ℝ • u := by
  apply ext_inner_right ℝ
  intro w
  have hφq := (hφ ⟪u, q⟫_ℝ).hasDerivAt
  have h := hφq.comp_hasFDerivAt q (innerSL ℝ u).hasFDerivAt
  have hEq := DFunLike.congr_fun h.fderiv w
  change fderiv ℝ (fun y => φ ⟪u, y⟫_ℝ) q w = deriv φ ⟪u, q⟫_ℝ * ⟪u, w⟫_ℝ at hEq
  rw [real_inner_smul_left, inner_gradient_left, hEq]

theorem roundGradient_zonal {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (u : LocalAmbient n) :
    roundGradient (fun y => φ ⟪u, y⟫_ℝ) =
      fun q => deriv φ ⟪u, q⟫_ℝ • roundProjection q u := by
  funext q
  rw [roundGradient, gradient_zonal hφ, roundProjection, roundProjection, real_inner_smul_left,
    smul_sub, smul_smul]

/-- The divergence of the tangent projection of a constant ambient vector is
the negative spherical dimension times its coordinate function. -/
theorem sphereDivergence_roundProjection_const (u : LocalAmbient n) {q : LocalAmbient n}
    (hq : ‖q‖ = 1) :
    sphereDivergence (fun y => roundProjection y u) q =
      -((n : ℝ) + 1) * ⟪u, q⟫_ℝ := by
  have hD : DifferentiableAt ℝ (innerSL ℝ u) q := (innerSL ℝ u).differentiableAt
  change sphereDivergence (fun y => u - ⟪u, y⟫_ℝ • y) q = _
  have hK : DifferentiableAt ℝ (fun y => ⟪u, y⟫_ℝ • y) q := hD.smul differentiableAt_id
  have hRad := sphereDivergence_radial (g := fun y => ⟪u, y⟫_ℝ) hD hq
  rw [sphereDivergence_sub (differentiableAt_const u) hK, hRad]
  have hConst : sphereDivergence (fun _ : LocalAmbient n => u) q = 0 := by
    rw [sphereDivergence, (hasFDerivAt_const (𝕜 := ℝ) u q).fderiv]
    simp
  rw [hConst]
  change 0 - ((n + 1 : ℕ) : ℝ) * ⟪u, q⟫_ℝ = _
  push_cast
  ring

/-- The zonal Laplacian formula, including the dimension factor and the
coefficient of the second derivative. -/
theorem roundLaplacian_zonal {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {u q : LocalAmbient n} (hq : ‖q‖ = 1) :
    roundLaplacian (fun y => φ ⟪u, y⟫_ℝ) q =
      (‖u‖ ^ 2 - ⟪u, q⟫_ℝ ^ 2) * deriv (deriv φ) ⟪u, q⟫_ℝ -
        ((n : ℝ) + 1) * ⟪u, q⟫_ℝ * deriv φ ⟪u, q⟫_ℝ := by
  let g := fun y : LocalAmbient n => deriv φ ⟪u, y⟫_ℝ
  let V := fun y => roundProjection y u
  have hφ' : Differentiable ℝ (deriv φ) :=
    hφ.differentiable_deriv_two
  have hg : DifferentiableAt ℝ g q := (hφ' _).comp q (innerSL ℝ u).differentiableAt
  have hV : DifferentiableAt ℝ V q :=
    (differentiableAt_const u).sub ((innerSL ℝ u).differentiableAt.smul differentiableAt_id)
  have hVt : ⟪V q, q⟫_ℝ = 0 := by
    change ⟪roundProjection q u, q⟫_ℝ = 0
    rw [roundProjection, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hq, one_pow, mul_one, sub_self]
  unfold roundLaplacian
  rw [roundGradient_zonal (hφ.differentiable (by norm_num)) u]
  change sphereDivergence (fun y => g y • V y) q = _
  rw [sphereDivergence_smul hV hg hVt, sphereDivergence_roundProjection_const u hq]
  have hG := (hφ' ⟪u, q⟫_ℝ).hasDerivAt.comp_hasFDerivAt q (innerSL ℝ u).hasFDerivAt
  have hEq := DFunLike.congr_fun hG.fderiv (V q)
  change fderiv ℝ g q (V q) = deriv (deriv φ) ⟪u, q⟫_ℝ * ⟪u, V q⟫_ℝ at hEq
  have hIV : ⟪u, V q⟫_ℝ = ‖u‖ ^ 2 - ⟪u, q⟫_ℝ ^ 2 := by
    change ⟪u, roundProjection q u⟫_ℝ = _
    simp only [roundProjection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two]
  rw [hEq, hIV]
  dsimp only [g]
  ring

end

end YauGap.Hodge
