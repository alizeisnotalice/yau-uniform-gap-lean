module

public import YauGap.Hodge.Green
public import YauGap.Hodge.CovariantDerivative
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem roundLaplacian_zonal_one (u : LocalAmbient n) {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    roundLaplacian (fun y => ⟪u, y⟫_ℝ) q = -((n : ℝ) + 1) * ⟪u, q⟫_ℝ := by
  have h := roundLaplacian_zonal (φ := fun x : ℝ => x) contDiff_id (u := u) hq
  have h1 : deriv (fun x : ℝ => x) = fun _ => 1 :=
    funext fun x => (hasDerivAt_id x).deriv
  rw [h1, deriv_const, mul_zero, zero_sub, mul_one] at h
  exact h.trans (neg_mul _ _).symm

/-- The zonal powers form a triangular family for spherical Laplace. -/
theorem roundLaplacian_zonal_pow (u : LocalAmbient n) (k : ℕ) {q : LocalAmbient n}
    (hq : ‖q‖ = 1) :
    roundLaplacian (fun y => ⟪u, y⟫_ℝ ^ (k + 2)) q =
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖u‖ ^ 2 * ⟪u, q⟫_ℝ ^ k -
        ((k : ℝ) + 2) * ((k : ℝ) + n + 2) * ⟪u, q⟫_ℝ ^ (k + 2) := by
  let φ := fun x : ℝ => x ^ (k + 2)
  have hφ : ContDiff ℝ 2 φ := contDiff_id.pow _
  have h₁ : deriv φ = fun x : ℝ => ((k : ℝ) + 2) * x ^ (k + 1) := by
    funext x
    change deriv (fun y : ℝ => y ^ (k + 2)) x = _
    rw [deriv_pow_field]
    simp
  have h₂ : deriv (deriv φ) = fun x : ℝ => ((k : ℝ) + 2) * (((k : ℝ) + 1) * x ^ k) := by
    rw [h₁]
    funext x
    rw [deriv_const_mul_field, deriv_pow_field]
    simp
  change roundLaplacian (φ ∘ fun y => ⟪u, y⟫_ℝ) q = _
  have h := roundLaplacian_zonal hφ (u := u) hq
  change roundLaplacian (φ ∘ fun y => ⟪u, y⟫_ℝ) q = _ at h
  rw [h, h₂, h₁]
  simp only [pow_add, pow_one]
  ring

private theorem roundGradient_add_mul {f g : LocalAmbient n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (k : ℝ) :
    roundGradient (fun y => f y + k * g y) = fun q => roundGradient f q + k • roundGradient g q := by
  funext q
  have hD := ((hf q).hasFDerivAt.add ((hg q).hasFDerivAt.const_mul k)).fderiv
  change fderiv ℝ (fun y => f y + k * g y) q = fderiv ℝ f q + k • fderiv ℝ g q at hD
  let P := sphereTangentProjection q
  have hP (z : LocalAmbient n) : roundProjection q z = P z := by
    rw [sphereTangentProjection_apply, roundProjection, real_inner_comm q z]
  simp only [roundGradient, hP, gradient, hD, map_add, map_smul]

theorem roundLaplacian_add_mul {f g : LocalAmbient n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℝ) (q : LocalAmbient n) :
    roundLaplacian (fun y => f y + k * g y) q = roundLaplacian f q + k * roundLaplacian g q := by
  have hDf : DifferentiableAt ℝ (roundGradient f) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hDg : DifferentiableAt ℝ (roundGradient g) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt).differentiableAt (by simp)
  have hDg' : DifferentiableAt ℝ (fun y => k • roundGradient g y) q := hDg.const_smul k
  have hScale : sphereDivergence (fun y => k • roundGradient g y) q =
      k * sphereDivergence (roundGradient g) q := by
    have hFD := (hDg.hasFDerivAt.const_smul k).fderiv
    change fderiv ℝ (fun y => k • roundGradient g y) q = k • fderiv ℝ (roundGradient g) q at hFD
    rw [sphereDivergence, hFD]
    change LinearMap.trace ℝ (LocalAmbient n) (k • (fderiv ℝ (roundGradient g) q).toLinearMap) -
      ⟪k • fderiv ℝ (roundGradient g) q q, q⟫_ℝ = _
    simp only [sphereDivergence, map_smul, smul_eq_mul, real_inner_smul_left]
    ring
  rw [roundLaplacian, roundGradient_add_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)),
    sphereDivergence_add hDf hDg', hScale]
  rfl

theorem roundLaplacian_zero (q : LocalAmbient n) : roundLaplacian (fun _ => 0) q = 0 := by
  have hG : roundGradient (fun _ : LocalAmbient n => (0 : ℝ)) = fun _ => 0 := by
    funext y
    rw [roundGradient, gradient, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).fderiv,
      map_zero, roundProjection, inner_zero_left, zero_smul, sub_zero]
  rw [roundLaplacian, hG, sphereDivergence, (hasFDerivAt_const (𝕜 := ℝ) (0 : LocalAmbient n) q).fderiv]
  simp

theorem roundLaplacian_mul_const {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℝ)
    (q : LocalAmbient n) : roundLaplacian (fun y => k * f y) q = k * roundLaplacian f q := by
  simpa only [zero_add, roundLaplacian_zero] using
    roundLaplacian_add_mul (f := fun _ => 0) contDiff_const hf k q

end

end YauGap.Hodge
