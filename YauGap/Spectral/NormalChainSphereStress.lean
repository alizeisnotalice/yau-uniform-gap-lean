module

public import YauGap.Geometry.ReillyHarmonicField
public import YauGap.Geometry.ReillyInterface
public import YauGap.Spectral.NormalChainStress

@[expose] public section

open Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Geometry

variable {n : ℕ}

/-- The contraction of the true spherical stress tensor with a test
vector field. The projected gradient is tangent on the unit sphere. -/
noncomputable def normalChainSphereStressAction (f : LocalAmbient n → ℝ)
    (Y : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : LocalAmbient n :=
  normalChainStress (sphereProjectedGradient f q) (Y q)

/-- The true spherical stress has volume divergence
(
abla^2 f(
abla f,cdot)) on each harmonic side. The remaining
terms are the action of the stress on the derivative of the test. -/
theorem normal_chain_sphere_stress_divergence {f : LocalAmbient n → ℝ}
    {Y : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hq : ‖q‖ = 1) (hf : ContDiffAt ℝ ∞ f q)
    (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) (hH : Laplacian.laplacian f q = 0)
    (hY : DifferentiableAt ℝ Y q) (hYt : ⟪Y q,q⟫_ℝ = 0) :
    sphereDivergence (normalChainSphereStressAction f Y) q =
      roundHessian f q (sphereProjectedGradient f q) (Y q) +
        ‖sphereProjectedGradient f q‖^2 * sphereDivergence Y q -
        ⟪sphereProjectedGradient f q, fderiv ℝ Y q (sphereProjectedGradient f q)⟫_ℝ := by
  let g := sphereProjectedGradient f
  let A (y : LocalAmbient n) := ⟪g y, g y⟫_ℝ
  let B (y : LocalAmbient n) := -⟪g y, Y y⟫_ℝ
  have hf₂ : ContDiffAt ℝ 2 f q := hf.of_le (by simp)
  have hg : DifferentiableAt ℝ g q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf).differentiableAt (by simp)
  have hgt : ⟪g q,q⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (inner_sphereProjectedGradient_position hq)
  have hAction : normalChainSphereStressAction f Y = fun y => A y • Y y + B y • g y := by
    funext y
    simp only [normalChainSphereStressAction, normal_chain_stress_apply, A, B, g,
      real_inner_self_eq_norm_sq, neg_smul, sub_eq_add_neg]
  have hA := hg.hasFDerivAt.inner ℝ hg.hasFDerivAt
  have hB := (hg.hasFDerivAt.inner ℝ hY.hasFDerivAt).neg
  have hA₁ : DifferentiableAt ℝ A q := hA.differentiableAt
  have hB₁ : DifferentiableAt ℝ B q := hB.differentiableAt
  have hS₁ : DifferentiableAt ℝ (fun y => A y • Y y) q := hA₁.smul hY
  have hS₂ : DifferentiableAt ℝ (fun y => B y • g y) q := hB₁.smul hg
  have hAdd : sphereDivergence (fun y => A y • Y y + B y • g y) q =
      sphereDivergence (fun y => A y • Y y) q + sphereDivergence (fun y => B y • g y) q :=
    sphereDivergence_add hS₁ hS₂
  rw [hAction, hAdd, sphereDivergence_smul hY hA₁ hYt, sphereDivergence_smul hg hB₁ hgt]
  have hDivg : sphereDivergence g q = 0 :=
    (sphereDivergence_sphereProjectedGradient_of_radial hq hf₂ hE).trans hH
  have hAA : fderiv ℝ A q (Y q) =
      ⟪g q, fderiv ℝ g q (Y q)⟫_ℝ + ⟪fderiv ℝ g q (Y q), g q⟫_ℝ :=
    congrArg (fun L : LocalAmbient n →L[ℝ] ℝ => L (Y q)) hA.fderiv
  have hBB : fderiv ℝ B q (g q) =
      -(⟪g q, fderiv ℝ Y q (g q)⟫_ℝ + ⟪fderiv ℝ g q (g q), Y q⟫_ℝ) :=
    congrArg (fun L : LocalAmbient n →L[ℝ] ℝ => L (g q)) hB.fderiv
  have hSym : ⟪fderiv ℝ g q (Y q), g q⟫_ℝ = ⟪fderiv ℝ g q (g q), Y q⟫_ℝ := by
    rw [show ⟪fderiv ℝ g q (Y q), g q⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) q (Y q) (g q) - fderiv ℝ f q q * ⟪Y q, g q⟫_ℝ from
      inner_fderiv_sphereProjectedGradient hf₂ ((real_inner_comm _ _).trans hgt),
      show ⟪fderiv ℝ g q (g q), Y q⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) q (g q) (Y q) - fderiv ℝ f q q * ⟪g q, Y q⟫_ℝ from
      inner_fderiv_sphereProjectedGradient hf₂ ((real_inner_comm _ _).trans hYt),
      hf₂.isSymmSndFDerivAt (by simp) (Y q) (g q), real_inner_comm (Y q) (g q)]
  have hHess : ⟪fderiv ℝ g q (g q), Y q⟫_ℝ = roundHessian f q (g q) (Y q) :=
    inner_fderiv_sphereProjectedGradient hf₂ ((real_inner_comm _ _).trans hYt)
  change A q * sphereDivergence Y q + fderiv ℝ A q (Y q) +
    (B q * sphereDivergence g q + fderiv ℝ B q (g q)) =
      roundHessian f q (g q) (Y q) + ‖g q‖^2 * sphereDivergence Y q -
        ⟪g q, fderiv ℝ Y q (g q)⟫_ℝ
  rw [hAA, hBB, hDivg, mul_zero, zero_add, real_inner_comm (fderiv ℝ g q (Y q)) (g q),
    hSym, hHess]
  dsimp only [A]
  rw [real_inner_self_eq_norm_sq]
  ring

end YauGap.Spectral
