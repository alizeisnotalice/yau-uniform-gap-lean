module

public import YauGap.Hodge.WholeSphereStokes
public import YauGap.Hodge.Zonal
public import YauGap.Geometry.ReillyHessianRigidity

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem integrableOn_unitSphere_of_continuousAt {f : LocalAmbient n → ℝ}
    (hf : ∀ q ∈ sphere 0 1, ContinuousAt f q) :
    IntegrableOn f (sphere (0 : LocalAmbient n) 1) μHE[n + 1] := by
  have hC : ContinuousOn f (sphere 0 1) := fun q hq => (hf q hq).continuousWithinAt
  exact hC.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet
    Subset.rfl measure_unitSphere_ne_top

/-- Round integration by parts for a field smooth off the origin and tangent on
the sphere, with an ambient smooth scalar test. -/
theorem integrationByParts_roundField
    {W : LocalAmbient n → LocalAmbient n} {f : LocalAmbient n → ℝ}
    (hW : ∀ q ≠ 0, ContDiffAt ℝ ∞ W q)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) (hf : ContDiff ℝ ∞ f) :
    (∫ q in sphere 0 1, ⟪roundGradient f q, W q⟫_ℝ ∂μHE[n + 1]) =
      -(∫ q in sphere 0 1, f q * sphereDivergence W q ∂μHE[n + 1]) := by
  let S := sphere (0 : LocalAmbient n) 1
  let Z := fun q => f q • W q
  have hZ : ∀ q ≠ 0, ContDiffAt ℝ ∞ Z q := fun q hq => hf.contDiffAt.smul (hW q hq)
  have hZt q (hq : ‖q‖ = 1) : ⟪q, Z q⟫_ℝ = 0 := by simp [Z, real_inner_smul_right, hTan q hq]
  have hQ (q : LocalAmbient n) (hq : q ∈ S) : ‖q‖ = 1 := by
    simpa only [S, mem_sphere, dist_zero_right] using hq
  have hN (q : LocalAmbient n) (hq : q ∈ S) : q ≠ 0 := by
    intro hq0
    have h1 := hQ q hq
    simp [hq0] at h1
  have hEq : EqOn (sphereDivergence Z)
      (fun q => f q * sphereDivergence W q + ⟪roundGradient f q, W q⟫_ℝ) S := by
    intro q hq
    have hV := hTan q (hQ q hq)
    change sphereDivergence (fun y => f y • W y) q = _
    rw [sphereDivergence_smul ((hW q (hN q hq)).differentiableAt (by simp))
      (hf.differentiable (by simp) q) ((real_inner_comm q (W q)).trans hV)]
    change f q * sphereDivergence W q + fderiv ℝ f q (W q) =
      f q * sphereDivergence W q + ⟪roundGradient f q, W q⟫_ℝ
    rw [inner_roundGradient_of_tangent f hV]
  have hI₁ : IntegrableOn (fun q => f q * sphereDivergence W q) S μHE[n + 1] :=
    integrableOn_unitSphere_of_continuousAt fun q hq => hf.continuous.continuousAt.mul
      (continuousAt_sphereDivergence_of_contDiffAt ((hW q (hN q hq)).of_le (by simp)))
  have hI₂ : IntegrableOn (fun q => ⟪roundGradient f q, W q⟫_ℝ) S μHE[n + 1] :=
    integrableOn_unitSphere_of_continuousAt fun q hq =>
      ((contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).continuousAt).inner
        (hW q (hN q hq)).continuousAt
  have h := integral_sphereDivergence_eq_zero_of_punctured hZ hZt
  have h' : (∫ q in S, f q * sphereDivergence W q + ⟪roundGradient f q, W q⟫_ℝ ∂μHE[n + 1]) = 0 :=
    (setIntegral_congr_fun isClosed_sphere.measurableSet hEq).symm.trans h
  rw [integral_add hI₁ hI₂] at h'
  linarith

/-- The projected gradient and the radial tangent extension of a smooth function's
ambient gradient have the same spherical divergence. -/
theorem sphereDivergence_radialGradient {f : LocalAmbient n → ℝ}
    (hf : ContDiff ℝ ∞ f) {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    sphereDivergence (radialTangentField (gradient f)) q = roundLaplacian f q := by
  let W := radialTangentField (gradient f)
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hW : DifferentiableAt ℝ W q :=
    (contDiffAt_radialTangentField hq0
      (contDiffAt_sphereGradient_of_contDiffAt hf.contDiffAt)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (roundGradient f) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hEq : ∀ᶠ y in 𝓝 q, ‖y‖ = 1 → W y - roundGradient f y = 0 := by
    apply Eventually.of_forall
    intro y hy
    change radialTangentField (gradient f) y - roundGradient f y = 0
    rw [radialTangentField, radialRetraction_eq_self_of_norm_eq_one hy, roundGradient, sub_self]
  have h := sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    (show DifferentiableAt ℝ (fun y => W y - roundGradient f y) q from hW.sub hG) hEq
  rw [sphereDivergence_sub hW hG] at h
  exact sub_eq_zero.mp h

end

end YauGap.Hodge
