module

public import YauGap.Hodge.Gradient
public import YauGap.Hodge.BochnerIntegral
public import YauGap.Hodge.Green

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem radialTangentField_sub (V W : LocalAmbient n → LocalAmbient n) :
    radialTangentField (fun q => V q - W q) =
      fun q => radialTangentField V q - radialTangentField W q := by
  funext q
  let r := radialRetraction q
  have h (v : LocalAmbient n) : roundProjection r v = sphereTangentProjection r v := by
    rw [roundProjection, sphereTangentProjection_apply, real_inner_comm r v]
  change roundProjection r (V r - W r) = roundProjection r (V r) - roundProjection r (W r)
  simp only [h, map_sub]

theorem covariantDerivative_sub {V W : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : q ≠ 0) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    covariantDerivative (fun y => V y - W y) q =
      covariantDerivative V q - covariantDerivative W q := by
  have hVr := (contDiffAt_radialTangentField hq (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  have hWr := (contDiffAt_radialTangentField hq (hW.contDiffAt : ContDiffAt ℝ ∞ W _)).differentiableAt (by simp)
  have h := (hVr.hasFDerivAt.sub hWr.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => radialTangentField V y - radialTangentField W y) q = _ at h
  rw [covariantDerivative, radialTangentField_sub, h]
  apply ContinuousLinearMap.ext
  intro w
  let P := sphereTangentProjection q
  change P (fderiv ℝ (radialTangentField V) q w - fderiv ℝ (radialTangentField W) q w) =
    P (fderiv ℝ (radialTangentField V) q w) - P (fderiv ℝ (radialTangentField W) q w)
  exact map_sub P _ _

theorem divergence_radialTangentField_sub {V W : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : q ≠ 0) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    sphereDivergence (radialTangentField (fun y => V y - W y)) q =
      sphereDivergence (radialTangentField V) q - sphereDivergence (radialTangentField W) q := by
  rw [radialTangentField_sub]
  apply sphereDivergence_sub
  · exact (contDiffAt_radialTangentField hq (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  · exact (contDiffAt_radialTangentField hq (hW.contDiffAt : ContDiffAt ℝ ∞ W _)).differentiableAt (by simp)

theorem exteriorEnergy_gradient {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) (hq : ‖q‖ = 1) :
    exteriorEnergy (gradient f) q = 0 := by
  unfold exteriorEnergy alternatingNormSquared
  simp only [covariantDerivative_gradient_symm hf hq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, mul_zero]

/-- Subtracting a smooth gradient preserves the exterior-derivative energy, since
its covariant derivative is symmetric. -/
theorem exteriorEnergy_sub_gradient {V : LocalAmbient n → LocalAmbient n}
    {f : LocalAmbient n → ℝ} (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    exteriorEnergy (fun y => V y - gradient f y) q = exteriorEnergy V q := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hG : ContDiff ℝ ∞ (gradient f) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_sphereGradient_of_contDiffAt hf.contDiffAt
  unfold exteriorEnergy alternatingNormSquared
  rw [covariantDerivative_sub hq0 hV hG]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a := coordinateVector i
  let b := coordinateVector j
  let C := covariantDerivative V q
  let D := covariantDerivative (gradient f) q
  change (⟪a, C b - D b⟫_ℝ - ⟪b, C a - D a⟫_ℝ) ^ 2 =
    (⟪a, C b⟫_ℝ - ⟪b, C a⟫_ℝ) ^ 2
  have hs : ⟪a, D b⟫_ℝ = ⟪b, D a⟫_ℝ :=
    covariantDerivative_gradient_symm (hf.contDiffAt.of_le (by simp)) hq a b
  rw [inner_sub_right, inner_sub_right, hs]
  ring

/-- Subtracting the potential gradient changes the divergence by its round
Laplacian. -/
theorem divergence_radialTangentField_sub_gradient {V : LocalAmbient n → LocalAmbient n}
    {f : LocalAmbient n → ℝ} (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    sphereDivergence (radialTangentField (fun y => V y - gradient f y)) q =
      sphereDivergence (radialTangentField V) q - roundLaplacian f q := by
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hG : ContDiff ℝ ∞ (gradient f) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_sphereGradient_of_contDiffAt hf.contDiffAt
  rw [divergence_radialTangentField_sub hq0 hV hG, sphereDivergence_radialGradient hf hq]

end

end YauGap.Hodge
