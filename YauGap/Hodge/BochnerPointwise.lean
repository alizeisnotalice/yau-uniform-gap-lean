module

public import YauGap.Hodge.AmbientDivergence

@[expose] public section

open scoped ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- Divergence field for the integral Bochner identity of one-forms. -/
def hodgeBochnerField (W : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    LocalAmbient n :=
  ambientDivergence W q • W q - fderiv ℝ W q (W q) - ‖W q‖ ^ 2 • q

theorem contDiffAt_hodgeBochnerField {W : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hW : ContDiffAt ℝ ∞ W q) : ContDiffAt ℝ ∞ (hodgeBochnerField W) q := by
  have hD := hW.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hDiv : ContDiffAt ℝ ∞ (ambientDivergence W) q :=
    (traceCLM n).contDiff.contDiffAt.comp q hD
  have hN : ContDiffAt ℝ ∞ (fun y => ‖W y‖ ^ 2) q := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact hW.inner ℝ hW
  exact ((hDiv.smul hW).sub (hD.clm_apply hW)).sub (hN.smul contDiffAt_id)

theorem inner_hodgeBochnerField_position {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hV : DifferentiableAt ℝ (radialTangentField V) q) :
    ⟪q, hodgeBochnerField (radialTangentField V) q⟫_ℝ = 0 := by
  have hqq : ⟪q, q⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq, hq]
  rw [hodgeBochnerField, inner_sub_right, inner_sub_right, real_inner_smul_right,
    inner_radialTangentField_position V, mul_zero, inner_fderiv_radialTangentField V hV,
    real_inner_smul_right, hqq, real_inner_self_eq_norm_sq,
    mul_one, zero_sub, neg_neg, sub_self]

/-- Pointwise divergence identity for a zero-homogeneous tangent extension of a
round one-form's metric dual. Integrating it gives the Ricci term with coefficient n. -/
theorem sphereDivergence_hodgeBochnerField {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hV : ContDiffAt ℝ 2 (radialTangentField V) q) :
    let W := radialTangentField V
    sphereDivergence (hodgeBochnerField W) q =
      (sphereDivergence W q) ^ 2 -
        traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ W q)) -
        (n : ℝ) * ‖W q‖ ^ 2 := by
  dsimp only
  let W := radialTangentField V
  let g := ambientDivergence W
  let A := fun y => g y • W y
  let B := fun y => fderiv ℝ W y (W y)
  let M := fun y => ‖W y‖ ^ 2
  have hW : DifferentiableAt ℝ W q := hV.differentiableAt (by simp)
  have hD := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hg : DifferentiableAt ℝ g q :=
    (traceCLM n).differentiableAt.comp q hD
  have hA : DifferentiableAt ℝ A q := hg.smul hW
  have hB : DifferentiableAt ℝ B q := hD.clm_apply hW
  have hM : DifferentiableAt ℝ M q := by
    simp_rw [M, ← real_inner_self_eq_norm_sq]
    exact hW.inner ℝ hW
  have hAE : fderiv ℝ A q q = -A q := by
    have hRad := second_radialTangentField_self V hV
    have hTrace : fderiv ℝ g q q = -g q := by
      change fderiv ℝ (ambientDivergence W) q q = _
      rw [fderiv_ambientDivergence hV]
      have hDneg : fderiv ℝ (fderiv ℝ W) q q = -fderiv ℝ W q := by
        apply ContinuousLinearMap.ext
        intro w
        exact hRad w
      rw [hDneg, map_neg]
      rfl
    have h := (hg.hasFDerivAt.smul hW.hasFDerivAt).fderiv
    change fderiv ℝ A q = _ at h
    rw [h]
    change g q • fderiv ℝ W q q + fderiv ℝ g q q • W q = -(g q • W q)
    rw [fderiv_radialTangentField_self, smul_zero, zero_add, hTrace, neg_smul]
  have hBE : fderiv ℝ B q q = -B q := by
    have h := (hD.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv
    change fderiv ℝ B q = _ at h
    rw [h]
    change fderiv ℝ W q (fderiv ℝ W q q) + fderiv ℝ (fderiv ℝ W) q q (W q) = _
    rw [fderiv_radialTangentField_self, map_zero, zero_add, second_radialTangentField_self V hV]
  have hAR : ⟪fderiv ℝ A q q, q⟫_ℝ = 0 := by
    rw [hAE, inner_neg_left]
    change -⟪g q • W q, q⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_comm q (W q), inner_radialTangentField_position V, mul_zero, neg_zero]
  have hBR : ⟪fderiv ℝ B q q, q⟫_ℝ = ‖W q‖ ^ 2 := by
    rw [hBE, inner_neg_left]
    change -⟪fderiv ℝ W q (W q), q⟫_ℝ = _
    rw [real_inner_comm q (fderiv ℝ W q (W q)), inner_fderiv_radialTangentField V hW,
      neg_neg, real_inner_self_eq_norm_sq]
  have hDivA : ambientDivergence A q = g q * g q + fderiv ℝ g q (W q) :=
    ambientDivergence_smul hW hg
  have hDivB : ambientDivergence B q =
      traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ W q)) + fderiv ℝ g q (W q) :=
    ambientDivergence_convective hV
  have hDivW : sphereDivergence W q = g q := by
    rw [sphereDivergence_eq_ambient_sub, fderiv_radialTangentField_self, inner_zero_left, sub_zero]
  change sphereDivergence (fun y => A y - B y - M y • y) q =
    sphereDivergence W q ^ 2 - traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ W q)) -
      (n : ℝ) * ‖W q‖ ^ 2
  have hAB : DifferentiableAt ℝ (fun y => A y - B y) q := hA.sub hB
  have hMQ : DifferentiableAt ℝ (fun y => M y • y) q := hM.smul differentiableAt_id
  rw [sphereDivergence_sub hAB hMQ,
    sphereDivergence_sub hA hB, sphereDivergence_eq_ambient_sub (V := A),
    sphereDivergence_eq_ambient_sub (V := B), hAR, hBR, hDivA, hDivB,
    sphereDivergence_radial hM hq, hDivW]
  change g q * g q + fderiv ℝ g q (W q) - 0 -
      (traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ W q)) + fderiv ℝ g q (W q) - ‖W q‖ ^ 2) -
      ((n + 1 : ℕ) : ℝ) * ‖W q‖ ^ 2 = _
  push_cast
  ring

end

end YauGap.Hodge
