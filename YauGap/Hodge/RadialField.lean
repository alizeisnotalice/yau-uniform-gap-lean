module

public import YauGap.Geometry.ReillyRadialNormalization
public import YauGap.Geometry.ReillySphereField

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- Extend a spherical tangent field constantly on positive radial rays.
An initial ambient field is first projected onto the round tangent plane. -/
def radialTangentField (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : LocalAmbient n :=
  roundProjection (radialRetraction q) (V (radialRetraction q))

theorem norm_radialRetraction {q : LocalAmbient n} (hq : q ≠ 0) :
    ‖radialRetraction q‖ = 1 := by
  have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [radialRetraction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
    inv_mul_cancel₀ hnorm.ne']

theorem inner_radialTangentField_position (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) : ⟪q, radialTangentField V q⟫_ℝ = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hq' : q = ‖q‖ • radialRetraction q := by
    rw [radialRetraction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]
  have hU := norm_radialRetraction hq
  let r := radialRetraction q
  change ⟪q, roundProjection r (V r)⟫_ℝ = 0
  nth_rw 1 [hq']
  rw [real_inner_smul_left]
  have hI : ⟪r, roundProjection r (V r)⟫_ℝ = 0 := by
    rw [roundProjection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖r‖ = 1 from hU, one_pow, mul_one, real_inner_comm r (V r), sub_self]
  rw [hI, mul_zero]

theorem radialTangentField_eq (V : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} (hq : ‖q‖ = 1) (hV : ⟪q, V q⟫_ℝ = 0) :
    radialTangentField V q = V q := by
  rw [radialTangentField, radialRetraction_eq_self_of_norm_eq_one hq, roundProjection,
    real_inner_comm q (V q), hV, zero_smul, sub_zero]

theorem contDiffAt_radialTangentField {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} {k : ℕ∞ω} (hq : q ≠ 0)
    (hV : ContDiffAt ℝ k V (radialRetraction q)) :
    ContDiffAt ℝ k (radialTangentField V) q := by
  have hR : ContDiffAt ℝ k radialRetraction q := contDiffAt_radialRetraction hq
  have hF := hV.comp q hR
  exact hF.sub ((hF.inner ℝ hR).smul hR)

private theorem fderiv_radialField_self (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) : fderiv ℝ (V ∘ radialRetraction) q q = 0 := by
  by_cases hD : DifferentiableAt ℝ (V ∘ radialRetraction) q
  · let w := fderiv ℝ (V ∘ radialRetraction) q q
    have h := fderiv_radialExtension_self ((innerSL ℝ w) ∘ V) q
    change fderiv ℝ ((innerSL ℝ w) ∘ (V ∘ radialRetraction)) q q = 0 at h
    rw [((innerSL ℝ w).hasFDerivAt.comp q hD.hasFDerivAt).fderiv] at h
    change ⟪w, w⟫_ℝ = 0 at h
    exact inner_self_eq_zero.mp h
  · rw [fderiv_zero_of_not_differentiableAt hD]
    rfl

theorem fderiv_radialTangentField_self (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) : fderiv ℝ (radialTangentField V) q q = 0 :=
  fderiv_radialField_self (fun y => roundProjection y (V y)) q

/-- Differentiating tangency identifies the radial component of the ambient derivative. -/
theorem inner_fderiv_radialTangentField (V : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} (hD : DifferentiableAt ℝ (radialTangentField V) q)
    (w : LocalAmbient n) :
    ⟪q, fderiv ℝ (radialTangentField V) q w⟫_ℝ = -⟪w, radialTangentField V q⟫_ℝ := by
  let W := radialTangentField V
  have h := (hasFDerivAt_id q).inner ℝ hD.hasFDerivAt
  have he : (fun y => ⟪y, W y⟫_ℝ) = fun _ => 0 :=
    funext (inner_radialTangentField_position V)
  have hEq := h.fderiv
  change fderiv ℝ (fun y => ⟪y, W y⟫_ℝ) q = _ at hEq
  rw [he, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).fderiv] at hEq
  have hz := DFunLike.congr_fun hEq w
  change 0 = ⟪q, fderiv ℝ W q w⟫_ℝ + ⟪w, W q⟫_ℝ at hz
  linarith

/-- Differentiating the radial Euler equation expresses the radial second derivative
in terms of the first derivative. -/
theorem second_radialTangentField_self (V : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} (hD : ContDiffAt ℝ 2 (radialTangentField V) q)
    (w : LocalAmbient n) :
    fderiv ℝ (fderiv ℝ (radialTangentField V)) q q w = -fderiv ℝ (radialTangentField V) q w := by
  let W := radialTangentField V
  have hDW := (hD.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have h := hDW.hasFDerivAt.clm_apply (hasFDerivAt_id q)
  have he : (fun y => fderiv ℝ W y y) = fun _ => 0 :=
    funext (fderiv_radialTangentField_self V)
  have hEq := h.fderiv
  change fderiv ℝ (fun y => fderiv ℝ W y y) q = _ at hEq
  rw [he, (hasFDerivAt_const (𝕜 := ℝ) (0 : LocalAmbient n) q).fderiv] at hEq
  have hz := DFunLike.congr_fun hEq w
  change 0 = fderiv ℝ W q w + fderiv ℝ (fderiv ℝ W) q w q at hz
  rw [hD.isSymmSndFDerivAt (by simp) w q] at hz
  calc
    fderiv ℝ (fderiv ℝ W) q q w =
        (fderiv ℝ W q w + fderiv ℝ (fderiv ℝ W) q q w) - fderiv ℝ W q w := by abel
    _ = -fderiv ℝ W q w := by rw [← hz, zero_sub]

end

end YauGap.Hodge
