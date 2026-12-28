module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] {μ : Measure X} [IsFiniteMeasure μ]

/-- The mean value in a patch, with the measure presumed restricted to that patch. -/
def projectorMean (μ : Measure X) (P : X → F) : F :=
  (μ.real univ)⁻¹ • ∫ x, P x ∂μ

/-- The integral of the squared projector error on a patch. -/
def projectorVariance (μ : Measure X) (P : X → F) : ℝ :=
  ∫ x, ‖P x - projectorMean μ P‖ ^ 2 ∂μ

/-- The integral of a squared distance to a fixed vector. -/
theorem integral_sq_dist_center {P : X → F} (hP : Integrable P μ)
    (hP₂ : Integrable (fun x ↦ ‖P x‖ ^ 2) μ) (z : F) :
    (∫ x, ‖P x - z‖ ^ 2 ∂μ) =
      (∫ x, ‖P x‖ ^ 2 ∂μ) - 2 * ⟪(∫ x, P x ∂μ), z⟫_ℝ + μ.real univ * ‖z‖ ^ 2 := by
  have hi : Integrable (fun x ↦ ⟪P x, z⟫_ℝ) μ := by
    simpa only [innerSL_apply_apply, real_inner_comm z] using (innerSL ℝ z).integrable_comp hP
  have hint : (∫ x, ⟪P x, z⟫_ℝ ∂μ) = ⟪(∫ x, P x ∂μ), z⟫_ℝ := by
    simpa only [innerSL_apply_apply, real_inner_comm z] using (innerSL ℝ z).integral_comp_comm hP
  have hd : Integrable (fun x ↦ ‖P x‖ ^ 2 - 2 * ⟪P x, z⟫_ℝ) μ :=
    hP₂.sub (hi.const_mul _)
  simp only [norm_sub_sq_real]
  rw [integral_add hd (integrable_const _),
    integral_sub hP₂ (hi.const_mul _), integral_const_mul, hint, integral_const, smul_eq_mul]

/-- Exact variance identity used for each doubled ball in Lemma 5.2. -/
theorem projector_pair_identity {P : X → F} (hP : Integrable P μ)
    (hP₂ : Integrable (fun x ↦ ‖P x‖ ^ 2) μ) (hm : 0 < μ.real univ) :
    2 * (μ.real univ * projectorVariance μ P) =
      ∫ x, (∫ y, ‖P x - P y‖ ^ 2 ∂μ) ∂μ := by
  let m := μ.real univ
  let I := ∫ x, P x ∂μ
  let Q := ∫ x, ‖P x‖ ^ 2 ∂μ
  have hm₀ : m ≠ 0 := hm.ne'
  have hvar : projectorVariance μ P = Q - ‖I‖ ^ 2 / m := by
    unfold projectorVariance projectorMean
    rw [integral_sq_dist_center hP hP₂]
    change Q - 2 * ⟪I, m⁻¹ • I⟫_ℝ + m * ‖m⁻¹ • I‖ ^ 2 = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hm.le)]
    field_simp [hm₀]
    ring
  have hinner (x : X) : (∫ y, ‖P x - P y‖ ^ 2 ∂μ) =
      Q - 2 * ⟪I, P x⟫_ℝ + m * ‖P x‖ ^ 2 := by
    simpa only [norm_sub_rev] using integral_sq_dist_center hP hP₂ (P x)
  have hi : Integrable (fun x ↦ ⟪I, P x⟫_ℝ) μ := (innerSL ℝ I).integrable_comp hP
  have hint : (∫ x, ⟪I, P x⟫_ℝ ∂μ) = ‖I‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (innerSL ℝ I).integral_comp_comm hP
  simp_rw [hinner]
  have hd : Integrable (fun x ↦ Q - 2 * ⟪I, P x⟫_ℝ) μ :=
    (integrable_const Q).sub (hi.const_mul _)
  rw [hvar, integral_add hd (hP₂.const_mul _),
    integral_sub (integrable_const Q) (hi.const_mul _), integral_const_mul, hint,
    integral_const, smul_eq_mul, integral_const_mul]
  change 2 * (m * (Q - ‖I‖ ^ 2 / m)) = m * Q - 2 * ‖I‖ ^ 2 + m * Q
  field_simp [hm₀]
  ring

omit [CompleteSpace F] in
theorem norm_projectorMean_le {P : X → F} (hP : Integrable P μ) (hm : 0 < μ.real univ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖P x‖ ≤ K) : ‖projectorMean μ P‖ ≤ K := by
  have h : ‖∫ x, P x ∂μ‖ ≤ μ.real univ * K := by
    refine (norm_integral_le_integral_norm P).trans ?_
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_ae hP.norm (integrable_const K) hK
  rw [projectorMean, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hm.le, ← div_eq_inv_mul]
  exact (div_le_iff₀ hm).mpr (h.trans_eq (mul_comm _ _))

omit [CompleteSpace F] in
/-- A bounded projector with a large variance requires a definite patch mass. -/
theorem projectorVariance_le {P : X → F} (hP : Integrable P μ) (hm : 0 < μ.real univ)
    {K : ℝ} (hPi : ∀ᵐ x ∂μ, ‖P x‖ ≤ K) :
    projectorVariance μ P ≤ (4 * K ^ 2) * μ.real univ := by
  have hmK := norm_projectorMean_le hP hm hPi
  rw [projectorVariance]
  calc
    _ ≤ ∫ _ : X, 4 * K ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const _) ?_
      filter_upwards [hPi] with x hx
      have hpoint : ‖P x - projectorMean μ P‖ ≤ 2 * K := by
        linarith [norm_sub_le (P x) (projectorMean μ P)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hpoint 2
      nlinarith only [hsq]
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- The pair integral charged to each discarded ball in Lemma 5.2. -/
theorem projector_bad_patch_pair_cost {P : X → F} (hP : Integrable P μ)
    (hP₂ : Integrable (fun x ↦ ‖P x‖ ^ 2) μ) (hm : 0 < μ.real univ)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hPi : ∀ᵐ x ∂μ, ‖P x‖ ≤ K) (hbad : δ ≤ projectorVariance μ P) :
    δ / (4 * K ^ 2) ≤ μ.real univ ∧
      δ ^ 2 / (2 * K ^ 2) ≤ ∫ x, (∫ y, ‖P x - P y‖ ^ 2 ∂μ) ∂μ := by
  have hm' : δ / (4 * K ^ 2) ≤ μ.real univ :=
    (div_le_iff₀ (by positivity)).mpr
      ((hbad.trans (projectorVariance_le hP hm hPi)).trans_eq (mul_comm _ _))
  constructor
  · exact hm'
  · rw [← projector_pair_identity hP hP₂ hm]
    calc
      _ = 2 * ((δ / (4 * K ^ 2)) * δ) := by field_simp; norm_num
      _ ≤ 2 * (μ.real univ * projectorVariance μ P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hm' hbad hδ.le hm.le) (by norm_num)

end

end YauGap.Rotation
