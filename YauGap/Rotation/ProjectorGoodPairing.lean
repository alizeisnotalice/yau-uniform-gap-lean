module

public import YauGap.Rotation.ProjectorBudget
public import YauGap.Rotation.ProjectorDuality
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Cauchy–Schwarz for one actual projector-replacement pairing. The variance is
the L² energy of the scalar projector entry error. -/
theorem projector_replacement_integral_le {μ : Measure X} {V Y : X → W} {e : X → ℝ}
    {S : ℝ} (_hS : 0 ≤ S) (hV : MemLp V 2 μ) (he : MemLp e 2 μ)
    (hY : AEStronglyMeasurable Y μ) (hBound : ∀ᵐ x ∂μ, ‖Y x‖ ^ 2 ≤ S) :
    |∫ x, e x * ⟪V x, Y x⟫_ℝ ∂μ| ≤
      √(∫ x, ‖V x‖ ^ 2 ∂μ) * √(S * ∫ x, ‖e x‖ ^ 2 ∂μ) := by
  let Z (x : X) := e x • Y x
  have hZbd : ∀ᵐ x ∂μ, ‖Z x‖ ^ 2 ≤ S * ‖e x‖ ^ 2 := by
    filter_upwards [hBound] with x hx
    change ‖e x • Y x‖ ^ 2 ≤ S * ‖e x‖ ^ 2
    rw [norm_smul, mul_pow, mul_comm S]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hEi : Integrable (fun x ↦ ‖e x‖ ^ 2) μ := he.integrable_norm_pow (by decide)
  have hZmeas : AEStronglyMeasurable Z μ := he.aestronglyMeasurable.smul hY
  have hZ : MemLp Z 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hZmeas).2
    refine (hEi.const_mul S).mono' (hZmeas.norm.pow 2) ?_
    filter_upwards [hZbd] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx
  have hProd : Integrable (fun x ↦ ‖V x‖ * ‖Z x‖) μ :=
    hV.norm.integrable_mul hZ.norm
  have hpair : |∫ x, e x * ⟪V x, Y x⟫_ℝ ∂μ| ≤ ∫ x, ‖V x‖ * ‖Z x‖ ∂μ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hProd
    filter_upwards [] with x
    simpa only [Z, real_inner_smul_right, Real.norm_eq_abs] using abs_real_inner_le_norm (V x) (Z x)
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hIE : (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤ S * ∫ x, ‖e x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hZ.integrable_norm_pow (by decide)) (hEi.const_mul _) hZbd
  have hCS := integral_mul_norm_le_Lp_mul_Lq (f := V) (g := Z) h₂
    (by simpa only [ENNReal.ofReal_ofNat] using hV)
    (by simpa only [ENNReal.ofReal_ofNat] using hZ)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  simp only [Real.rpow_two] at hCS
  exact (hpair.trans hCS).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hIE) (Real.sqrt_nonneg _))

variable {ι : Type*} {β : ι → Type*}

/-- Actual integral pairings on the good patches. Their sum of squares over the
radii is bounded by the trace energy times the variance threshold and σ. -/
theorem projector_goodPatch_pairing_budget (n : ℕ) (I : Finset ι) (patches : ∀ i, Finset (β i))
    (ν : ∀ i, β i → Measure X) (V Y : ∀ i, β i → X → W) (e : ∀ i, β i → X → ℝ)
    (r : ι → ℝ) (supSq : ∀ i, β i → ℝ) {η σ C E : ℝ}
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hr : ∀ i ∈ I, 0 < r i)
    (hV : ∀ i ∈ I, ∀ B ∈ patches i, MemLp (V i B) 2 (ν i B))
    (he : ∀ i ∈ I, ∀ B ∈ patches i, MemLp (e i B) 2 (ν i B))
    (hY : ∀ i ∈ I, ∀ B ∈ patches i, AEStronglyMeasurable (Y i B) (ν i B))
    (hS : ∀ i ∈ I, ∀ B ∈ patches i, 0 ≤ supSq i B)
    (hYb : ∀ i ∈ I, ∀ B ∈ patches i, ∀ᵐ x ∂ν i B, ‖Y i B x‖ ^ 2 ≤ supSq i B)
    (hVariance : ∀ i ∈ I, ∀ B ∈ patches i,
      (∫ x, ‖e i B x‖ ^ 2 ∂ν i B) ≤ η * (σ / r i) * r i ^ n)
    (hSupSum : ∀ i ∈ I, r i ^ (n + 1) * ∑ B ∈ patches i, supSq i B ≤ C * r i ^ 2)
    (hVsum : ∑ i ∈ I, ∑ B ∈ patches i, (∫ x, ‖V i B x‖ ^ 2 ∂ν i B) ≤ E) :
    ∑ i ∈ I, (∑ B ∈ patches i, ∫ x, e i B x * ⟪V i B x, Y i B x⟫_ℝ ∂ν i B) ^ 2 ≤
      E * (C * η * σ) := by
  let f (i : ι) (B : β i) := √(∫ x, ‖V i B x‖ ^ 2 ∂ν i B)
  let g (i : ι) (B : β i) := √(supSq i B * ∫ x, ‖e i B x‖ ^ 2 ∂ν i B)
  let Q (i : ι) (B : β i) := ∫ x, e i B x * ⟪V i B x, Y i B x⟫_ℝ ∂ν i B
  have hf (i : ι) (B : β i) : f i B ^ 2 = ∫ x, ‖V i B x‖ ^ 2 ∂ν i B :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hg (i : ι) (hi : i ∈ I) (B : β i) (hB : B ∈ patches i) :
      g i B ^ 2 = supSq i B * ∫ x, ‖e i B x‖ ^ 2 ∂ν i B :=
    Real.sq_sqrt (mul_nonneg (hS i hi B hB) (integral_nonneg fun _ ↦ sq_nonneg _))
  apply sum_sq_projector_replacement I patches f g Q (by positivity)
  · intro i hi B hB
    exact projector_replacement_integral_le (hS i hi B hB) (hV i hi B hB) (he i hi B hB)
      (hY i hi B hB) (hYb i hi B hB)
  · simpa only [hf] using hVsum
  · intro i hi
    have h := projector_replacement_factor (patches i) n hη hσ (hr i hi) (hS i hi)
      (hVariance i hi) (hSupSum i hi)
    refine (Finset.sum_le_sum fun B hB ↦ ?_).trans h
    rw [hg i hi B hB]
    exact (mul_comm _ _).le

end

end YauGap.Rotation
