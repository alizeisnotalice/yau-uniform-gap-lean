module

public import YauGap.Rotation.ProjectorMollification
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- The chart convolution is a probability average of translations when the
kernel is even, nonnegative, and probability normalized. -/
theorem projectorLocalConvolution_eq_averageTranslations {φ : E → ℝ} (hφm : Measurable φ)
    (hφ₀ : ∀ z, 0 ≤ φ z) (hEven : ∀ z, φ (-z) = φ z)
    (hφs : Function.support φ ⊆ closedBall 0 1)
    {r : ℝ} (hr : 0 < r) (Y : E → W) (x : E) :
    projectorLocalConvolution φ r Y x =
      projectorAverageTranslations (volume.withDensity (ENNReal.ofReal ∘ φ)) r Y x := by
  let d := Module.finrank ℝ E
  let P (z : E) := φ (r⁻¹ • z) • Y (x + z)
  let Q (z : E) := φ z • Y (x + r • z)
  have hψ (z : E) (hz : z ∉ closedBall x r) : φ (r⁻¹ • (x - z)) = 0 := by
    by_contra hn
    have hb := mem_closedBall.mp (hφs (show r⁻¹ • (x - z) ∈ Function.support φ from hn))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_eq_div] at hb
    apply hz
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact (div_le_iff₀ hr).mp hb |>.trans_eq (one_mul r)
  have hfull : projectorLocalConvolution φ r Y x =
      ∫ z, ((r ^ d)⁻¹ * φ (r⁻¹ • (x - z))) • Y z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hψ z hz, mul_zero, zero_smul]
  have hshift : (∫ z, (r ^ d)⁻¹ • P (z - x)) = ∫ z, (r ^ d)⁻¹ • P z := by
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure E) (-x)).integral_comp'
        (f := MeasurableEquiv.addRight (-x)) (fun a ↦ (r ^ d)⁻¹ • P a)
  have hScale : (∫ z, P z) = r ^ d • ∫ z, Q z := by
    have he (z : E) : P z = Q (r⁻¹ • z) := by
      change φ (r⁻¹ • z) • Y (x + z) = φ (r⁻¹ • z) • Y (x + r • (r⁻¹ • z))
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simp_rw [he]
    exact Measure.integral_comp_inv_smul_of_nonneg volume Q hr.le
  have hDensity : projectorAverageTranslations (volume.withDensity (ENNReal.ofReal ∘ φ)) r Y x =
      ∫ z, Q z := by
    unfold projectorAverageTranslations
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hφm)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have he (z : E) : ((ENNReal.ofReal ∘ φ) z).toReal = φ z :=
      ENNReal.toReal_ofReal (hφ₀ z)
    simp only [he, Q]
  rw [hfull, hDensity]
  calc
    _ = ∫ z, (r ^ d)⁻¹ • P (z - x) := by
      apply integral_congr_ae
      filter_upwards [] with z
      have he : φ (r⁻¹ • (x - z)) = φ (r⁻¹ • (z - x)) := by
        rw [← neg_sub z x, smul_neg, hEven]
      change ((r ^ d)⁻¹ * φ (r⁻¹ • (x - z))) • Y z =
        (r ^ d)⁻¹ • (φ (r⁻¹ • (z - x)) • Y (x + (z - x)))
      have hz : x + (z - x) = z := by abel
      rw [he, hz, smul_smul]
    _ = ∫ z, (r ^ d)⁻¹ • P z := hshift
    _ = (r ^ d)⁻¹ • (r ^ d • ∫ z, Q z) := by rw [integral_smul, hScale]
    _ = _ := by rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

/-- The actual smooth Euclidean mollifier used for the projector patch budget
also satisfies the sharp-order approximation estimate for the discarded part. -/
theorem projector_normedBump_mollification_error_sq {r : ℝ} (hr : 0 < r)
    {Y : E → W} (hY : ContDiff ℝ 1 Y) (hY₂ : MemLp Y 2 volume)
    (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    (∫ x, ‖projectorLocalConvolution ((projectorSmoothingBump E).normed volume) r Y x - Y x‖ ^ 2) ≤
      r ^ 2 * ∫ x, ‖fderiv ℝ Y x‖ ^ 2 := by
  let b := projectorSmoothingBump E
  let φ := b.normed volume
  let m : Measure E := volume.withDensity (ENNReal.ofReal ∘ φ)
  have hm : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (φ x)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal b.integrable_normed
      (Filter.Eventually.of_forall b.nonneg_normed), b.integral_normed, ENNReal.ofReal_one]⟩
  have hSupp : Function.support φ ⊆ closedBall 0 1 := by
    rw [b.support_normed_eq]
    exact ball_subset_closedBall
  have hmem : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1 := by
    rw [ae_iff]
    change volume.withDensity (ENNReal.ofReal ∘ φ) (closedBall (0 : E) 1)ᶜ = 0
    rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz' : φ z = 0 := Function.notMem_support.mp fun hn ↦ hz (hSupp hn)
    simp only [Function.comp_apply, hz', ENNReal.ofReal_zero, Pi.zero_apply]
  have he (x : E) : projectorLocalConvolution ((projectorSmoothingBump E).normed volume) r Y x =
      projectorAverageTranslations m r Y x :=
    projectorLocalConvolution_eq_averageTranslations b.continuous_normed.measurable
      b.nonneg_normed b.normed_neg hSupp hr Y x
  simp_rw [he]
  exact projector_mollification_error_sq hmem hr.le hY hY₂ hDY

end

end YauGap.Rotation
