module

public import YauGap.Rotation.ProjectorTraceUnitBall

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [Nontrivial E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] in
theorem continuous_unitBall_average_uncurry {f : E → ℝ} (hf : Continuous f) :
    Continuous (fun p : E × ℝ ↦ projectorAverageTranslations (projectorUnitBallProbability E) p.2 f p.1) := by
  let m := projectorUnitBallProbability E
  let H (p : E × ℝ) (z : E) := f (p.1 + p.2 • z)
  have hC : Continuous (Function.uncurry H) :=
    hf.comp ((continuous_fst.comp continuous_fst).add
      ((continuous_snd.comp continuous_fst).smul continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := m) hC
    (isCompact_closedBall (0 : E) 1)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_projectorUnitBallProbability (E := E))] at h
  exact h

/-- The Euclidean upper-growth trace estimate at scale r. The two terms have
weights κ/r and κr. The radial parameter a is squared before averaging, so the
factor a² cancels the inverse radius in the small-ball trace estimate. -/
theorem projector_euclidean_trace_scale (n : ℕ) (hd : Module.finrank ℝ E = n + 1)
    {μ : Measure E} [SFinite μ] {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hGrowth : ∀ s : ℝ, 0 < s → s ≤ r → ∀ z,
      μ (closedBall z s) ≤ ENNReal.ofReal (κ * s ^ n))
    {Y : E → W} (hY : ContDiff ℝ 1 Y) (hY₂ : MemLp Y 2 volume)
    (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    let v := (volume (closedBall (0 : E) 1)).toReal
    (∫⁻ y, ENNReal.ofReal (‖Y y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * κ / (v * r)) * (∫⁻ z, ENNReal.ofReal (‖Y z‖ ^ 2)) +
      ENNReal.ofReal (8 * κ * r / v) * ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ Y z‖ ^ 2) := by
  let m := projectorUnitBallProbability E
  let v := (volume (closedBall (0 : E) 1)).toReal
  let A := fderiv ℝ Y
  let J := ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2)
  let mI : Measure ℝ := volume.restrict (Ioc 0 1)
  have hmI : IsProbabilityMeasure mI := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]⟩
  let Z (y : E) := projectorAverageTranslations m r (fun x ↦ ‖Y x‖) y
  let H (y : E) (a : ℝ) := projectorAverageTranslations m (a ^ 2 * r) (fun x ↦ ‖A x‖) y
  let B (y : E) := ∫ a, a * H y a ∂mI
  have hv : 0 < v := projector_unitBall_volume_pos E
  have hZ₀ (y : E) : 0 ≤ Z y := integral_nonneg fun _ ↦ norm_nonneg _
  have hH₀ (y : E) (a : ℝ) : 0 ≤ H y a := integral_nonneg fun _ ↦ norm_nonneg _
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  have hB₀ (y : E) : 0 ≤ B y := integral_nonneg_of_ae (ha.mono fun a ha ↦
    mul_nonneg ha.1.le (hH₀ y a))
  have hAc : Continuous A := hY.continuous_fderiv (by decide)
  have hZc : Continuous Z :=
    (continuous_unitBall_average_uncurry hY.continuous.norm).comp (continuous_id.prodMk continuous_const)
  have hHc : Continuous (Function.uncurry H) :=
    (continuous_unitBall_average_uncurry hAc.norm).comp
      (continuous_fst.prodMk ((continuous_snd.pow 2).mul continuous_const))
  have hPoint (y : E) : ‖Y y‖ ^ 2 ≤ 2 * Z y ^ 2 + 8 * r ^ 2 * B y ^ 2 := by
    have hh := projector_trace_radial_pointwise (m := m) ae_mem_projectorUnitBallProbability hY y hr.le
    change ‖Y y‖ ≤ Z y + 2 * r * B y at hh
    have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith only [hh', sq_nonneg (Z y - 2 * r * B y)]
  have hBsq (y : E) : ENNReal.ofReal (B y ^ 2) ≤
      ∫⁻ a, ENNReal.ofReal ((a * H y a) ^ 2) ∂mI := by
    have hW : Continuous (fun a : ℝ ↦ a * H y a) :=
      continuous_id.mul (hHc.comp (continuous_const.prodMk continuous_id))
    have hW₂ : MemLp (fun a : ℝ ↦ a * H y a) 2 mI := by
      apply (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2
      exact (hW.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hI : Integrable (fun a : ℝ ↦ (a * H y a) ^ 2) mI :=
      (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).1 hW₂
    have heq : (∫ a, ‖a * H y a‖ ∂mI) = B y := by
      apply integral_congr_ae
      filter_upwards [ha] with a ha
      exact Real.norm_of_nonneg (mul_nonneg ha.1.le (hH₀ y a))
    have hW' := integral_norm_le_sqrt_measure_mul_sqrt_energy hW₂
    simp only [measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul, Real.norm_eq_abs, sq_abs] at hW'
    have hh : B y ≤ √(∫ a, (a * H y a) ^ 2 ∂mI) := heq ▸ hW'
    have hs := pow_le_pow_left₀ (hB₀ y) hh 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hs
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hs
  have hEta : ∀ᵐ a ∂mI,
      (∫⁻ y, ENNReal.ofReal ((a * H y a) ^ 2) ∂μ) ≤ ENNReal.ofReal (κ / (v * r)) * J := by
    filter_upwards [ha] with a ha
    have hR : 0 < a ^ 2 * r := mul_pos (sq_pos_of_pos ha.1) hr
    have hRr : a ^ 2 * r ≤ r := mul_le_of_le_one_left hr.le
      (by simpa only [one_pow] using pow_le_pow_left₀ ha.1.le ha.2 2)
    have hin := projector_probabilityBall_trace_energy n hd hR hκ (hGrowth _ hR hRr)
      hAc.norm hDY.norm
    have hGen : (∫⁻ y, ENNReal.ofReal (H y a ^ 2) ∂μ) ≤
        ENNReal.ofReal (κ / (v * (a ^ 2 * r))) * J := by
      simpa only [Real.norm_of_nonneg (hH₀ _ a), Real.norm_eq_abs, sq_abs, H, m, A, J, v] using hin
    simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' (le_refl _) hGen).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a)]
    have h : a ^ 2 * (κ / (v * (a ^ 2 * r))) = κ / (v * r) := by
      field_simp [ha.1.ne', hv.ne', hr.ne']
    rw [h]
  have hton : Measurable (Function.uncurry fun y a ↦ ENNReal.ofReal ((a * H y a) ^ 2)) :=
    ((continuous_snd.mul hHc).pow 2).measurable.ennreal_ofReal
  have hBsum : (∫⁻ y, ENNReal.ofReal (B y ^ 2) ∂μ) ≤ ENNReal.ofReal (κ / (v * r)) * J := by
    calc
      _ ≤ ∫⁻ y, ∫⁻ a, ENNReal.ofReal ((a * H y a) ^ 2) ∂mI ∂μ := lintegral_mono hBsq
      _ = ∫⁻ a, ∫⁻ y, ENNReal.ofReal ((a * H y a) ^ 2) ∂μ ∂mI :=
        lintegral_lintegral_swap hton.aemeasurable
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (κ / (v * r)) * J ∂mI := lintegral_mono_ae hEta
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hZsum : (∫⁻ y, ENNReal.ofReal (Z y ^ 2) ∂μ) ≤
      ENNReal.ofReal (κ / (v * r)) * ∫⁻ z, ENNReal.ofReal (‖Y z‖ ^ 2) := by
    have h := projector_probabilityBall_trace_energy n hd hr hκ (hGrowth r hr le_rfl)
      hY.continuous.norm hY₂.norm
    simpa only [Real.norm_of_nonneg (hZ₀ _), Real.norm_eq_abs, sq_abs, Z, m, v] using h
  dsimp only
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (Z y ^ 2) +
        ENNReal.ofReal (8 * r ^ 2) * ENNReal.ofReal (B y ^ 2) ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (‖Y y‖ ^ 2) ≤ ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (Z y ^ 2) +
        ENNReal.ofReal (8 * r ^ 2) * ENNReal.ofReal (B y ^ 2)
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hPoint y)
    _ = ENNReal.ofReal (2 : ℝ) * (∫⁻ y, ENNReal.ofReal (Z y ^ 2) ∂μ) +
        ENNReal.ofReal (8 * r ^ 2) * (∫⁻ y, ENNReal.ofReal (B y ^ 2) ∂μ) := by
      have hZm : Measurable (fun y : E ↦ ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (Z y ^ 2)) :=
        measurable_const.mul (hZc.pow 2).measurable.ennreal_ofReal
      rw [lintegral_add_left hZm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 : ℝ) * (ENNReal.ofReal (κ / (v * r)) *
         ∫⁻ z, ENNReal.ofReal (‖Y z‖ ^ 2)) +
        ENNReal.ofReal (8 * r ^ 2) * (ENNReal.ofReal (κ / (v * r)) * J) :=
      add_le_add (mul_le_mul' le_rfl hZsum) (mul_le_mul' le_rfl hBsum)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      have h₁ : 2 * (κ / (v * r)) = 2 * κ / (v * r) := by ring
      have h₂ : 8 * r ^ 2 * (κ / (v * r)) = 8 * κ * r / v := by field_simp
      rw [h₁, h₂]

end

end YauGap.Rotation
