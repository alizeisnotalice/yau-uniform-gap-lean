module

public import YauGap.Spectral.MovingTrace
public import YauGap.Spectral.NormalChainStieltjes
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace YauGap.Spectral

private theorem bessel_density_finite {μ : Measure ℝ} [IsFiniteMeasure μ]
    (d : ℝ → ℝ) (C : ℝ) (h : ∀ᵐ t ∂μ, d t ≤ C) :
    IsFiniteMeasure (μ.withDensity fun t => ENNReal.ofReal (d t)) := by
  apply isFiniteMeasure_withDensity
  have hBound := lintegral_mono_ae (h.mono fun _ ht => ENNReal.ofReal_le_ofReal ht)
  rw [lintegral_const] at hBound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hBound

/-- The positive radial measure inequality can be tested by the
exponentially weighted inverse sine on each half-open interval where
the relative divergence budget holds. -/
theorem bessel_trace_exponential_radial_flux (ν ξ : Measure ℝ)
    [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2)
    (hGood : ∀ t ∈ Ico a b, radialCumulative ξ t ≤ A * radialCumulative ν t)
    (hOrder :
      (volume.restrict (Ico a b)).withDensity
        (fun t => ENNReal.ofReal ((n : ℝ) * Real.cos t * radialCumulative ν t)) ≤
      (ν.restrict (Ico a b)).withDensity (fun t => ENNReal.ofReal (Real.sin t)) +
        (volume.restrict (Ico a b)).withDensity
          (fun t => ENNReal.ofReal (Real.sin t * radialCumulative ξ t))) :
    (∫ t in a..b, (Real.exp (A * t) / (Real.sin t)^n) *
      ((n : ℝ) * Real.cos t / Real.sin t - A) * radialCumulative ν t) ≤
      ∫ t in Ico a b, Real.exp (A * t) / (Real.sin t)^n ∂ν := by
  let I := Ico a b
  let L := volume.restrict I
  let N := ν.restrict I
  let F := radialCumulative ν
  let G := radialCumulative ξ
  let w (t : ℝ) := Real.exp (A * t) / (Real.sin t)^n
  let φ (t : ℝ) := w t / Real.sin t
  let d0 (t : ℝ) := (n : ℝ) * Real.cos t * F t
  let d1 := Real.sin
  let d2 (t : ℝ) := Real.sin t * G t
  let μ0 := L.withDensity fun t => ENNReal.ofReal (d0 t)
  let μ1 := N.withDensity fun t => ENNReal.ofReal (d1 t)
  let μ2 := L.withDensity fun t => ENNReal.ofReal (d2 t)
  let : IsFiniteMeasure L := ⟨by simp [L, I, Real.volume_Ico]⟩
  have hSin (t : ℝ) (ht : t ∈ Icc a b) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2, hb, Real.pi_pos])
  have hCos (t : ℝ) (ht : t ∈ I) : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha, ht.1, Real.pi_pos], ht.2.le.trans hb⟩
  have hWCont : ContinuousOn w (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
      (Real.continuous_sin.pow n).continuousOn (fun t ht => pow_ne_zero _ (hSin t ht).ne')
  have hφCont : ContinuousOn φ (Icc a b) :=
    hWCont.div Real.continuous_sin.continuousOn (fun t ht => (hSin t ht).ne')
  obtain ⟨B, hB⟩ := ((isCompact_Icc.image_of_continuousOn hφCont).image continuous_abs).bddAbove
  obtain ⟨M, hM⟩ := ((isCompact_Icc.image_of_continuousOn hWCont).image continuous_abs).bddAbove
  have hφB (t : ℝ) (ht : t ∈ I) : |φ t| ≤ B :=
    hB ⟨φ t, ⟨t, Ico_subset_Icc_self ht, rfl⟩, rfl⟩
  have hWB (t : ℝ) (ht : t ∈ I) : |w t| ≤ M :=
    hM ⟨w t, ⟨t, Ico_subset_Icc_self ht, rfl⟩, rfl⟩
  have hφ₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ φ t := by
    have hh := (hSin t (Ico_subset_Icc_self ht)).le
    exact div_nonneg (div_nonneg (Real.exp_nonneg _) (pow_nonneg hh _)) hh
  have hW₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ w t :=
    div_nonneg (Real.exp_nonneg _) (pow_nonneg (hSin t (Ico_subset_Icc_self ht)).le _)
  have hwM : Measurable w := ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id))).div (Real.continuous_sin.measurable.pow_const _)
  have hφM : Measurable φ := hwM.div Real.continuous_sin.measurable
  have hFM : Measurable F := (radial_cumulative_mono ν).measurable
  have hGM : Measurable G := (radial_cumulative_mono ξ).measurable
  have hm0 : Measurable d0 := (measurable_const.mul Real.continuous_cos.measurable).mul hFM
  have hm1 : Measurable d1 := Real.continuous_sin.measurable
  have hm2 : Measurable d2 := Real.continuous_sin.measurable.mul hGM
  have hFG (ν' : Measure ℝ) [IsFiniteMeasure ν'] (t : ℝ) :
      radialCumulative ν' t ≤ ν'.real univ := measureReal_mono (subset_univ _)
  have hF₀ (t : ℝ) : 0 ≤ F t := measureReal_nonneg
  have hG₀ (t : ℝ) : 0 ≤ G t := measureReal_nonneg
  have hDB (t : ℝ) : d2 t ≤ ξ.real univ :=
    (mul_le_mul_of_nonneg_right (Real.sin_le_one t) measureReal_nonneg).trans
      (by simpa only [one_mul, radialCumulative] using hFG ξ t)
  let : IsFiniteMeasure μ1 := bessel_density_finite d1 1 (ae_of_all N Real.sin_le_one)
  let : IsFiniteMeasure μ2 := bessel_density_finite d2 _ (ae_of_all L hDB)
  have hAL := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico a b) measurableSet_Ico
  have hAN := ae_restrict_mem (μ := ν) (s := Ico a b) measurableSet_Ico
  have hAbs1 : μ1 ≪ N := withDensity_absolutelyContinuous _ _
  have hAbs2 : μ2 ≪ L := withDensity_absolutelyContinuous _ _
  have hInt1 : Integrable φ μ1 := (integrable_const B).mono' hφM.aestronglyMeasurable
    (hAbs1.ae_le (hAN.mono fun t ht => by simpa only [Real.norm_eq_abs] using hφB t ht))
  have hInt2 : Integrable φ μ2 := (integrable_const B).mono' hφM.aestronglyMeasurable
    (hAbs2.ae_le (hAL.mono fun t ht => by simpa only [Real.norm_eq_abs] using hφB t ht))
  have hPos : 0 ≤ᵐ[μ1 + μ2] φ := ae_add_measure_iff.mpr
    ⟨hAbs1.ae_le (hAN.mono hφ₀), hAbs2.ae_le (hAL.mono hφ₀)⟩
  have hInt0 : Integrable φ μ0 := (hInt1.add_measure hInt2).mono_measure hOrder
  have hMon := integral_mono_measure hOrder hPos (hInt1.add_measure hInt2)
  let P (t : ℝ) := w t * ((n : ℝ) * Real.cos t / Real.sin t) * F t
  let Q (t : ℝ) := w t * G t
  let Q' (t : ℝ) := w t * (A * F t)
  have hVal0 : (fun t => (ENNReal.ofReal (d0 t)).toReal * φ t) =ᵐ[L] P := by
    filter_upwards [hAL] with t ht
    dsimp [d0, P, φ]
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hCos t ht))
      (hF₀ t))]
    ring
  have hVal1 : (fun t => (ENNReal.ofReal (d1 t)).toReal * φ t) =ᵐ[N] w := by
    filter_upwards [hAN] with t ht
    dsimp [d1, φ]
    have hh := hSin t (Ico_subset_Icc_self ht)
    rw [ENNReal.toReal_ofReal hh.le]
    field_simp [hh.ne']
  have hVal2 : (fun t => (ENNReal.ofReal (d2 t)).toReal * φ t) =ᵐ[L] Q := by
    filter_upwards [hAL] with t ht
    dsimp [d2, Q, φ]
    have hh := hSin t (Ico_subset_Icc_self ht)
    rw [ENNReal.toReal_ofReal (mul_nonneg hh.le (hG₀ t))]
    field_simp [hh.ne']
  have hP : Integrable P L := ((integrable_withDensity_iff hm0.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hInt0).congr (by simpa only [mul_comm] using hVal0)
  have hQ : Integrable Q L := ((integrable_withDensity_iff hm2.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hInt2).congr (by simpa only [mul_comm] using hVal2)
  have hQ' : Integrable Q' L := by
    refine (integrable_const (M * (A * ν.real univ))).mono'
      (hwM.mul (measurable_const.mul hFM)).aestronglyMeasurable ?_
    filter_upwards [hAL] with t ht
    change ‖w t * (A * F t)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hA (hF₀ t))]
    exact mul_le_mul (hWB t ht) (mul_le_mul_of_nonneg_left (hFG ν t) hA)
      (mul_nonneg hA (hF₀ t)) ((abs_nonneg _).trans (hWB t ht))
  have hQQ' := integral_mono_ae hQ hQ' (hAL.mono fun t ht =>
    mul_le_mul_of_nonneg_left (hGood t ht) (hW₀ t ht))
  change (∫ t, φ t ∂μ0) ≤ ∫ t, φ t ∂(μ1 + μ2) at hMon
  rw [integral_add_measure hInt1 hInt2] at hMon
  dsimp only [μ0, μ1, μ2] at hMon
  rw [integral_withDensity_eq_integral_toReal_smul hm0.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm2.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hMon
  simp only [smul_eq_mul] at hMon
  rw [integral_congr_ae hVal0, integral_congr_ae hVal1, integral_congr_ae hVal2] at hMon
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
  change (∫ t, w t * ((n : ℝ) * Real.cos t / Real.sin t - A) * F t ∂L) ≤ ∫ t, w t ∂N
  have hPoint (t : ℝ) : w t * ((n : ℝ) * Real.cos t / Real.sin t - A) * F t = P t - Q' t := by
    dsimp [P, Q']
    ring
  simp_rw [hPoint]
  rw [integral_sub hP hQ']
  linarith only [hMon, hQQ']

end YauGap.Spectral
