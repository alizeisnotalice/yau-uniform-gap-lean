module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace YauGap.Spectral

private theorem integrable_bounded_with_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : X → ℝ≥0∞) (φ : X → ℝ)
    (hρ : Measurable ρ) (hφ : Measurable φ) {A B : ℝ} (hA : 0 ≤ A)
    (hρB : ∀ᵐ x ∂μ, ρ x ≤ ENNReal.ofReal A) (hφB : ∀ᵐ x ∂μ, |φ x| ≤ B) :
    Integrable φ (μ.withDensity ρ) := by
  have hFin : ∀ᵐ x ∂μ, ρ x < ∞ :=
    hρB.mono (fun _ hx => hx.trans_lt ENNReal.ofReal_lt_top)
  apply (integrable_withDensity_iff hρ hFin).mpr
  refine (integrable_const (B * A)).mono' (hφ.mul hρ.ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [hρB, hφB] with x hx hy
  have hd : (ρ x).toReal ≤ A := by
    rw [← ENNReal.toReal_ofReal hA]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul hy hd ENNReal.toReal_nonneg ((abs_nonneg _).trans hy)

/-- Test the positive radial measure inequality against the actual inverse
sine factor on a half-open interval. This obtains the real integral flux
from measure domination, with no continuity assumption on either radial
cumulative mass. -/
theorem normal_chain_interval_flux_of_radial_measure_order
    (ν ξ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2)
    (hOrder :
      (volume.restrict (Ico a b)).withDensity
        (fun s => ENNReal.ofReal ((n : ℝ) * Real.cos s * ν.real (Iio s))) ≤
      (ν.restrict (Ico a b)).withDensity (fun s => ENNReal.ofReal (Real.sin s)) +
        (volume.restrict (Ico a b)).withDensity
          (fun s => ENNReal.ofReal (Real.sin s * ξ.real (Iio s)))) :
    (∫ s in a..b,
      (((n : ℝ) * Real.cos s / Real.sin s) * ν.real (Iio s) - ξ.real (Iio s)) /
        (Real.sin s)^n) ≤ (∫ s in Ico a b, 1 / (Real.sin s)^n ∂ν) := by
  let I := Ico a b
  let L := volume.restrict I
  let N := ν.restrict I
  let F (s : ℝ) := ν.real (Iio s)
  let G (s : ℝ) := ξ.real (Iio s)
  let b0 (s : ℝ) := ENNReal.ofReal ((n : ℝ) * Real.cos s * F s)
  let b1 (s : ℝ) := ENNReal.ofReal (Real.sin s)
  let b2 (s : ℝ) := ENNReal.ofReal (Real.sin s * G s)
  let φ (s : ℝ) := 1 / (Real.sin s)^(n + 1)
  have hF : Monotone F := fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  have hG : Monotone G := fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  have hφ : Measurable φ :=
    measurable_const.div ((Real.continuous_sin.measurable).pow_const _)
  have hb0 : Measurable b0 :=
    ((measurable_const.mul Real.continuous_cos.measurable).mul hF.measurable).ennreal_ofReal
  have hb1 : Measurable b1 := Real.continuous_sin.measurable.ennreal_ofReal
  have hb2 : Measurable b2 := (Real.continuous_sin.measurable.mul hG.measurable).ennreal_ofReal
  let : IsFiniteMeasure L := ⟨by simp [L, I, Real.volume_Ico]⟩
  have hsin (s : ℝ) (hs : s ∈ I) : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hs.1) (by linarith [hs.2, hb, Real.pi_pos])
  have hcos (s : ℝ) (hs : s ∈ I) : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha, hs.1, Real.pi_pos], hs.2.le.trans hb⟩
  have hφBound (s : ℝ) (hs : s ∈ I) :
      |φ s| ≤ 1 / (2 / Real.pi * a)^(n + 1) := by
    have hc : 0 < 2 / Real.pi * a := mul_pos (div_pos (by norm_num) Real.pi_pos) ha
    have hsin' : 2 / Real.pi * a ≤ Real.sin s :=
      (mul_le_mul_of_nonneg_left hs.1 (by positivity)).trans
        (Real.mul_le_sin (ha.le.trans hs.1) (hs.2.le.trans hb))
    change |1 / (Real.sin s)^(n + 1)| ≤ _
    rw [abs_of_nonneg (one_div_nonneg.mpr (pow_nonneg (hsin s hs).le _))]
    exact one_div_le_one_div_of_le (pow_pos hc _) (pow_le_pow_left₀ hc.le hsin' _)
  have hB₁ : ∀ᵐ s ∂N, b1 s ≤ ENNReal.ofReal 1 :=
    ae_of_all _ (fun _ => ENNReal.ofReal_le_ofReal (Real.sin_le_one _))
  have hB₂ : ∀ᵐ s ∂L, b2 s ≤ ENNReal.ofReal (ξ.real univ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with s hs
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 1 * G s := mul_le_mul_of_nonneg_right (Real.sin_le_one _) measureReal_nonneg
      _ ≤ _ := by simpa only [one_mul] using
        (measureReal_mono (μ := ξ) (subset_univ (Iio s)))
  have hInt1 : Integrable φ (N.withDensity b1) :=
    integrable_bounded_with_density N b1 φ hb1 hφ zero_le_one hB₁ <|
      (ae_restrict_mem (μ := ν) measurableSet_Ico).mono hφBound
  have hInt2 : Integrable φ (L.withDensity b2) :=
    integrable_bounded_with_density L b2 φ hb2 hφ measureReal_nonneg hB₂ <|
      (ae_restrict_mem (μ := volume) measurableSet_Ico).mono hφBound
  have hφ₀ : ∀ s ∈ I, 0 ≤ φ s := fun s hs =>
    one_div_nonneg.mpr (pow_nonneg (hsin s hs).le _)
  have hAE₁ : 0 ≤ᵐ[N.withDensity b1] φ :=
    (withDensity_absolutelyContinuous N b1).ae_le
      ((ae_restrict_mem (μ := ν) measurableSet_Ico).mono hφ₀)
  have hAE₂ : 0 ≤ᵐ[L.withDensity b2] φ :=
    (withDensity_absolutelyContinuous L b2).ae_le
      ((ae_restrict_mem (μ := volume) measurableSet_Ico).mono hφ₀)
  have hLE : L.withDensity b0 ≤ N.withDensity b1 + L.withDensity b2 := hOrder
  have hMon := integral_mono_measure hLE (ae_add_measure_iff.2 ⟨hAE₁, hAE₂⟩) (hInt1.add_measure hInt2)
  have hFin0 : ∀ᵐ s ∂L, b0 s < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hFin1 : ∀ᵐ s ∂N, b1 s < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hFin2 : ∀ᵐ s ∂L, b2 s < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  let P (s : ℝ) := ((n : ℝ) * Real.cos s / Real.sin s) * F s / (Real.sin s)^n
  let Q (s : ℝ) := G s / (Real.sin s)^n
  let W (s : ℝ) := 1 / (Real.sin s)^n
  have hEq0 (s : ℝ) (hs : s ∈ I) : φ s * (b0 s).toReal = P s := by
    dsimp [φ, b0, P]
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (hcos s hs)) measureReal_nonneg),
      pow_succ]
    field_simp [(hsin s hs).ne']
    rfl
  have hEq1 (s : ℝ) (hs : s ∈ I) : φ s * (b1 s).toReal = W s := by
    dsimp [φ, b1, W]
    rw [ENNReal.toReal_ofReal (hsin s hs).le, pow_succ]
    field_simp [(hsin s hs).ne']
  have hEq2 (s : ℝ) (hs : s ∈ I) : φ s * (b2 s).toReal = Q s := by
    dsimp [φ, b2, Q]
    rw [ENNReal.toReal_ofReal (mul_nonneg (hsin s hs).le measureReal_nonneg), pow_succ]
    field_simp [(hsin s hs).ne']
    rfl
  have he0 : (fun s => φ s * (b0 s).toReal) =ᵐ[L] P :=
    (ae_restrict_mem (μ := volume) measurableSet_Ico).mono hEq0
  have he1 : (fun s => φ s * (b1 s).toReal) =ᵐ[N] W :=
    (ae_restrict_mem (μ := ν) measurableSet_Ico).mono hEq1
  have he2 : (fun s => φ s * (b2 s).toReal) =ᵐ[L] Q :=
    (ae_restrict_mem (μ := volume) measurableSet_Ico).mono hEq2
  have hIP : Integrable P L := ((integrable_withDensity_iff hb0 hFin0).mp
    ((hInt1.add_measure hInt2).mono_measure hLE)).congr he0
  have hIQ : Integrable Q L := ((integrable_withDensity_iff hb2 hFin2).mp hInt2).congr he2
  rw [integral_add_measure hInt1 hInt2,
    integral_withDensity_eq_integral_toReal_smul hb0 hFin0,
    integral_withDensity_eq_integral_toReal_smul hb1 hFin1,
    integral_withDensity_eq_integral_toReal_smul hb2 hFin2] at hMon
  simp_rw [smul_eq_mul, mul_comm _ (φ _)] at hMon
  rw [integral_congr_ae he0, integral_congr_ae he1, integral_congr_ae he2] at hMon
  have hSub : (∫ s, P s - Q s ∂L) ≤ ∫ s, W s ∂N := by
    rw [integral_sub hIP hIQ]
    linarith
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  change (∫ s, ((n : ℝ) * Real.cos s / Real.sin s * F s - G s) / (Real.sin s)^n ∂L) ≤
    ∫ s, W s ∂N
  simp_rw [sub_div] 
  exact hSub

end YauGap.Spectral
