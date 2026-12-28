module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace YauGap.Spectral

private theorem bessel_trace_gamma_beta_density {a b t u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (htu : t < u) :
    gammaPDF a 1 t * gammaPDF b 1 (u - t) =
      gammaPDF (a + b) 1 u * ENNReal.ofReal u⁻¹ * betaPDF a b (t / u) := by
  have hu := ht.trans htu
  have htu' := sub_pos.mpr htu
  have hq : 0 < t / u := div_pos ht hu
  have hq₁ : t / u < 1 := (div_lt_one hu).mpr htu
  have hΓa := Real.Gamma_pos_of_pos ha
  have hΓb := Real.Gamma_pos_of_pos hb
  have hΓab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have hDiff : 1 - t / u = (u - t) / u := by rw [sub_div, div_self hu.ne']
  have hPow : u^(a+b-1) = u * (u^(a-1) * u^(b-1)) := by
    calc
      _ = u^((1 : ℝ) + ((a - 1) + (b - 1))) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hu, Real.rpow_add hu, Real.rpow_one]
  have hExp : Real.exp (-t) * Real.exp (-(u - t)) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gammaPDF_of_nonneg ht.le, gammaPDF_of_nonneg htu'.le, gammaPDF_of_nonneg hu.le,
    betaPDF_of_pos_lt_one hq hq₁]
  simp only [one_mul, Real.one_rpow, one_div_mul_eq_div] at *
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hDiff, Real.div_rpow ht.le hu.le, Real.div_rpow htu'.le hu.le, hPow, beta, ← hExp]
  field_simp [hΓa.ne', hΓb.ne', hΓab.ne', hu.ne', (Real.rpow_pos_of_pos hu (a - 1)).ne',
    (Real.rpow_pos_of_pos hu (b - 1)).ne']

private theorem bessel_trace_scaled_beta_integral {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫⁻ t in Ioo (0 : ℝ) u, betaPDF a b (t / u)) = ENNReal.ofReal u := by
  have hImage : (fun t : ℝ => u * t) '' Ioo (0 : ℝ) 1 = Ioo 0 u := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_pos hu hx.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hu⟩
    · intro ht
      refine ⟨t / u, ⟨div_pos ht.1 hu, (div_lt_one hu).mpr ht.2⟩, ?_⟩
      field_simp [hu.ne']
  rw [← hImage, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => u) measurableSet_Ioo
    (fun t _ => by simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul u).hasDerivWithinAt)
    (fun x hx y hy h => mul_left_cancel₀ hu.ne' h)]
  simp only [abs_of_pos hu, mul_div_cancel_left₀ _ hu.ne']
  have hBetaM : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [lintegral_const_mul _ hBetaM]
  have hZero : (∫⁻ t in (Ioo (0 : ℝ) 1)ᶜ, betaPDF a b t) = 0 := by
    apply setLIntegral_eq_zero
    intro t ht
    by_cases ht₀ : t ≤ 0
    · exact betaPDF_eq_zero_of_nonpos ht₀
    · exact betaPDF_eq_zero_of_one_le (le_of_not_gt (fun ht₁ => ht ⟨lt_of_not_ge ht₀, ht₁⟩))
  have hOne := lintegral_betaPDF_eq_one ha hb
  rw [← lintegral_add_compl _ measurableSet_Ioo, hZero, add_zero] at hOne
  rw [hOne, mul_one]

/-- The two independent gamma time densities with common rate one
convolve to the gamma density with the sum of the shape parameters. -/
theorem bessel_trace_gamma_convolution_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun u => ∫⁻ t, gammaPDF a 1 t * gammaPDF b 1 (u - t)) =ᵐ[(volume : Measure ℝ)]
      gammaPDF (a + b) 1 := by
  have hNo (u : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ u := by simp [ae_iff]
  filter_upwards [hNo 0] with u hu
  by_cases hPos : 0 < u
  · have hFix : (fun t => gammaPDF a 1 t * gammaPDF b 1 (u - t)) =ᵐ[(volume : Measure ℝ)]
        (Ioo 0 u).indicator (fun t => gammaPDF a 1 t * gammaPDF b 1 (u - t)) := by
      filter_upwards [hNo 0, hNo u] with t ht htu
      by_cases h : t ∈ Ioo 0 u
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        by_cases ht' : t < 0
        · rw [gammaPDF_of_neg ht', zero_mul]
        · have ht₀ : 0 < t := lt_of_le_of_ne (le_of_not_gt ht') (Ne.symm ht)
          have ht₁ : u < t := lt_of_le_of_ne (le_of_not_gt (fun h' => h ⟨ht₀, h'⟩)) (Ne.symm htu)
          rw [gammaPDF_of_neg (sub_neg.mpr ht₁), mul_zero]
    rw [lintegral_congr_ae hFix, lintegral_indicator measurableSet_Ioo]
    have hBetaM : Measurable (fun t => betaPDF a b (t / u)) :=
      (measurable_betaPDFReal a b).ennreal_ofReal.comp (measurable_id.div_const _)
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ ht =>
      bessel_trace_gamma_beta_density ha hb ht.1 ht.2), lintegral_const_mul _ hBetaM,
      bessel_trace_scaled_beta_integral ha hb hPos, mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le), inv_mul_cancel₀ hPos.ne', ENNReal.ofReal_one, mul_one]
  · have hNeg : u < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hu
    rw [gammaPDF_of_neg hNeg]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ fun t => by
      change gammaPDF a 1 t * gammaPDF b 1 (u - t) = 0
      by_cases ht : t < 0
      · rw [gammaPDF_of_neg ht, zero_mul]
      · have hSub : u - t < 0 := sub_neg.mpr (hNeg.trans_le (le_of_not_gt ht))
        rw [gammaPDF_of_neg hSub, mul_zero]

/-- Tonelli and the measure-preserving sum shear transfer a function of
two positive gamma times to the normalized single gamma time. -/
theorem bessel_trace_gamma_time_mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (x + y) * gammaPDF a 1 x * gammaPDF b 1 y) =
      ∫⁻ u, f u * gammaPDF (a + b) 1 u := by
  let F (p : ℝ × ℝ) := f p.2 * gammaPDF a 1 p.1 * gammaPDF b 1 (p.2 - p.1)
  let S (p : ℝ × ℝ) := (p.1, p.1 + p.2)
  have hFm : Measurable F := ((hf.comp measurable_snd).mul
    ((measurable_gammaPDFReal a 1).ennreal_ofReal.comp measurable_fst)).mul
      ((measurable_gammaPDFReal b 1).ennreal_ofReal.comp (measurable_snd.sub measurable_fst))
  have hS : MeasurePreserving S ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
    measurePreserving_prod_add volume volume
  calc
    _ = ∫⁻ p, F (S p) ∂(volume : Measure ℝ).prod volume := by
      have hFS : Measurable (fun p => F (S p)) := hFm.comp hS.measurable
      rw [lintegral_prod _ hFS.aemeasurable]
      apply lintegral_congr fun x => lintegral_congr fun y => ?_
      simp only [F, S, add_sub_cancel_left]
    _ = ∫⁻ p, F p ∂(volume : Measure ℝ).prod volume := hS.lintegral_comp hFm
    _ = ∫⁻ u, f u * (∫⁻ t, gammaPDF a 1 t * gammaPDF b 1 (u - t)) := by
      rw [lintegral_prod_symm _ hFm.aemeasurable]
      apply lintegral_congr
      intro u
      have hG : Measurable (fun t => gammaPDF a 1 t * gammaPDF b 1 (u - t)) :=
        (measurable_gammaPDFReal a 1).ennreal_ofReal.mul
          ((measurable_gammaPDFReal b 1).ennreal_ofReal.comp (measurable_const.sub measurable_id))
      rw [← lintegral_const_mul _ hG]
      exact lintegral_congr fun t => by dsimp [F]; rw [mul_assoc]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [bessel_trace_gamma_convolution_density ha hb] with u hu
      rw [hu]

end YauGap.Spectral
