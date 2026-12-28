module

public import YauGap.Sampling.VolumeLine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval

/-- The radial primitive in the chart segment estimate. -/
theorem lintegral_inverse_power_tail_le (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : 0 < u) :
    (∫⁻ t in Ioo u 1, ENNReal.ofReal ((t ^ (m + 1))⁻¹)) ≤
      ENNReal.ofReal (1 / ((m : ℝ) * u ^ m)) := by
  by_cases hu₁ : u < 1
  · let p : ℝ := -(m : ℝ) - 1
    let f (t : ℝ) := t ^ p
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hOn : IntegrableOn f (Ioc u 1) volume := by
      have hcont : ContinuousOn f (Icc u 1) :=
        continuousOn_id.rpow_const (fun t ht => Or.inl (hu.trans_le ht.1).ne')
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc u 1)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg (hu.le.trans ht.1.le) _
    have hfinite := (hasFiniteIntegral_iff_ofReal hnonneg).1 hOn.hasFiniteIntegral
    have hf (t : ℝ) (ht : t ∈ Ioc u 1) : (t ^ (m + 1))⁻¹ = f t := by
      dsimp [f, p]
      rw [show -(m : ℝ) - 1 = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (hu.le.trans ht.1.le), Real.rpow_natCast]
    have hval : (∫ t in Ioc u 1, f t) ≤ 1 / ((m : ℝ) * u ^ m) := by
      rw [← intervalIntegral.integral_of_le hu₁.le]
      have h₀ : (0 : ℝ) ∉ [[u, 1]] := by
        rw [uIcc_of_le hu₁.le]
        exact fun ht => hu.not_ge ht.1
      rw [show f = fun t : ℝ => t ^ p by rfl, integral_rpow (Or.inr ⟨by dsimp [p]; linarith, h₀⟩),
        show p + 1 = -(m : ℝ) by dsimp [p]; ring,
        Real.one_rpow, Real.rpow_neg hu.le, Real.rpow_natCast]
      calc
        (1 - (u ^ m)⁻¹) / -(m : ℝ) = ((u ^ m)⁻¹ - 1) / (m : ℝ) := by ring
        _ ≤ (u ^ m)⁻¹ / (m : ℝ) :=
          div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hm'.le
        _ = 1 / ((m : ℝ) * u ^ m) := by ring
    have hcast : (∫⁻ t in Ioc u 1, ENNReal.ofReal (f t)) ≤
        ENNReal.ofReal (1 / ((m : ℝ) * u ^ m)) := by
      apply (ENNReal.toReal_le_toReal hfinite.ne ENNReal.ofReal_ne_top).1
      rw [← integral_eq_lintegral_of_nonneg_ae hnonneg hOn.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by positivity)]
      exact hval
    calc
      (∫⁻ t in Ioo u 1, ENNReal.ofReal ((t ^ (m + 1))⁻¹)) ≤
          ∫⁻ t in Ioc u 1, ENNReal.ofReal ((t ^ (m + 1))⁻¹) :=
        lintegral_mono_set Ioo_subset_Ioc_self
      _ = ∫⁻ t in Ioc u 1, ENNReal.ofReal (f t) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [hf t ht]
      _ ≤ _ := hcast
  · rw [Ioo_eq_empty hu₁, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le

/-- The integrated segment weight yields the Euclidean Riesz kernel.
The Haar dilation and the positive radial primitive are both accounted
for in the factor `R^m / m`. -/
theorem lintegral_weighted_segments_le_riesz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (ν : Measure E) [Measure.IsAddHaarMeasure ν] [SFinite ν]
    {R : ℝ} (hR : 0 < R) (hm : 0 < Module.finrank ℝ E)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Ioo (0 : ℝ) 1, (∫⁻ x in ball (0 : E) R,
      ENNReal.ofReal ‖x‖ * f (t • x) ∂ν)) ≤
      ENNReal.ofReal (R ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        (∫⁻ v in ball (0 : E) R,
          ENNReal.ofReal ((‖v‖ ^ (Module.finrank ℝ E - 1))⁻¹) * f v ∂ν) := by
  classical
  let m := Module.finrank ℝ E
  let Q (t : ℝ) := ENNReal.ofReal ((t ^ (m + 1))⁻¹)
  let q (v : E) := ENNReal.ofReal ‖v‖ * f v
  let U : Set (ℝ × E) := {p | ‖p.2‖ < p.1 * R}
  let K (t : ℝ) (v : E) := U.indicator (fun p => Q p.1 * q p.2) (t, v)
  let J : Set ℝ := Ioo 0 1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hQ : Measurable Q := (measurable_id.pow_const _).inv.ennreal_ofReal
  have hq : Measurable q := continuous_norm.measurable.ennreal_ofReal.mul hf
  have hU : MeasurableSet U := measurableSet_lt
    (continuous_norm.measurable.comp measurable_snd) (measurable_fst.mul_const R)
  have hK : Measurable (Function.uncurry K) :=
    ((hQ.comp measurable_fst).mul (hq.comp measurable_snd)).indicator hU
  have hriesz : Measurable (fun v : E => ENNReal.ofReal ((‖v‖ ^ (m - 1))⁻¹) * f v) :=
    (continuous_norm.measurable.pow_const _).inv.ennreal_ofReal.mul hf
  have hinner (t : ℝ) (ht : t ∈ J) :
      (∫⁻ x in ball (0 : E) R, ENNReal.ofReal ‖x‖ * f (t • x) ∂ν) =
        ∫⁻ v, K t v ∂ν := by
    have hKt : K t = (ball (0 : E) (t * R)).indicator (fun v => Q t * q v) := by
      ext v
      simp only [K, U, indicator_apply, mem_ofPred_eq, mem_ball, dist_zero_right]
    rw [hKt, lintegral_indicator measurableSet_ball, lintegral_const_mul _ hq,
      setLIntegral_weighted_segment_dilation ν ht.1 f hf]
    dsimp [Q, q, m]
    rw [one_div]
  have hswap :
      (∫⁻ t in J, (∫⁻ x in ball (0 : E) R, ENNReal.ofReal ‖x‖ * f (t • x) ∂ν)) =
        ∫⁻ v, (∫⁻ t in J, K t v) ∂ν := by
    calc
      (∫⁻ t in J, (∫⁻ x in ball (0 : E) R, ENNReal.ofReal ‖x‖ * f (t • x) ∂ν)) =
          ∫⁻ t in J, (∫⁻ v, K t v ∂ν) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with t ht
        exact hinner t ht
      _ = _ := lintegral_lintegral_swap hK.aemeasurable
  rw [hswap, ← lintegral_const_mul _ hriesz, ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro v
  change (∫⁻ t in J, K t v) ≤ (ball (0 : E) R).indicator
    (fun v => ENNReal.ofReal (R ^ m / (m : ℝ)) * (ENNReal.ofReal ((‖v‖ ^ (m - 1))⁻¹) * f v)) v
  by_cases hball : v ∈ ball (0 : E) R
  · rw [indicator_of_mem hball]
    by_cases hv : v = 0
    · have hzero : (∫⁻ t in J, K t v) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr
        intro t
        simp [hv, K, q, Set.indicator_apply]
      rw [hzero]
      exact zero_le
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let u := ‖v‖ / R
      have hu : 0 < u := div_pos hvpos hR
      have hsection : (fun t => K t v) = (Ioi u).indicator (fun t => Q t * q v) := by
        ext t
        simp only [K, U, indicator_apply, mem_ofPred_eq, mem_Ioi]
        simp only [(show ‖v‖ < t * R ↔ u < t from (div_lt_iff₀ hR).symm)]
      have hJ : Ioi u ∩ J = Ioo u 1 := by
        ext t
        simp only [J, mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.trans h.1, h.2⟩⟩
      rw [hsection, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hJ, lintegral_mul_const _ hQ]
      calc
        (∫⁻ t in Ioo u 1, Q t) * q v ≤ ENNReal.ofReal (1 / ((m : ℝ) * u ^ m)) * q v := by
          gcongr
          exact lintegral_inverse_power_tail_le m hm hu
        _ = _ := by
          have hp : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
          have hvpow : ‖v‖ ^ m = ‖v‖ ^ (m - 1) * ‖v‖ := by nth_rw 1 [← hp]; rw [pow_succ]
          dsimp [q]
          simp only [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [u]
          rw [div_pow, hvpow]
          field_simp [hR.ne', hvpos.ne', hm'.ne']
  · rw [indicator_of_notMem hball]
    have hle : R ≤ ‖v‖ := le_of_not_gt (by simpa [mem_ball, dist_zero_right] using hball)
    have hzero : (∫⁻ t in J, K t v) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with t ht
      have ht₁ : t < 1 := ht.2
      have hn : ¬ (t, v) ∈ U := by
        intro h
        change ‖v‖ < t * R at h
        nlinarith
      exact indicator_of_notMem hn _
    rw [hzero]

end YauGap.Sampling
