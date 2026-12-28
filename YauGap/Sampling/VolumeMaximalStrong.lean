module

public import YauGap.Sampling.VolumeMaximal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The integrable primitive at the lower endpoint of a truncated layer
integral, including the case when the interval has length zero. -/
theorem lintegral_maximal_rpow_Ioo {a q : ℝ} (ha : 0 ≤ a) (hq : -1 < q) :
    (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ q)) =
      ENNReal.ofReal (a ^ (q + 1) / (q + 1)) := by
  have hq1 : 0 < q + 1 := by linarith
  have hprim : (∫ t in (0 : ℝ)..a, t ^ q) = a ^ (q + 1) / (q + 1) := by
    rw [integral_rpow (Or.inl hq), Real.zero_rpow hq1.ne', sub_zero]
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
      (intervalIntegral.intervalIntegrable_rpow' hq)
  rw [restrict_Ioo_eq_restrict_Ioc, ← hprim, intervalIntegral.integral_of_le ha]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg (mem_Ioc.1 ht).1.le _

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Tonelli evaluates the truncated tail integral that occurs in the
strong maximal estimate. The restriction moves from a level set in
space to the explicit interval `(0, f x)` in the layer variable. -/
theorem maximal_truncated_tail_integral (ν : Measure X) [SFinite ν]
    (f : X → ℝ≥0∞) (hf : Measurable f) (hff : ∀ x, f x ≠ ∞)
    {q : ℝ} (hq : 1 < q) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 2)) *
      (∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν)) =
      ENNReal.ofReal (1 / (q - 1)) * (∫⁻ x, f x ^ q ∂ν) := by
  classical
  let W (t : ℝ) := ENNReal.ofReal (t ^ (q - 2))
  let C : Set (ℝ × X) := {p | ENNReal.ofReal p.1 < f p.2}
  let F (t : ℝ) (x : X) := W t * C.indicator (fun p => f p.2) (t, x)
  have h_W : Measurable W := (measurable_id.pow_const _).ennreal_ofReal
  have h_C : MeasurableSet C := measurableSet_lt
    measurable_fst.ennreal_ofReal (hf.comp measurable_snd)
  have h_F : Measurable (Function.uncurry F) :=
    (h_W.comp measurable_fst).mul ((hf.comp measurable_snd).indicator h_C)
  have h_space (t : ℝ) :
      (∫⁻ x, F t x ∂ν) = W t * ∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν := by
    let B := {y | ENNReal.ofReal t < f y}
    have h_B : MeasurableSet B := measurableSet_lt measurable_const hf
    have h_point (x : X) : F t x = W t * B.indicator f x := by
      simp only [F, C, B, indicator_apply, mem_ofPred_eq]
    simp_rw [h_point, lintegral_const_mul _ (hf.indicator h_B), lintegral_indicator h_B]
    rfl
  have h_time (x : X) :
      (∫⁻ t in Ioi (0 : ℝ), F t x) = ENNReal.ofReal (1 / (q - 1)) * f x ^ q := by
    let a := (f x).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have h_ofReal : ENNReal.ofReal a = f x := ENNReal.ofReal_toReal (hff x)
    have h_cut : (∫⁻ t in Ioi (0 : ℝ), F t x) =
        ∫⁻ t in Ioi (0 : ℝ), (Iio a).indicator (fun s => f x * W s) t := by
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have h : ENNReal.ofReal t < f x ↔ t < a := by
        rw [← h_ofReal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mem_Ioi.1 ht).le]
      simp only [F, C, indicator_apply, mem_ofPred_eq, mem_Iio, h]
      split <;> simp [mul_comm]
    rw [h_cut]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul _ h_W]
    dsimp only [W]
    rw [lintegral_maximal_rpow_Ioo ha (by linarith : -1 < q - 2)]
    have hq0 : 0 < q := by linarith
    have hq1 : 0 < q - 1 := by linarith
    have h_step : q - 2 + 1 = q - 1 := by ring
    rw [h_step, ← h_ofReal, ENNReal.ofReal_rpow_of_nonneg ha hq0.le,
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (q - 1))]
    congr 1
    by_cases hza : a = 0
    · simp [hza, Real.zero_rpow hq0.ne', Real.zero_rpow hq1.ne']
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hza)
      calc
        a * (a ^ (q - 1) / (q - 1)) = (a ^ (1 : ℝ) * a ^ (q - 1)) / (q - 1) := by rw [Real.rpow_one]; ring
        _ = 1 / (q - 1) * a ^ q := by rw [← Real.rpow_add hap, show 1 + (q - 1) = q by ring]; ring
  calc
    (∫⁻ t in Ioi (0 : ℝ), W t * (∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν)) =
        ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x, F t x ∂ν) := by simp_rw [h_space]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F t x) ∂ν := lintegral_lintegral_swap h_F.aemeasurable
    _ = _ := by
      simp_rw [h_time]
      exact lintegral_const_mul _ (hf.pow_const _)

/-- For `q > 1`, the localized centered maximal function satisfies the
strong `L^q` bound. The bounded input form applies to gradients of the
continuous piecewise smooth functions on compact charts. -/
theorem centeredVolumeMaximal_strong (ν : Measure X) [IsFiniteMeasure ν]
    (radius : ℕ → ℝ) (R : ℝ) (hr : ∀ j, 0 < radius j ∧ radius j ≤ R)
    (hvol : ∀ x j, ν (ball x (radius j)) ≠ 0) (D : ℝ≥0∞)
    (hdoubling : ∀ x j, ν (ball x (4 * radius j)) ≤ D * ν (ball x (radius j)))
    (f : X → ℝ≥0∞) (hf : Measurable f) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hfL : ∀ x, f x ≤ L) {q : ℝ} (hq : 1 < q) :
    (∫⁻ x, centeredVolumeMaximal ν radius f x ^ q ∂ν) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ q * q) * D * ENNReal.ofReal (1 / (q - 1))) *
        (∫⁻ x, f x ^ q ∂ν) := by
  let M := centeredVolumeMaximal ν radius f
  let u (x : X) := (M x).toReal / 2
  have hfin (x : X) : M x ≠ ∞ :=
    ne_top_of_le_ne_top hL (centeredVolumeMaximal_le_const ν radius hvol f L hfL x)
  have h_u : Measurable u := ((measurable_centeredVolumeMaximal ν radius f hf).ennreal_toReal).div_const _
  have hu0 (x : X) : 0 ≤ u x := by dsimp [u]; positivity
  have hq0 : 0 < q := by linarith
  have hpowint (a : ℝ) (ha : 0 ≤ a) : (∫ t in (0 : ℝ)..a, t ^ (q - 1)) = a ^ q / q := by
    rw [integral_rpow (Or.inl (by linarith)), show q - 1 + 1 = q by ring,
      Real.zero_rpow hq0.ne', sub_zero]
  have h_layer :
      (∫⁻ x, ENNReal.ofReal (u x ^ q / q) ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ), ν {x | t < u x} * ENNReal.ofReal (t ^ (q - 1)) := by
    simpa only [hpowint _ (hu0 _)] using
      (lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => t ^ (q - 1)) ν
      (Eventually.of_forall hu0) h_u.aemeasurable
      (fun _ _ => intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 1))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (mem_Ioi.1 ht).le _))
  have h_layer_le :
      (∫⁻ x, ENNReal.ofReal (u x ^ q / q) ∂ν) ≤
        D * ENNReal.ofReal (1 / (q - 1)) * ∫⁻ x, f x ^ q ∂ν := by
    have htm : Measurable (fun t : ℝ =>
        ENNReal.ofReal (t ^ (q - 2)) * ∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν) := by
      let K : Set (ℝ × X) := {p | ENNReal.ofReal p.1 < f p.2}
      have hK : MeasurableSet K := measurableSet_lt
        measurable_fst.ennreal_ofReal (hf.comp measurable_snd)
      apply ((measurable_id.pow_const _).ennreal_ofReal).mul
      convert ((hf.comp measurable_snd).indicator hK).lintegral_prod_right' (ν := ν) using 1
      ext t
      rw [← lintegral_indicator (measurableSet_lt measurable_const hf)]
      apply lintegral_congr
      intro x
      simp only [K, indicator_apply, mem_ofPred_eq, Function.comp_apply]
    calc
      _ = (∫⁻ t in Ioi (0 : ℝ), ν {x | t < u x} * ENNReal.ofReal (t ^ (q - 1))) := h_layer
      _ ≤ (∫⁻ t in Ioi (0 : ℝ), D * (ENNReal.ofReal (t ^ (q - 2)) *
              ∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν)) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.1 ht
        let level := ENNReal.ofReal (2 * t)
        have h_at : level / 2 = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        have h_set : {x | t < u x} = {x | level < M x} := by
          ext x
          change t < (M x).toReal / 2 ↔ ENNReal.ofReal (2 * t) < M x
          rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfin x)]
          constructor <;> intro h <;> linarith
        have h_weak := centeredVolumeMaximal_truncated_weak ν radius R hr hvol D hdoubling
          f hf level (by exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)) ENNReal.ofReal_ne_top
        rw [h_at, ← h_set] at h_weak
        have h_weight : ENNReal.ofReal t * ENNReal.ofReal (t ^ (q - 2)) =
            ENNReal.ofReal (t ^ (q - 1)) := by
          rw [← ENNReal.ofReal_mul ht0.le]
          congr 1
          calc
            t * t ^ (q - 2) = t ^ (1 : ℝ) * t ^ (q - 2) := by rw [Real.rpow_one]
            _ = t ^ (q - 1) := by rw [← Real.rpow_add ht0, show 1 + (q - 2) = q - 1 by ring]
        rw [← h_weight]
        calc
          _ = ENNReal.ofReal (t ^ (q - 2)) * (ENNReal.ofReal t * ν {x | t < u x}) := by ac_rfl
          _ ≤ ENNReal.ofReal (t ^ (q - 2)) * (D * ∫⁻ x in {y | ENNReal.ofReal t < f y}, f x ∂ν) :=
            mul_le_mul_right h_weak _
          _ = _ := by ac_rfl
      _ = _ := by rw [lintegral_const_mul _ htm, maximal_truncated_tail_integral ν f hf
          (fun x => ne_top_of_le_ne_top hL (hfL x)) hq, mul_assoc]
  let A := ENNReal.ofReal ((2 : ℝ) ^ q * q)
  have h_point (x : X) : M x ^ q = A * ENNReal.ofReal (u x ^ q / q) := by
    let a := (M x).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have h_two : 0 < (2 : ℝ) ^ q := by positivity
    change M x ^ q = ENNReal.ofReal ((2 : ℝ) ^ q * q) * ENNReal.ofReal ((a / 2) ^ q / q)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ q * q),
      ← ENNReal.ofReal_toReal (hfin x), ENNReal.ofReal_rpow_of_nonneg ha hq0.le]
    congr 1
    rw [Real.div_rpow ha (by norm_num)]
    field_simp [h_two.ne', hq0.ne']
  calc
    _ = A * (∫⁻ x, ENNReal.ofReal (u x ^ q / q) ∂ν) := by
      change (∫⁻ x, M x ^ q ∂ν) = A * (∫⁻ x, ENNReal.ofReal (u x ^ q / q) ∂ν)
      rw [← lintegral_const_mul _ ((h_u.pow_const _).div_const _).ennreal_ofReal]
      exact lintegral_congr h_point
    _ ≤ _ := by
      simpa only [A, mul_assoc] using mul_le_mul_right h_layer_le A

end YauGap.Sampling
