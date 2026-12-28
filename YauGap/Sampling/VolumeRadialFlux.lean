module

public import YauGap.Sampling.VolumeRadialCutoffs
public import YauGap.Spectral.NormalChainStieltjes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Set YauGap.Spectral
open scoped ContDiff ENNReal Interval Topology

/-- Passing the smooth radial inequality to the weighted half-open
interval preserves possible atoms at either radius. -/
theorem volumeRadial_interval_flux (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2)
    (h_weak : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t, 0 ≤ f t) → (∀ t, 2 ≤ t → f t = 0) →
      (∫ t in Ioc (0 : ℝ) 2, f t * ((n : ℝ) * (2 - t)) * radialCumulative ν t) ≤
        ∫ t, f t * (4 * t) ∂ν) :
    (∫ t in a..b, (((n : ℝ) / (2 * t) - (n : ℝ) / 4) *
      volumeRadialWeight n t) * radialCumulative ν t) ≤ ∫ t in Ico a b, volumeRadialWeight n t ∂ν := by
  let I := Ico a b
  let J := Icc (a / 2) b
  let V := volume.restrict (Ioc (0 : ℝ) 2)
  let w := volumeRadialWeight n
  let u (t : ℝ) := w t / (4 * t)
  let D (t : ℝ) := (n : ℝ) * (2 - t)
  let F := radialCumulative ν
  let f (j : ℕ) (t : ℝ) := volumeRadialCutoff a b j t * u t
  let : IsFiniteMeasure V := ⟨by simp [V, Real.volume_Ioc]⟩
  have h_u (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ u t := by
    apply (contDiffAt_volumeRadialWeight n ht).div _ (mul_ne_zero (by norm_num) ht.ne')
    exact (contDiff_const.mul contDiff_id).contDiffAt
  have h_zero (j : ℕ) (t : ℝ) (ht : t ≤ a / 2 ∨ b ≤ t) : f j t = 0 := by
    simp [f, volumeRadialCutoff_eq_zero ha j ht]
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · exact (contDiff_volumeRadialCutoff a b j).contDiffAt.mul (h_u t ht)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have ht' : t ∈ Iio (a / 2) := by
        have := le_of_not_gt ht
        change t < a / 2
        linarith
      filter_upwards [isOpen_Iio.mem_nhds ht'] with s hs
      exact h_zero j s (Or.inl hs.le)
  have hf_nonneg (j : ℕ) (t : ℝ) : 0 ≤ f j t := by
    by_cases ht : 0 < t
    · exact mul_nonneg (volumeRadialCutoff_bounds a b j t).1
        (div_nonneg (volumeRadialWeight_pos n ht).le (by positivity))
    · rw [h_zero j t (Or.inl (by linarith [le_of_not_gt ht]))]
  have h_bound (j : ℕ) : (∫ t, f j t * D t * F t ∂V) ≤ ∫ t, f j t * (4 * t) ∂ν :=
    h_weak (f j) (hf j) (hf_nonneg j) (fun t ht => h_zero j t (Or.inr (hb.trans ht)))
  have h_uJ : ContinuousOn u J := fun t ht =>
    (h_u t (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image_of_continuousOn h_uJ).image continuous_abs).bddAbove
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  have h_fbound (j : ℕ) (t : ℝ) : ‖f j t‖ ≤ B := by
    by_cases ht : t ∈ J
    · rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg j t)]
      have hut : u t ≤ B := (le_abs_self _).trans ((hC ⟨u t, ⟨t, ht, rfl⟩, rfl⟩).trans (le_max_right _ _))
      have hpos : 0 < t := by linarith [ht.1]
      exact (mul_le_of_le_one_left (div_nonneg (volumeRadialWeight_pos n hpos).le (by positivity))
        (volumeRadialCutoff_bounds a b j t).2).trans hut
    · have ha' : t ≤ a / 2 ∨ b ≤ t := by
        simp only [J, mem_Icc, not_and_or, not_le] at ht
        exact ht.imp le_of_lt le_of_lt
      rw [h_zero j t ha', norm_zero]
      exact hB
  have h_event (t : ℝ) :
      (fun j => f j t) =ᶠ[atTop] fun _ => I.indicator u t := by
    filter_upwards [volumeRadialCutoff_eventually a b ha t] with j hj
    change volumeRadialCutoff a b j t = I.indicator (fun _ => (1 : ℝ)) t at hj
    change volumeRadialCutoff a b j t * u t = I.indicator u t
    rw [hj]
    by_cases ht : t ∈ I <;> simp [ht]
  have h_lf : Measurable F := (radial_cumulative_mono ν).measurable
  have h_d_meas : Measurable D := measurable_const.mul (measurable_const.sub measurable_id)
  have h_left : Tendsto (fun j => ∫ t, f j t * D t * F t ∂V) atTop
      (𝓝 (∫ t, I.indicator u t * D t * F t ∂V)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * (2 * (n : ℝ)) * ν.real univ)
      (fun j => (((hf j).continuous.measurable.mul h_d_meas).mul h_lf).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      have hD₀ : 0 ≤ D t := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht.2)
      have hF₀ : 0 ≤ F t := measureReal_nonneg
      rw [norm_mul, norm_mul, Real.norm_eq_abs (D t), Real.norm_eq_abs (F t),
        abs_of_nonneg hD₀, abs_of_nonneg hF₀]
      have hD : D t ≤ 2 * (n : ℝ) := by dsimp [D]; nlinarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul (mul_le_mul (h_fbound j t) hD hD₀ hB)
        (measureReal_mono (subset_univ (Iio t))) hF₀ (mul_nonneg hB (by positivity))
    · refine ae_of_all _ (fun t => Tendsto.congr' ?_ tendsto_const_nhds)
      exact (h_event t).mono (fun j hj => (congrArg (fun v => v * D t * F t) hj).symm)
  have h_right : Tendsto (fun j => ∫ t, f j t * (4 * t) ∂ν) atTop
      (𝓝 (∫ t, I.indicator u t * (4 * t) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * 8)
      (fun j => ((hf j).continuous.measurable.mul (by fun_prop : Measurable fun t : ℝ => 4 * t)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      refine ae_of_all _ (fun t => ?_)
      by_cases ht : t ∈ J
      · rw [norm_mul, Real.norm_eq_abs (4 * t), abs_of_nonneg (show 0 ≤ 4 * t by linarith [ht.1])]
        exact mul_le_mul (h_fbound j t) (by linarith [ht.2])
          (show 0 ≤ 4 * t by linarith [ht.1]) hB
      · have ha' : t ≤ a / 2 ∨ b ≤ t := by
          simp only [J, mem_Icc, not_and_or, not_le] at ht
          exact ht.imp le_of_lt le_of_lt
        simp [h_zero j t ha', hB]
    · refine ae_of_all _ (fun t => Tendsto.congr' ?_ tendsto_const_nhds)
      exact (h_event t).mono (fun j hj => (congrArg (fun v => v * (4 * t)) hj).symm)
  have h_limit := le_of_tendsto_of_tendsto h_left h_right (Eventually.of_forall h_bound)
  have h_eq_l : (fun t => I.indicator u t * D t * F t) =
      I.indicator (fun t => (((n : ℝ) / (2 * t) - (n : ℝ) / 4) * w t) * F t) := by
    funext t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      have ht' : t ≠ 0 := (ha.trans_le ht.1).ne'
      dsimp [u, D]
      field_simp [ht']
      <;> ring
    · simp [ht]
  have h_eq_r : (fun t => I.indicator u t * (4 * t)) = I.indicator w := by
    funext t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ha.trans_le ht.1).ne')
    · simp [ht]
  rw [h_eq_l, h_eq_r, integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico] at h_limit
  have h_I : I ∩ Ioc (0 : ℝ) 2 = I := inter_eq_left.mpr (fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.le.trans hb⟩)
  rw [h_I] at h_limit
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
  exact h_limit

/-- Monotonicity of the actual radial cumulative mass after applying
the integrating factor in squared chord distance. -/
theorem volumeRadial_monotone_of_weak (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ)
    (h_weak : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t, 0 ≤ f t) → (∀ t, 2 ≤ t → f t = 0) →
      (∫ t in Ioc (0 : ℝ) 2, f t * ((n : ℝ) * (2 - t)) * radialCumulative ν t) ≤
        ∫ t, f t * (4 * t) ∂ν) :
    MonotoneOn (fun t => volumeRadialWeight n t * radialCumulative ν t) (Ioc 0 2) := by
  intro a ha b hb hab
  let g (t : ℝ) := ((n : ℝ) / 4 - (n : ℝ) / (2 * t)) * volumeRadialWeight n t
  have h_pos : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.1.trans_le ht.1
  have h_d : ∀ t ∈ Icc a b, HasDerivAt (volumeRadialWeight n) (g t) t :=
    fun t ht => hasDerivAt_volumeRadialWeight n (h_pos t ht)
  have h_cont : ContinuousOn g (Icc a b) := by
    refine ((continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      (fun t ht => mul_ne_zero (by norm_num) (h_pos t ht).ne'))).mul ?_)
    exact HasDerivAt.continuousOn h_d
  have h_prod := radial_stieltjes_product_rule ν hab (volumeRadialWeight n) g h_cont h_d
  have h_flux := volumeRadial_interval_flux ν n ha.1 hab hb.2 h_weak
  have h_flip (t : ℝ) : g t * radialCumulative ν t =
      -((((n : ℝ) / (2 * t) - (n : ℝ) / 4) * volumeRadialWeight n t) * radialCumulative ν t) := by
    dsimp [g]
    ring
  simp_rw [h_flip, intervalIntegral.integral_neg] at h_prod
  linarith only [h_prod, h_flux]

end YauGap.Sampling
