module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace YauGap.Spectral

/-- On a bounded open real interval, inequalities against nonnegative
smooth cutoffs imply order of the genuine restricted finite measures.
Compact subsets of open sets are separated by smooth cutoffs, then inner
and outer regularity extend the comparison to all measurable sets. -/
theorem normal_chain_measure_order_of_smooth_tests
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ)
    (hTest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
      (∀ x, φ x ∈ Icc 0 1) → (∫ x, φ x ∂μ) ≤ ∫ x, φ x ∂ν) :
    μ.restrict (Ioo a b) ≤ ν.restrict (Ioo a b) := by
  let J := Ioo a b
  have hOpen (U : Set ℝ) (hU : IsOpen U) : μ (U ∩ J) ≤ ν (U ∩ J) := by
    rw [(hU.inter isOpen_Ioo).measure_eq_iSup_isCompact μ]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKc => ?_
    obtain ⟨G, hG, hKG, hGJ⟩ := normal_exists_closure_subset hKc.isClosed
      (hU.inter isOpen_Ioo) hK
    obtain ⟨φ, hφ, hφI, hφG, hφK⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hG hKc.isClosed hKG
    have hφJ : tsupport φ ⊆ J := by
      rw [tsupport, hφG]
      exact hGJ.trans inter_subset_right
    have hφRange (x : ℝ) : φ x ∈ Icc 0 1 := hφI (mem_range_self x)
    have hInt (δ : Measure ℝ) [IsFiniteMeasure δ] : Integrable φ δ := by
      refine (integrable_const (1 : ℝ)).mono' hφ.continuous.aestronglyMeasurable ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hφRange x).1]
        exact (hφRange x).2
    have hIndicatorInt (δ : Measure ℝ) [IsFiniteMeasure δ] {S : Set ℝ}
        (hS : MeasurableSet S) : Integrable (S.indicator (1 : ℝ → ℝ)) δ :=
      (integrable_const (1 : ℝ)).indicator hS
    have hLower : μ.real K ≤ ∫ x, φ x ∂μ := by
      rw [← integral_indicator_one hKc.measurableSet]
      refine integral_mono (hIndicatorInt μ hKc.measurableSet) (hInt μ) fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, (hφK x).mp hx]
      · rw [indicator_of_notMem hx]
        exact (hφRange x).1
    have hUpper : (∫ x, φ x ∂ν) ≤ ν.real (U ∩ J) := by
      rw [← integral_indicator_one (hU.inter isOpen_Ioo).measurableSet]
      refine integral_mono (hInt ν) (hIndicatorInt ν (hU.inter isOpen_Ioo).measurableSet)
        (fun x => ?_)
      by_cases hx : x ∈ U ∩ J
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (hφRange x).2
      · rw [indicator_of_notMem hx]
        have hZero : φ x = 0 := notMem_support.mp fun hxφ =>
          hx (hGJ (hφG ▸ subset_closure hxφ))
        exact hZero.le
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
      (hLower.trans ((hTest φ hφ hφJ hφRange).trans hUpper))
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [S.measure_eq_iInf_isOpen (ν.restrict J)]
  refine le_iInf₂ fun U hSU => le_iInf fun hU => (measure_mono hSU).trans ?_
  rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
  exact hOpen U hU

private theorem radialTest_density_finite {δ : Measure ℝ} [IsFiniteMeasure δ]
    {d : ℝ → ℝ} (C : ℝ) (hd : ∀ᵐ t ∂δ, d t ≤ C) :
    IsFiniteMeasure (δ.withDensity fun t => ENNReal.ofReal (d t)) := by
  apply isFiniteMeasure_withDensity
  have hL := lintegral_mono_ae (hd.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
  rw [lintegral_const] at hL
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top δ univ)) hL

/-- The three terms in the smooth radial distribution test yield the
measure inequality on every half-open subinterval of the positive
hemisphere, including a possible atom at the lower endpoint. -/
theorem normal_chain_radial_measure_order_of_smooth_tests
    (ν ξ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (n : ℕ)
    (hTest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 (Real.pi / 2) →
      (∀ t, ψ t ∈ Icc 0 1) →
      (∫ t in Ioo 0 (Real.pi / 2), ((n : ℝ) * Real.cos t * ν.real (Iio t)) * ψ t) ≤
        (∫ t in Ioo 0 (Real.pi / 2), Real.sin t * ψ t ∂ν) +
          ∫ t in Ioo 0 (Real.pi / 2), (Real.sin t * ξ.real (Iio t)) * ψ t)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ Real.pi / 2) :
    (volume.restrict (Ico a b)).withDensity
      (fun t => ENNReal.ofReal ((n : ℝ) * Real.cos t * ν.real (Iio t))) ≤
      (ν.restrict (Ico a b)).withDensity (fun t => ENNReal.ofReal (Real.sin t)) +
        (volume.restrict (Ico a b)).withDensity
          (fun t => ENNReal.ofReal (Real.sin t * ξ.real (Iio t))) := by
  let J := Ioo 0 (Real.pi / 2)
  let L := volume.restrict J
  let N := ν.restrict J
  let d0 (t : ℝ) := (n : ℝ) * Real.cos t * ν.real (Iio t)
  let d1 := Real.sin
  let d2 (t : ℝ) := Real.sin t * ξ.real (Iio t)
  let μ0 := L.withDensity fun t => ENNReal.ofReal (d0 t)
  let μ1 := N.withDensity fun t => ENNReal.ofReal (d1 t)
  let μ2 := L.withDensity fun t => ENNReal.ofReal (d2 t)
  let : IsFiniteMeasure L := ⟨by simp [L, J, Real.volume_Ioo]⟩
  have hF (δ : Measure ℝ) [IsFiniteMeasure δ] : Monotone (fun t => δ.real (Iio t)) :=
    fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  have hMeas0 : Measurable d0 :=
    (measurable_const.mul Real.continuous_cos.measurable).mul (hF ν).measurable
  have hMeas1 : Measurable d1 := Real.continuous_sin.measurable
  have hMeas2 : Measurable d2 := Real.continuous_sin.measurable.mul (hF ξ).measurable
  have hSup (δ : Measure ℝ) [IsFiniteMeasure δ] (t : ℝ) : δ.real (Iio t) ≤ δ.real univ :=
    measureReal_mono (subset_univ _)
  have h₀B : ∀ t, d0 t ≤ n * ν.real univ := by
    intro t
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc
      _ ≤ ((n : ℝ) * 1) * ν.real (Iio t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.cos_le_one t) hn)
          measureReal_nonneg
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hSup ν t) hn
  have h₂B : ∀ t, d2 t ≤ ξ.real univ := by
    intro t
    calc
      _ ≤ 1 * ξ.real (Iio t) := mul_le_mul_of_nonneg_right (Real.sin_le_one t) measureReal_nonneg
      _ ≤ _ := by simpa only [one_mul] using hSup ξ t
  let : IsFiniteMeasure μ0 := radialTest_density_finite _ (ae_of_all _ h₀B)
  let : IsFiniteMeasure μ1 := radialTest_density_finite 1 (ae_of_all N Real.sin_le_one)
  let : IsFiniteMeasure μ2 := radialTest_density_finite _ (ae_of_all _ h₂B)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hSin (s : ℝ) (hs : s ∈ J) : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le
      (le_trans hs.2.le (half_le_self hπ.le))
  have hCos (s : ℝ) (hs : s ∈ J) : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (div_nonneg hπ.le (by norm_num))).trans hs.1.le, hs.2.le⟩
  have hIntegral (δ : Measure ℝ) (d : ℝ → ℝ) (hd : Measurable d)
      (h₀ : ∀ᵐ t ∂δ, 0 ≤ d t) (ψ : ℝ → ℝ) :
      (∫ t, ψ t ∂δ.withDensity (fun t => ENNReal.ofReal (d t))) = ∫ t, d t * ψ t ∂δ := by
    rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all δ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [h₀] with t ht
    rw [ENNReal.toReal_ofReal ht, smul_eq_mul]
  have hTests (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψJ : tsupport ψ ⊆ J)
      (hψB : ∀ t, ψ t ∈ Icc 0 1) : (∫ t, ψ t ∂μ0) ≤ ∫ t, ψ t ∂(μ1 + μ2) := by
    have hInt (δ : Measure ℝ) [IsFiniteMeasure δ] : Integrable ψ δ := by
      refine (integrable_const (1 : ℝ)).mono' hψ.continuous.aestronglyMeasurable ?_
      exact ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (hψB t).1]
        exact (hψB t).2
    rw [integral_add_measure (hInt μ1) (hInt μ2)]
    change (∫ t, ψ t ∂L.withDensity _) ≤
      (∫ t, ψ t ∂N.withDensity _) + (∫ t, ψ t ∂L.withDensity _)
    rw [hIntegral L d0 hMeas0 ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hCos t ht)) measureReal_nonneg),
      hIntegral N d1 hMeas1 ((ae_restrict_mem (μ := ν) measurableSet_Ioo).mono hSin),
      hIntegral L d2 hMeas2 ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht =>
        mul_nonneg (hSin t ht) measureReal_nonneg)]
    exact hTest ψ hψ hψJ hψB
  have hOrder := normal_chain_measure_order_of_smooth_tests μ0 (μ1 + μ2) 0 (Real.pi / 2) hTests
  have hIJ : Ico a b ⊆ J := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_le hb⟩
  have hUse := Measure.restrict_mono_measure hOrder (Ico a b)
  rw [Measure.restrict_restrict measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr hIJ] at hUse
  rw [Measure.restrict_add] at hUse
  simpa only [μ0, μ1, μ2, restrict_withDensity measurableSet_Ico, L, N,
    Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hIJ] using hUse

end YauGap.Spectral
