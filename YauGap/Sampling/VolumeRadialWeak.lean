module

public import YauGap.Sampling.VolumeMinimalChord
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem volumeRadialPrimitive_on_Ioc (b : ℝ → ℝ)
    (h_support : ∀ t, 2 ≤ t → b t = 0) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in s..2, b t) = ∫ t in Ioc (0 : ℝ) 2, (Ioi s).indicator b t := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have h_set : Ioi s ∩ Ioc (0 : ℝ) 2 = Ioc s 2 := by
    ext t
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, hs.trans_lt h.1, h.2⟩
  rw [h_set]
  by_cases h : s ≤ 2
  · exact intervalIntegral.integral_of_le h
  · have h' := le_of_not_ge h
    rw [intervalIntegral.integral_of_ge h']
    have h_eq : (∫ t in Ioc (2 : ℝ) s, b t) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      exact h_support t ht.1.le
    rw [h_eq, neg_zero, Ioc_eq_empty (not_lt_of_ge h'), Measure.restrict_empty, integral_zero_measure]

/-- Stationarity of the actual minimal surface gives the radial
distributional inequality against every nonnegative smooth test in
squared chord distance. The factor (4t) uses the elementary
chord gradient estimate. Open radial sublevels are kept even in the
presence of boundary mass. -/
theorem integral_minimal_radial_weak (hM : Hypersurface M) (p : E (n + 2)) (hp : ‖p‖ = 1)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (h_nonneg : ∀ t, 0 ≤ b t) (h_support : ∀ t, 2 ≤ t → b t = 0) :
    let μ := c • surfaceMeasure M
    let q := volumeSquaredChord p
    (∫ t in Ioc (0 : ℝ) 2, b t * ((n : ℝ) * (2 - t)) * μ.real {x | q x < t}) ≤
      ∫ x, b (q x) * (4 * q x) ∂μ := by
  let μ := c • surfaceMeasure M
  let q := volumeSquaredChord p
  let D (x : E (n + 2)) := (n : ℝ) * (2 - q x)
  let φ (s : ℝ) := ∫ t in s..2, b t
  let V := volume.restrict (Ioc (0 : ℝ) 2)
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ := ⟨by
    change c * surfaceMeasure M univ < ⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  let : IsFiniteMeasure V := ⟨by simp [V, Real.volume_Ioc]⟩
  have hq := (contDiff_volumeSquaredChord p).continuous
  have h_deriv (s : ℝ) : HasDerivAt φ (-b s) s :=
    intervalIntegral.integral_hasDerivAt_left (hb.continuous.intervalIntegrable _ _)
      (hb.continuous.stronglyMeasurableAtFilter _ _) hb.continuous.continuousAt
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_infty_iff_deriv.2
    refine ⟨fun s => (h_deriv s).differentiableAt, ?_⟩
    rw [show deriv φ = -b from funext fun s => (h_deriv s).deriv]
    exact hb.neg
  have h_D : Integrable D μ :=
    (surface_integrable_of_continuousOn hM
      (continuous_const.mul (continuous_const.sub hq)).continuousOn).smul_measure hc
  have hbV : Integrable b V := hb.continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let k (x : E (n + 2)) (t : ℝ) := b t * (Set.indicator {x | q x < t} D x)
  have h_k : Integrable (uncurry k) (μ.prod V) := by
    have h_set : MeasurableSet {xt : E (n + 2) × ℝ | q xt.1 < xt.2} :=
      measurableSet_lt (hq.measurable.comp measurable_fst) measurable_snd
    have hi := (h_D.mul_prod hbV).indicator h_set
    apply hi.congr
    refine ae_of_all _ (fun xt => ?_)
    by_cases ht : q xt.1 < xt.2 <;> simp [k, Function.uncurry, ht, mul_comm]
  have h_integral_x (x : E (n + 2)) : (∫ t, k x t ∂V) = φ (q x) * D x := by
    have h_eq : (fun t => k x t) = fun t => (Ioi (q x)).indicator b t * D x := by
      funext t
      by_cases ht : q x < t <;> simp [k, ht]
    rw [h_eq, integral_mul_const]
    congr 1
    exact (volumeRadialPrimitive_on_Ioc b h_support (sq_nonneg _)).symm
  have h_swap := integral_integral_swap h_k
  simp_rw [h_integral_x] at h_swap
  have h_bound : (∫ t in Ioc (0 : ℝ) 2, b t * ((n : ℝ) * (2 - t)) * μ.real {x | q x < t}) ≤
      ∫ t, (∫ x, k x t ∂μ) ∂V := by
    refine integral_mono_of_nonneg ?_ h_k.integral_prod_right ?_
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg (h_nonneg t) (mul_nonneg (Nat.cast_nonneg n)
        (sub_nonneg.mpr ht.2))) measureReal_nonneg
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      have hS : MeasurableSet {x | q x < t} := measurableSet_lt hq.measurable measurable_const
      have h_int : Integrable (({x | q x < t} : Set (E (n + 2))).indicator D) μ := h_D.indicator hS
      rw [show (fun x => k x t) = fun x => b t * ({x | q x < t} : Set (E (n + 2))).indicator D x from rfl,
        integral_const_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (h_nonneg t)
      calc
        _ = ∫ x, ({x | q x < t} : Set (E (n + 2))).indicator
            (fun _ => (n : ℝ) * (2 - t)) x ∂μ := by
          rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
        _ ≤ _ := integral_mono ((integrable_const _).indicator hS) h_int (fun x => ?_)
      by_cases hx : x ∈ ({x | q x < t} : Set (E (n + 2)))
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le 2) (Nat.cast_nonneg n)
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have h_green := integral_volumeSquaredChord_radial_test hM p hp c φ hφ
  change (∫ x, φ (q x) * D x ∂μ) =
    -(∫ x, deriv φ (q x) * ‖surfaceGradient M q x‖ ^ 2 ∂μ) at h_green
  simp_rw [fun s => (h_deriv s).deriv, neg_mul, integral_neg, neg_neg] at h_green
  rw [← h_swap, h_green] at h_bound
  refine h_bound.trans (integral_mono_of_nonneg (ae_of_all _ (fun x =>
    mul_nonneg (h_nonneg _) (sq_nonneg _))) ?_ ?_)
  · have hi : Continuous (fun x => b (q x) * (4 * q x)) :=
      (hb.continuous.comp hq).mul (continuous_const.mul hq)
    exact (surface_integrable_of_continuousOn hM hi.continuousOn).smul_measure hc
  · have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    filter_upwards [Measure.ae_smul_measure hm c] with x hx
    exact mul_le_mul_of_nonneg_left (surfaceGradient_volumeSquaredChord_norm_sq_le hM p hx)
      (h_nonneg _)

end YauGap.Sampling
