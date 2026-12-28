module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Topology Pointwise

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

noncomputable def besselTraceApproxBump (i : ℕ) : ContDiffBump (0 : E) :=
  ⟨(1 / ((i : ℝ) + 1)) / 2, 1 / ((i : ℝ) + 1), by positivity,
    by linarith [show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity]⟩

variable (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def besselTraceMollify (f : E → V) (i : ℕ) : E → V :=
  ((besselTraceApproxBump i).normed μ) ⋆[lsmul ℝ ℝ, μ] f

theorem bessel_trace_mollify_pointwise (f : E → V) (hf : Continuous f) (x : E) :
    Tendsto (fun i => besselTraceMollify μ f i x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := μ) (φ := fun i : ℕ => besselTraceApproxBump i)
    tendsto_one_div_add_atTop_nhds_zero_nat hf x

theorem bessel_trace_mollify_smooth (f : E → V) (hf : Continuous f) (i : ℕ) :
    ContDiff ℝ ∞ (besselTraceMollify μ f i) := by
  let φ : ContDiffBump (0 : E) := besselTraceApproxBump i
  exact (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
    (lsmul ℝ ℝ) (φ.contDiff_normed (μ := μ)) hf.locallyIntegrable

theorem bessel_trace_mollify_compact (f : E → V) (hf : HasCompactSupport f) (i : ℕ) :
    HasCompactSupport (besselTraceMollify μ f i) :=
  ((besselTraceApproxBump i).hasCompactSupport_normed (μ := μ)).convolution
    (lsmul ℝ ℝ) hf

/-- Normalized mollifications converge in (L^2) for continuous
compactly supported profiles. The approximants have one common
compact support and a common sup norm bound. -/
theorem bessel_trace_mollify_l2_error (f : E → V) (hf : Continuous f) (hF : HasCompactSupport f) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (‖besselTraceMollify μ f i x-f x‖^2) ∂μ) atTop (𝓝 0) := by
  let φ (i : ℕ) : ContDiffBump (0 : E) := besselTraceApproxBump i
  let K : Set E := closedBall 0 1 + tsupport f
  have hK : IsCompact K := (isCompact_closedBall _ _).add hF.isCompact
  have hSubF : support f ⊆ K := by
    intro x hx
    exact ⟨0, mem_closedBall_self zero_le_one, x, subset_tsupport _ hx, zero_add _⟩
  have hSub (i : ℕ) : support (besselTraceMollify μ f i) ⊆ K := by
    have hR : (φ i).rOut ≤ 1 := by
      change (1 : ℝ) / ((i : ℝ)+1) ≤ 1
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) i))
    have hB : support ((φ i).normed μ) ⊆ closedBall 0 1 := by
      rw [(φ i).support_normed_eq]
      exact ball_subset_closedBall.trans (closedBall_subset_closedBall hR)
    exact (support_convolution_subset (lsmul ℝ ℝ)).trans
      (add_subset_add hB (subset_tsupport _))
  obtain ⟨A, hA⟩ := (hF.isCompact.image hf.norm).bddAbove
  let C := max 0 A
  have hC (x : E) : ‖f x‖ ≤ C := by
    by_cases hx : x ∈ tsupport f
    · exact (hA ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · have hz : f x = 0 := notMem_support.mp fun h => hx (subset_tsupport _ h)
      rw [hz, norm_zero]
      exact le_max_left _ _
  have hConv (i : ℕ) (x : E) : ‖besselTraceMollify μ f i x‖ ≤ C := by
    have hB : ∀ᵐ y ∂μ,
        ‖(lsmul ℝ ℝ) ((φ i).normed μ y) (f (x-y))‖ ≤ (φ i).normed μ y * C := by
      refine ae_of_all _ fun y => ?_
      rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((φ i).nonneg_normed (μ := μ) y)]
      exact mul_le_mul_of_nonneg_left (hC _) ((φ i).nonneg_normed (μ := μ) y)
    rw [besselTraceMollify, convolution_def]
    have h := norm_integral_le_of_norm_le
      (((φ i).integrable_normed (μ := μ)).mul_const C) hB
    simpa only [integral_mul_const, (φ i).integral_normed, one_mul] using h
  let D := K.indicator (fun _ => ENNReal.ofReal ((2 * C)^2))
  have hDom (i : ℕ) (x : E) : ENNReal.ofReal (‖besselTraceMollify μ f i x-f x‖^2) ≤ D x := by
    by_cases hx : x ∈ K
    · rw [show D x = ENNReal.ofReal ((2*C)^2) from indicator_of_mem hx _]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans ((add_le_add (hConv i x) (hC x)).trans_eq (by ring))) 2)
    · have hz : besselTraceMollify μ f i x = 0 := notMem_support.mp fun hb => hx (hSub i hb)
      have hfz : f x = 0 := notMem_support.mp fun hb => hx (hSubF hb)
      simp only [D, indicator_of_notMem hx, hz, hfz, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, le_refl]
  have hLimit : Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal (‖besselTraceMollify μ f i x-f x‖^2) ∂μ) atTop
      (𝓝 (∫⁻ _ : E, 0 ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence D
    · intro i
      have hi := (bessel_trace_mollify_smooth μ f hf i).continuous
      exact (((hi.sub hf).norm.pow (2 : ℕ)).measurable.ennreal_ofReal)
    · intro i
      exact ae_of_all _ (hDom i)
    · dsimp only [D]
      rw [lintegral_indicator hK.measurableSet, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
    · refine ae_of_all _ fun x => ?_
      have h := ((bessel_trace_mollify_pointwise μ f hf x).sub_const (f x)).norm.pow 2
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal h
  simpa only [lintegral_zero] using hLimit

/-- The derivative of the actual mollification is the mollification
of the derivative of a compactly supported (C^1) profile. -/
theorem bessel_trace_mollify_fderiv (f : E → V) (hf : ContDiff ℝ 1 f) (hF : HasCompactSupport f)
    (i : ℕ) (x w : E) :
    fderiv ℝ (besselTraceMollify μ f i) x w =
      besselTraceMollify μ (fun y => fderiv ℝ f y w) i x := by
  let φ : ContDiffBump (0 : E) := besselTraceApproxBump i
  have hL := (φ.integrable_normed (μ := μ)).locallyIntegrable
  have hDeriv := hF.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hL hf x
  exact (congrArg (fun M : E →L[ℝ] V => M w) hDeriv.fderiv).trans
    (convolution_precompR_apply (lsmul ℝ ℝ) hL (hF.fderiv ℝ)
      (hf.continuous_fderiv (by norm_num)) x w)

end YauGap.Spectral
