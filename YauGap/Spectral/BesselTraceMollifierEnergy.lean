module

public import YauGap.Spectral.BesselTraceMollifier
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Topology Pointwise

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The normalized convolution is an actual contraction for the
quadratic energy, including Banach-valued continuous compact profiles. -/
theorem bessel_trace_mollify_energy_le (f : E → V) (hf : Continuous f)
    (hF : HasCompactSupport f) (i : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖besselTraceMollify μ f i x‖^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  let φ := (besselTraceApproxBump i).normed μ
  have hφ : Continuous φ := (besselTraceApproxBump i).continuous_normed
  have hφ₀ (x : E) : 0 ≤ φ x := (besselTraceApproxBump i).nonneg_normed (μ := μ) x
  have hφI : Integrable φ μ := (besselTraceApproxBump i).integrable_normed
  have hφMass : (∫ x, φ x ∂μ) = 1 := (besselTraceApproxBump i).integral_normed
  let ν := μ.withDensity (fun x => ENNReal.ofReal (φ x))
  have hMeas : Measurable (fun x => ENNReal.ofReal (φ x)) := hφ.measurable.ennreal_ofReal
  let : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφI (ae_of_all _ hφ₀), hφMass, ENNReal.ofReal_one]⟩
  let q (x : E) := ENNReal.ofReal (‖f x‖^2)
  let Q (x y : E) := q (x-y)
  have hQ : Measurable (uncurry Q) := (ENNReal.continuous_ofReal.comp
    ((hf.comp (continuous_fst.sub continuous_snd)).norm.pow 2)).measurable
  have hPoint (x : E) :
      ENNReal.ofReal (‖besselTraceMollify μ f i x‖^2) ≤ ∫⁻ y, Q x y ∂ν := by
    have hB (g : E → ℝ) (hg : Continuous g) (hBound : ∃ C, ∀ y, ‖g y‖ ≤ C) : Integrable g ν := by
      obtain ⟨C, hC⟩ := hBound
      exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)
    obtain ⟨C, hC⟩ := (hF.isCompact.image hf.norm).bddAbove
    let K := max 0 C
    have hK (u : E) : ‖f u‖ ≤ K := by
      by_cases hu : u ∈ tsupport f
      · exact (hC ⟨u, hu, rfl⟩).trans (le_max_right _ _)
      · rw [notMem_support.mp (fun h => hu (subset_tsupport _ h)), norm_zero]
        exact le_max_left _ _
    let g (y : E) := ‖f (x-y)‖
    have hg : Continuous g := (hf.comp (continuous_const.sub continuous_id)).norm
    have hgI : Integrable g ν :=
      hB g hg ⟨K, fun y => by simpa [g, Real.norm_of_nonneg (norm_nonneg _)] using hK (x-y)⟩
    have hg2I : Integrable (fun y => g y^2) ν := hB _ (hg.pow 2)
      ⟨K^2, fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hK (x-y)) 2⟩
    have hConv : ConvexOn ℝ (univ : Set ℝ) (fun t => t^2) :=
      (by decide : Even (2 : ℕ)).convexOn_pow
    have hJ := hConv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hgI hg2I
    have hEq : besselTraceMollify μ f i x = ∫ y, f (x-y) ∂ν := by
      rw [besselTraceMollify, convolution_def]
      rw [integral_withDensity_eq_integral_toReal_smul hMeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change φ y • f (x-y) = (ENNReal.ofReal (φ y)).toReal • f (x-y)
        rw [ENNReal.toReal_ofReal (hφ₀ y)]
    have hNorm := norm_integral_le_integral_norm (μ := ν) (fun y => f (x-y))
    rw [hEq]
    have hS : ‖∫ y, f (x-y) ∂ν‖^2 ≤ ∫ y, g y^2 ∂ν :=
      (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hJ
    exact (ENNReal.ofReal_le_ofReal hS).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hg2I (ae_of_all _ fun _ => sq_nonneg _))
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, Q x y ∂ν ∂μ := lintegral_mono hPoint
    _ = ∫⁻ y, ∫⁻ x, Q x y ∂μ ∂ν := lintegral_lintegral_swap hQ.aemeasurable
    _ = _ := by
      have hT (y : E) : (∫⁻ x, Q x y ∂μ) = ∫⁻ x, q x ∂μ := by
        simpa only [Q, sub_eq_add_neg] using lintegral_add_right_eq_self q (-y)
      simp_rw [hT]
      rw [lintegral_const, measure_univ, mul_one]


/-- Full Fréchet-jet convolution, not only separate directional
derivatives. -/
theorem bessel_trace_mollify_fderiv_eq (f : E → V) (hf : ContDiff ℝ 1 f)
    (hF : HasCompactSupport f) (i : ℕ) (x : E) :
    fderiv ℝ (besselTraceMollify μ f i) x =
      besselTraceMollify μ (fderiv ℝ f) i x := by
  ext w
  rw [bessel_trace_mollify_fderiv μ f hf hF i x w]
  let φ := (besselTraceApproxBump i).normed μ
  have hφ : Continuous φ := (besselTraceApproxBump i).continuous_normed
  have hg : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  let g (y : E) := φ y • fderiv ℝ f (x-y)
  have hgc : Continuous g := hφ.smul (hg.comp (continuous_const.sub continuous_id))
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport (by
      apply ((besselTraceApproxBump i).hasCompactSupport_normed (μ := μ)).of_isClosed_subset isClosed_closure
      apply closure_mono
      intro y hy
      by_contra h
      apply hy
      change φ y • fderiv ℝ f (x-y) = 0
      rw [show φ y = 0 from notMem_support.mp h, zero_smul])
  simp only [besselTraceMollify, convolution_def, lsmul_apply]
  exact (ContinuousLinearMap.integral_apply hgi w).symm

theorem bessel_trace_mollify_gradient_energy_le (f : E → V) (hf : ContDiff ℝ 1 f)
    (hF : HasCompactSupport f) (i : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (besselTraceMollify μ f i) x‖^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ := by
  simp_rw [bessel_trace_mollify_fderiv_eq μ f hf hF]
  exact bessel_trace_mollify_energy_le μ (fderiv ℝ f)
    (hf.continuous_fderiv (by norm_num)) (hF.fderiv ℝ) i

end YauGap.Spectral
