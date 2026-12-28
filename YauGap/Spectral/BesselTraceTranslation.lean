module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The squared difference along an actual Euclidean segment is
bounded by its length squared times the average of the squared
Fréchet derivative norm. -/
theorem bessel_trace_segment_difference (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (x h : E) :
    |f (x+h) - f x|^2 ≤ ‖h‖^2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x+t • h)‖^2 := by
  let γ (t : ℝ) := x+t • h
  let d (t : ℝ) := fderiv ℝ f (γ t) h
  let q (t : ℝ) := ‖fderiv ℝ f (γ t)‖^2
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num⟩
  have hγd (t : ℝ) : HasDerivAt γ h t := by
    have h := ((hasDerivAt_id t).smul_const h).const_add x
    simpa only [γ, id_eq, one_smul] using h
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous (fun t => fderiv ℝ f (γ t)) := (hf.continuous_fderiv (by norm_num)).comp hγ
  have hd : Continuous d := hD.clm_apply continuous_const
  have hq : Continuous q := hD.norm.pow _
  have hDi : Integrable d μ :=
    (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDi₂ : Integrable (fun t => d t^2) μ :=
    ((hd.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hqi : Integrable q μ :=
    (hq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFTC : (∫ t, d t ∂μ) = f (x+h) - f x := by
    have hDeriv (t : ℝ) : HasDerivAt (fun z => f (γ z)) (d t) t :=
      ((hf.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hDeriv t) (hd.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simpa only [μ, γ, one_smul, zero_smul, add_zero] using h
  have hConv : ConvexOn ℝ (univ : Set ℝ) (fun z => z^2) :=
    (by decide : Even (2 : ℕ)).convexOn_pow
  have hJensen : (∫ t, d t ∂μ)^2 ≤ ∫ t, (d t)^2 ∂μ :=
    hConv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hDi hDi₂
  have hPoint (t : ℝ) : (d t)^2 ≤ ‖h‖^2 * q t := by
    have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f (γ t)) h
    change ‖d t‖ ≤ _ at h
    have hs := pow_le_pow_left₀ (norm_nonneg (d t)) h 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, q, mul_comm] using hs
  rw [sq_abs, ← hFTC]
  refine hJensen.trans ((integral_mono hDi₂ (hqi.const_mul _) hPoint).trans_eq ?_)
  exact integral_const_mul _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrating the squared segment estimate over a translation
invariant measure gives a uniform Sobolev translation bound. -/
theorem bessel_trace_smooth_translation_energy (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (h : E) :
    (∫⁻ x, ENNReal.ofReal (‖f (x+h) - f x‖^2) ∂μ) ≤
      ENNReal.ofReal (‖h‖^2) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hν : ν univ = 1 := by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  let q (x : E) := ENNReal.ofReal (‖fderiv ℝ f x‖^2)
  let Q (x : E) (t : ℝ) := q (x+t • h)
  let C := ENNReal.ofReal (‖h‖^2)
  have hq : Continuous q :=
    ENNReal.continuous_ofReal.comp ((hf.continuous_fderiv (by norm_num)).norm.pow 2)
  have hQ : Measurable (uncurry Q) := by
    exact (hq.comp (continuous_fst.add (continuous_snd.smul continuous_const))).measurable
  have hPoint (x : E) : ENNReal.ofReal (‖f (x+h) - f x‖^2) ≤ C * ∫⁻ t, Q x t ∂ν := by
    have hc : Continuous (fun t : ℝ => ‖fderiv ℝ f (x+t • h)‖^2) := by
      exact ((hf.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).norm.pow 2
    have hi : Integrable (fun t => ‖fderiv ℝ f (x+t • h)‖^2) ν :=
      (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hOf := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)
    have hSeg := ENNReal.ofReal_le_ofReal (bessel_trace_segment_difference f hf x h)
    rw [ENNReal.ofReal_mul (sq_nonneg _), hOf] at hSeg
    simpa only [Real.norm_eq_abs, C, Q, q, ν] using hSeg
  calc
    _ ≤ ∫⁻ x, C * (∫⁻ t, Q x t ∂ν) ∂μ := lintegral_mono hPoint
    _ = C * ∫⁻ x, ∫⁻ t, Q x t ∂ν ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = C * ∫⁻ t, ∫⁻ x, Q x t ∂μ ∂ν := by rw [lintegral_lintegral_swap hQ.aemeasurable]
    _ = _ := by
      have hT (t : ℝ) : (∫⁻ x, Q x t ∂μ) = ∫⁻ x, q x ∂μ :=
        lintegral_add_right_eq_self q (t • h)
      simp_rw [hT]
      rw [lintegral_const, hν, mul_one]

end YauGap.Spectral
