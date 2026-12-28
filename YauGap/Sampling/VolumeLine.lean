module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fundamental-theorem-of-calculus estimate on a smooth chart
segment. The speed of the segment supplies the length factor. -/
theorem abs_sub_le_volume_segment_gradient (z : E → ℝ) (hz : ContDiff ℝ 1 z) (x y : E) :
    |z y - z x| ≤ ‖y - x‖ *
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ z (AffineMap.lineMap x y t)‖ := by
  let γ : ℝ → E := AffineMap.lineMap x y
  let F : ℝ → ℝ := fun t => z (γ t)
  have hγ (t : ℝ) : HasDerivAt γ (y - x) t := AffineMap.hasDerivAt_lineMap
  have hγc : Continuous γ := continuous_iff_continuousAt.2 (fun t => (hγ t).continuousAt)
  have hF (t : ℝ) : HasDerivAt F ((fderiv ℝ z (γ t)) (y - x)) t :=
    ((hz.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
  have hFc : Continuous F := hz.continuous.comp hγc
  have hB : Continuous (fun t => ‖fderiv ℝ z (γ t)‖ * ‖y - x‖) :=
    ((hz.continuous_fderiv (by norm_num)).comp hγc).norm.mul continuous_const
  have hderiv : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ‖deriv F t‖ ≤ ‖fderiv ℝ z (γ t)‖ * ‖y - x‖ :=
    Eventually.of_forall (fun t _ => by rw [(hF t).deriv]; exact ContinuousLinearMap.le_opNorm _ _)
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hFc.continuousOn (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    hderiv (hB.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at h
  simpa [F, γ, Real.norm_eq_abs, mul_comm] using h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The precise chart dilation in the averaged segment formula. The
Jacobian contributes the dimension, and the linear segment weight
contributes one additional inverse power. -/
theorem setLIntegral_weighted_segment_dilation (ν : Measure E) [IsAddHaarMeasure ν]
    {t R : ℝ} (ht : 0 < t) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in ball (0 : E) R, ENNReal.ofReal ‖x‖ * f (t • x) ∂ν) =
      ENNReal.ofReal (1 / t ^ (Module.finrank ℝ E + 1)) *
        (∫⁻ v in ball (0 : E) (t * R), ENNReal.ofReal ‖v‖ * f v ∂ν) := by
  classical
  let T : Set E := ball (0 : E) (t * R)
  let B : Set E := ball (0 : E) R
  let F : E → ℝ≥0∞ := T.indicator (fun v => ENNReal.ofReal (t⁻¹ * ‖v‖) * f v)
  have hF : Measurable F := ((measurable_const.mul continuous_norm.measurable).ennreal_ofReal.mul
    hf).indicator measurableSet_ball
  have hpre (x : E) : t • x ∈ T ↔ x ∈ B := by
    simp only [T, B, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_lt_mul_iff_right₀ ht
  have hpoint (x : E) :
      F (t • x) = B.indicator (fun y => ENNReal.ofReal ‖y‖ * f (t • y)) x := by
    unfold F
    by_cases hx : x ∈ B
    · rw [indicator_of_mem ((hpre x).2 hx), indicator_of_mem hx, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    · rw [indicator_of_notMem (fun h => hx ((hpre x).1 h)), indicator_of_notMem hx]
  have hFint : (∫⁻ v, F v ∂ν) =
      ENNReal.ofReal t⁻¹ * (∫⁻ v in T, ENNReal.ofReal ‖v‖ * f v ∂ν) := by
    unfold F
    rw [lintegral_indicator (show MeasurableSet T from measurableSet_ball)]
    calc
      (∫⁻ v in T, ENNReal.ofReal (t⁻¹ * ‖v‖) * f v ∂ν) =
          ∫⁻ v in T, ENNReal.ofReal t⁻¹ * (ENNReal.ofReal ‖v‖ * f v) ∂ν := by
        apply lintegral_congr
        intro v
        rw [ENNReal.ofReal_mul (inv_nonneg.2 ht.le), mul_assoc]
      _ = _ := lintegral_const_mul _ (continuous_norm.measurable.ennreal_ofReal.mul hf)
  calc
    (∫⁻ x in B, ENNReal.ofReal ‖x‖ * f (t • x) ∂ν) = ∫⁻ x, F (t • x) ∂ν := by
      rw [← lintegral_indicator (show MeasurableSet B from measurableSet_ball)]
      exact lintegral_congr (fun x => (hpoint x).symm)
    _ = ∫⁻ v, F v ∂Measure.map (fun x => t • x) ν :=
      (lintegral_map hF (continuous_const.smul continuous_id).measurable).symm
    _ = ENNReal.ofReal ((t ^ Module.finrank ℝ E)⁻¹) * (∫⁻ v, F v ∂ν) := by
      rw [map_addHaar_smul ν ht.ne', abs_of_nonneg (inv_nonneg.2 (pow_nonneg ht.le _)),
        lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
      rw [hFint, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg ht.le _))]
      congr 2
      rw [pow_succ]
      ring

end YauGap.Sampling
