module

public import YauGap.Sampling.VolumeChart
public import YauGap.Sampling.VolumeSegment
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

/-- The deviation from an actual normalized volume average is bounded
by the average absolute deviation from the evaluation point. -/
theorem ofReal_abs_sub_average_le_setLIntegral {X : Type*} [MeasurableSpace X]
    (η : Measure X) (B : Set X) (hB : 0 < η.real B)
    (z : X → ℝ) (hz : IntegrableOn z B η) (y : X) :
    ENNReal.ofReal |z y - (∫ v in B, z v ∂η) / η.real B| ≤
      ENNReal.ofReal (1 / η.real B) * (∫⁻ v in B, ENNReal.ofReal |z v - z y| ∂η) := by
  have hfinite : η B ≠ ∞ := by
    intro h
    exact hB.ne' (by simp [measureReal_def, h])
  letI : IsFiniteMeasure (η.restrict B) := ⟨by simpa only [Measure.restrict_apply_univ] using hfinite.lt_top⟩
  have hz0 : Integrable (fun v => z v - z y) (η.restrict B) := hz.sub (integrable_const _)
  have hzabs : Integrable (fun v => |z v - z y|) (η.restrict B) := hz0.abs
  have heq : (∫ v in B, z v ∂η) / η.real B - z y =
      (∫ v in B, (z v - z y) ∂η) / η.real B := by
    rw [integral_sub hz (integrable_const _), setIntegral_const, smul_eq_mul]
    field_simp [hB.ne']
  have hnorm : |∫ v in B, (z v - z y) ∂η| ≤ ∫ v in B, |z v - z y| ∂η := by
    simp only [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h_real : |z y - (∫ v in B, z v ∂η) / η.real B| ≤
      (1 / η.real B) * (∫ v in B, |z v - z y| ∂η) := by
    rw [abs_sub_comm, heq, abs_div, abs_of_pos hB]
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      div_le_div_of_nonneg_right hnorm hB.le
  have h_lintegral := ofReal_integral_eq_lintegral_ofReal hzabs
    (Eventually.of_forall (fun _ => abs_nonneg _))
  exact (ENNReal.ofReal_le_ofReal h_real).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), h_lintegral])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integrand in the translated chart estimate agrees with the
local Riesz kernel after restriction to the doubled ball. -/
theorem setLIntegral_chart_riesz_eq_volumeSegment
    (ν : Measure E) (f : E → ℝ≥0∞)
    (n : ℕ) (hn : 0 < n) (y : E) (r : ℝ) :
    (∫⁻ v in ball y (2 * r), ENNReal.ofReal ((dist v y ^ n)⁻¹) * f v ∂ν) =
      ∫⁻ v, f v * volumeSegmentKernel n r v y ∂ν := by
  classical
  rw [← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ ball y (2 * r)
  · rw [indicator_of_mem hv]
    by_cases heq : v = y
    · subst v
      simp [volumeSegmentKernel, hn.ne']
    · have h_dist : 0 < dist y v := dist_pos.2 (Ne.symm heq)
      have h_trunc : dist y v < 2 * r := by simpa only [dist_comm y v] using (mem_ball.1 hv)
      rw [volumeSegmentKernel, indicator_of_mem (show (v, y) ∈
        {p : E × E | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * r} from ⟨h_dist, h_trunc⟩),
        dist_comm y v, one_div, mul_comm]
  · rw [indicator_of_notMem hv, volumeSegmentKernel, indicator_of_notMem, mul_zero]
    intro h
    exact hv (mem_ball.2 (by simpa only [dist_comm v y] using h.2))

/-- A bounded chart density and a lower volume bound give a
radius-independent Riesz estimate for the actual normalized average.
The averaging measure and the Haar measure may differ. -/
theorem abs_sub_weighted_chart_average_le_volumeSegment
    (ν η : Measure E) [IsAddHaarMeasure ν] [SFinite ν]
    (n : ℕ) (hn : 0 < n) (hdim : Module.finrank ℝ E = n + 1)
    (z : E → ℝ) (hz : ContDiff ℝ 1 z) (x y : E) {r W D : ℝ}
    (hr : 0 < r) (hW : 0 ≤ W) (hD : 0 < D) (hy : y ∈ ball x r)
    (hzη : IntegrableOn z (ball x r) η)
    (hdom : η.restrict (ball x r) ≤ ENNReal.ofReal W • ν.restrict (ball x r))
    (hmass : D * r ^ (n + 1) ≤ η.real (ball x r)) :
    ENNReal.ofReal |z y - (∫ v in ball x r, z v ∂η) / η.real (ball x r)| ≤
      ENNReal.ofReal (W * 2 ^ (n + 1) / ((n + 1 : ℝ) * D)) *
        (∫⁻ v, ENNReal.ofReal ‖fderiv ℝ z v‖ * volumeSegmentKernel n r v y ∂ν) := by
  let B := ball x r
  let m := η.real B
  have h_m : 0 < m := (mul_pos hD (pow_pos hr _)).trans_le hmass
  have h_dim_pos : 0 < Module.finrank ℝ E := by omega
  have h_chart := lintegral_abs_deviation_near_center_le_riesz ν hr h_dim_pos z hz x y hy
  rw [hdim, Nat.add_sub_cancel, setLIntegral_chart_riesz_eq_volumeSegment ν _ n hn y r] at h_chart
  simp only [Nat.cast_add, Nat.cast_one] at h_chart
  have h_dev : (∫⁻ v in B, ENNReal.ofReal |z v - z y| ∂η) ≤
      ENNReal.ofReal W * ∫⁻ v in B, ENNReal.ofReal |z v - z y| ∂ν := by
    exact (lintegral_mono' hdom le_rfl).trans_eq (lintegral_smul_measure _ _)
  have h_coeff : ENNReal.ofReal (1 / m) *
        (ENNReal.ofReal W * ENNReal.ofReal ((2 * r) ^ (n + 1) / (n + 1 : ℝ))) ≤
      ENNReal.ofReal (W * 2 ^ (n + 1) / ((n + 1 : ℝ) * D)) := by
    have h_cmp : 1 / m ≤ 1 / (D * r ^ (n + 1)) := one_div_le_one_div_of_le (by positivity) hmass
    apply (mul_le_mul_left (ENNReal.ofReal_le_ofReal h_cmp) _).trans
    rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (by positivity), mul_pow]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    field_simp [hD.ne', hr.ne']
    <;> ring
  refine (ofReal_abs_sub_average_le_setLIntegral η B h_m z hzη y).trans ?_
  calc
    _ ≤ ENNReal.ofReal (1 / m) * (ENNReal.ofReal W *
        (ENNReal.ofReal ((2 * r) ^ (n + 1) / (n + 1 : ℝ)) *
          ∫⁻ v, ENNReal.ofReal ‖fderiv ℝ z v‖ * volumeSegmentKernel n r v y ∂ν)) := by
        exact mul_le_mul_right (h_dev.trans (mul_le_mul_right h_chart _)) _
    _ ≤ _ := by
      rw [← mul_assoc (ENNReal.ofReal W), ← mul_assoc]
      exact mul_le_mul_left h_coeff _

end YauGap.Sampling
