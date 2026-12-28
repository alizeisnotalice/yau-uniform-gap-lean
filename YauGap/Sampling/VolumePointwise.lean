module

public import YauGap.Sampling.VolumeHeat

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Set
open scoped ENNReal

/-- The pointwise input for the volume budget follows from the two
oscillation estimates and the normalized heat moment. The inverse mass
factor remains explicit, even for arbitrarily small positive mass. -/
theorem pointwise_volume_input_of_heat_local_moment
    {X : Type*} [MeasurableSpace X] (ν μ : Measure X) [IsFiniteMeasure ν]
    (S B : Set X) (z : X → ℝ) (hz : Measurable z) (hzsq : Integrable (fun y => z y ^ 2) ν)
    (hm : 1 / 2 ≤ ν.real S) (x : X) (trace heat : X → ℝ≥0∞)
    {r a b G average : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hcenter : |z x - average| ≤ a * r * Real.sqrt G)
    (hoscInt : IntegrableOn (fun y => |z y - average|) S ν)
    (hosc : (∫ y in S, |z y - average| ∂ν) ≤ b * r * Real.sqrt G)
    (hmoment : (∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂ν) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) *
        (∫⁻ y in B, trace y + heat y ∂μ)) :
    ENNReal.ofReal (z x ^ 2) ≤ ENNReal.ofReal (3 * a ^ 2 + 12 * b ^ 2) *
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal G +
      (12 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) *
        (∫⁻ y in B, trace y + heat y ∂μ) := by
  have hpoint := pointwise_square_le_from_heat_oscillations ν S z hz hzsq hm x
    (by positivity : 0 ≤ a * r * Real.sqrt G) (by positivity : 0 ≤ b * r * Real.sqrt G)
    hcenter hoscInt hosc
  have hGsq := Real.sq_sqrt hG
  have hpoint' : z x ^ 2 ≤ (3 * a ^ 2 + 12 * b ^ 2) * r ^ 2 * G +
      6 * (∫ y, z y ^ 2 ∂ν) := by
    rw [mul_pow, mul_pow, hGsq, mul_pow, mul_pow, hGsq] at hpoint
    convert hpoint using 1
    ring
  have hsq : 0 ≤ᵐ[ν] (fun y => z y ^ 2) := ae_of_all _ (fun _ => sq_nonneg _)
  have hfin := (hasFiniteIntegral_iff_ofReal hsq).1 hzsq.hasFiniteIntegral
  have hmoment' : ENNReal.ofReal (∫ y, z y ^ 2 ∂ν) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) * ∫⁻ y in B, trace y + heat y ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae hsq hzsq.aestronglyMeasurable,
      ENNReal.ofReal_toReal hfin.ne]
    exact hmoment
  have hT : 0 ≤ ∫ y, z y ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have h := ENNReal.ofReal_le_ofReal hpoint'
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat] at h
  refine h.trans ?_
  calc
    ENNReal.ofReal (3 * a ^ 2 + 12 * b ^ 2) * ENNReal.ofReal (r ^ 2) * ENNReal.ofReal G +
        6 * ENNReal.ofReal (∫ y, z y ^ 2 ∂ν) ≤
      ENNReal.ofReal (3 * a ^ 2 + 12 * b ^ 2) * ENNReal.ofReal (r ^ 2) * ENNReal.ofReal G +
        6 * (2 * ENNReal.ofReal (1 / μ.real B) * ∫⁻ y in B, trace y + heat y ∂μ) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc (6 : ℝ≥0∞), ← mul_assoc (6 : ℝ≥0∞)]
      norm_num

end YauGap.Sampling
