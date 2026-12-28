module

public import YauGap.Sampling.LocalPositiveHolder
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Two-measure Schur and mixed projected-gradient kernel estimate

Both estimates concern literal integrals. In the mixed estimate the second
factor can depend on the volume point and the source point simultaneously.
This retains the projected gradient in the actual joint integral instead of
replacing it by an ambient supremum. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YauGap.Rotation

open Sampling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A genuine weighted Cauchy--Schwarz estimate, including zero mass. -/
theorem root_wedge_weighted_sq (μ : Measure Y) (k a : Y → ℝ≥0∞)
    (hk : Measurable k) (ha : Measurable a) :
    (∫⁻ y, k y * a y ∂μ)^2 ≤
      (∫⁻ y, k y ∂μ) * (∫⁻ y, k y * a y ^ 2 ∂μ) := by
  have h := local_weighted_holder_two μ (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num) k (fun y => k y*a y^2)
    hk.aemeasurable (hk.mul (ha.pow_const 2)).aemeasurable
  have he (y : Y) : k y ^ (1 / 2 : ℝ) * (k y * a y ^ 2) ^ (1 / 2 : ℝ) = k y * a y := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [←ENNReal.rpow_natCast, ←ENNReal.rpow_mul, show ((2:ℕ):ℝ)*(1/2)=1 by norm_num, ENNReal.rpow_one]
    rw [←mul_assoc, ←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1/2:ℝ)+1/2=1 by norm_num, ENNReal.rpow_one]
  simp_rw [he] at h
  calc
    _ ≤ ((∫⁻ y,k y ∂μ)^(1/2:ℝ)*(∫⁻ y,k y*a y^2∂μ)^(1/2:ℝ))^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [mul_pow, ←ENNReal.rpow_natCast, ←ENNReal.rpow_natCast,
      ←ENNReal.rpow_mul, ←ENNReal.rpow_mul, show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]

/-- The actual projected pair integral, with a separate output measure. -/
theorem root_wedge_mixed_sq (μ : Measure Y) [SFinite μ] (ν : Measure X) [SFinite ν]
    (k a : X → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (ha : Measurable (Function.uncurry a)) (B : ℝ≥0∞)
    (hrow : ∀ x, (∫⁻ y, k x y ∂μ) ≤ B) :
    (∫⁻ x, (∫⁻ y, k x y * a x y ∂μ)^2 ∂ν) ≤
      B * (∫⁻ y, ∫⁻ x, k x y * a x y ^ 2 ∂ν ∂μ) := by
  have hprod : Measurable (fun p : X×Y => k p.1 p.2 * a p.1 p.2^2) := hk.mul (ha.pow_const 2)
  calc
    _ ≤ ∫⁻ x, B * (∫⁻ y, k x y * a x y ^ 2 ∂μ) ∂ν := by
      apply lintegral_mono
      intro x
      exact (root_wedge_weighted_sq μ (k x) (a x)
        (hk.comp (measurable_const.prodMk measurable_id)) (ha.comp (measurable_const.prodMk measurable_id))).trans
        (mul_le_mul_left (hrow x) _)
    _ = B * (∫⁻ x, ∫⁻ y, k x y * a x y ^ 2 ∂μ ∂ν) :=
      lintegral_const_mul _ hprod.lintegral_prod_right'
    _ = _ := by rw [lintegral_lintegral_swap hprod.aemeasurable]

/-- Actual surface-to-volume Schur bound with unequal row and column bounds. -/
theorem root_wedge_schur_sq (μ : Measure Y) [SFinite μ] (ν : Measure X) [SFinite ν]
    (k : X → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (a : Y → ℝ≥0∞) (ha : Measurable a) (B C : ℝ≥0∞)
    (hrow : ∀ x, (∫⁻ y, k x y ∂μ) ≤ B)
    (hcol : ∀ y, (∫⁻ x, k x y ∂ν) ≤ C) :
    (∫⁻ x, (∫⁻ y, k x y * a y ∂μ)^2 ∂ν) ≤ B*C*(∫⁻ y, a y^2 ∂μ) := by
  refine (root_wedge_mixed_sq μ ν k (fun _ y => a y) hk (ha.comp measurable_snd) B hrow).trans ?_
  calc
    _ = B*(∫⁻ y,(∫⁻ x,k x y ∂ν)*a y^2∂μ) := by
      congr 1
      apply lintegral_congr
      intro y
      exact lintegral_mul_const _ (hk.comp (measurable_id.prodMk measurable_const))
    _ ≤ B*(∫⁻ y,C*a y^2∂μ) := by gcongr; exact hcol y
    _ = _ := by rw [lintegral_const_mul _ (ha.pow_const 2), mul_assoc]

end YauGap.Rotation
