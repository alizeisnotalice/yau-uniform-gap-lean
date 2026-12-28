module

public import YauGap.Normalization.PrimitiveMass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Interval
open Filter MeasureTheory Set

namespace YauGap.Normalization

/-- Actual smooth finite-band primitive, flat near zero, with derivative at
least one on the prescribed signed band. Its derivative takes values in [0,1]. -/
theorem exists_valueBand_primitive {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ (φ : ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ ContDiff ℝ ∞ φ ∧
      (∀ y, |φ y| ≤ B) ∧ (∀ y, |y| ≤ c/2 → φ y=0) ∧
      (∀ y, 0 ≤ deriv φ y ∧ deriv φ y≤1) ∧
      (∀ y, c ≤ |y| → |y|≤C → 1≤deriv φ y) := by
  let g (y : ℝ) :=
    Real.smoothTransition ((y^2-(c/2)^2)/(c^2-(c/2)^2))*
    Real.smoothTransition (((2*C)^2-y^2)/((2*C)^2-C^2))
  have hCp : 0 < C := hc.trans_le hC
  have hd₁ : 0 < c^2-(c/2)^2 := by nlinarith [sq_pos_of_pos hc]
  have hd₂ : 0 < (2*C)^2-C^2 := by nlinarith [sq_pos_of_pos hCp]
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    fun_prop
  have hgp (y : ℝ) : 0 ≤ g y ∧ g y≤1 := by
    unfold g
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩
  have hnear (y : ℝ) (hy : |y|≤c/2) : g y=0 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hh
    unfold g
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hd₁.le),
      zero_mul]
  have hout (y : ℝ) (hy : 2*C≤|y|) : g y=0 := by
    have hh := pow_le_pow_left₀ (show 0≤2*C by positivity) hy 2
    rw [sq_abs] at hh
    unfold g
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hd₂.le),
      mul_zero]
  have hband (y : ℝ) (hy : c≤|y|) (hy' : |y|≤C) : g y=1 := by
    have h₁ := pow_le_pow_left₀ hc.le hy 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg y) hy' 2
    rw [sq_abs] at h₁ h₂
    unfold g
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd₁).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd₂).mpr (by linarith)),one_mul]
  have hcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro y hy
    change y ∈ Icc (-(2*C)) (2*C)
    apply abs_le.mp
    by_contra! h
    exact hy (hout y h.le)
  have hI : Integrable g := hg.continuous.integrable_of_hasCompactSupport hcs
  let φ (y : ℝ) := ∫ x in (0:ℝ)..y, g x
  have hd (y : ℝ) : HasDerivAt φ (g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun y => (hd y).differentiableAt, by rw [funext fun y => (hd y).deriv]; exact hg⟩
  let B := ∫ x, ‖g x‖
  refine ⟨φ,B,integral_nonneg fun _ => norm_nonneg _,hφ,fun y => ?_,fun y hy => ?_,fun y => ?_,fun y hy hy' => ?_⟩
  · change ‖φ y‖ ≤ _
    exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
      (setIntegral_le_integral hI.norm (Eventually.of_forall fun x => norm_nonneg (g x)))
  · unfold φ
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_,intervalIntegral.integral_zero]
    intro z hz
    apply hnear
    have hbound : -c/2≤z ∧ z≤c/2 := by
      have hy' := abs_le.mp hy
      rcases le_total 0 y with h | h
      · have hz' : 0≤z ∧ z≤y := by simpa only [uIcc_of_le h,mem_Icc] using hz
        constructor <;> linarith [hz'.1,hz'.2,hy'.1,hy'.2]
      · have hz' : y≤z ∧ z≤0 := by simpa only [uIcc_of_ge h,mem_Icc] using hz
        constructor <;> linarith [hz'.1,hz'.2,hy'.1,hy'.2]
    exact abs_le.mpr (by constructor <;> linarith [hbound.1,hbound.2])
  · rw [(hd y).deriv]
    exact hgp y
  · rw [(hd y).deriv,hband y hy hy']

end YauGap.Normalization
