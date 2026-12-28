module

public import YauGap.Spectral.BesselTraceHeat
public import YauGap.Spectral.BesselTraceKernel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive Bessel potential has the expected power away from its
diagonal, uniformly up to and including its bounded tail. -/
theorem bessel_trace_kernel_decay (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n + 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ z : E, 0 < ‖z‖ →
      besselTraceKernel β z ≤ D * ENNReal.ofReal (‖z‖^(2*β - ((n : ℝ) + 1))) := by
  let d : ℝ := ((n : ℝ) + 1) / 2
  let a : ℝ := d - β
  let C : ℝ := Real.pi^d / Real.Gamma β
  have hΓ := Real.Gamma_pos_of_pos hβ₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [d, a]; linarith
  have hC : 0 ≤ C := div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) hΓ.le
  let D : ℝ := C * (1 / Real.pi^2)^a * Real.Gamma a
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, fun z hz => ?_⟩
  let r := ‖z‖
  have hr : 0 < r := hz
  let b := Real.pi^2 * r^2
  have hb : 0 < b := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hz)
  let P (t : ℝ) := t^(-a - 1) * Real.exp (-(b / t))
  have hPm : Measurable P := (measurable_id.pow_const _).mul
    (Real.continuous_exp.measurable.comp ((measurable_const.div measurable_id).neg))
  have hP₀ : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] P :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
  have hPInt : IntegrableOn P (Ioi 0) := by
    by_contra hNo
    have hEval := bessel_trace_heat_majorant_integral ha hb
    change (∫ t in Ioi 0, P t) = _ at hEval
    rw [integral_undef hNo] at hEval
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hb) _) (Real.Gamma_pos_of_pos ha)).ne'
      hEval.symm
  have hR : (1 / b)^a = (1 / Real.pi^2)^a * r^(2*β - ((n : ℝ) + 1)) := by
    have hBase : 1 / b = (1 / Real.pi^2) * (r^2)⁻¹ := by
      simp only [b, one_div, mul_inv]
    have hrp : (r^2)^a = r^(2*a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    have hE : -(2*a) = 2*β - ((n : ℝ) + 1) := by dsimp [a, d]; ring
    rw [hBase, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (sq_nonneg _),
      hrp, ← Real.rpow_neg hr.le, hE]
  have hNeg : (∫⁻ t in (Ioi (0 : ℝ))ᶜ,
      besselTraceScaledHeat t z * gammaPDF β 1 t) = 0 := by
    have hNo : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi.compl,
      ae_restrict_of_ae hNo] with t ht ht₀
    have hNeg : t < 0 := lt_of_le_of_ne (le_of_not_gt ht) ht₀
    change besselTraceScaledHeat t z * gammaPDF β 1 t = 0
    rw [gammaPDF_of_neg hNeg, mul_zero]
  have hPoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      besselTraceScaledHeat t z * gammaPDF β 1 t ≤ ENNReal.ofReal C * ENNReal.ofReal (P t) := by
    have ht' : 0 < t := ht
    have hNorm : (Module.finrank ℝ E : ℝ) / 2 = d := by
      simp only [hDim, Nat.cast_add, Nat.cast_one, d]
    have hBase : 4 * Real.pi * (t / (4 * Real.pi^2)) = t / Real.pi := by
      field_simp [Real.pi_pos.ne'] <;> ring
    have hScale : -‖z‖^2 / (4 * (t / (4 * Real.pi^2))) = -(b / t) := by
      dsimp [b, r]
      field_simp [ht'.ne', Real.pi_pos.ne'] <;> ring
    rw [besselTraceScaledHeat, besselTraceGaussian, hNorm, hBase, hScale,
      gammaPDF_of_nonneg ht'.le]
    simp only [Real.one_rpow, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.div_rpow ht'.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, div_inv_eq_mul]
    have hExp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hPow : t^(-d) * t^(β - 1) = t^(-a - 1) := by
      rw [← Real.rpow_add ht']
      congr 1
      dsimp [a]
      ring
    calc
      _ = Real.exp (-t) * (C * P t) := by
        dsimp [C, P]
        rw [← hPow]
        ring
      _ ≤ _ := by
        have hCP : 0 ≤ C * P t := mul_nonneg hC
          (mul_nonneg (Real.rpow_nonneg ht'.le _) (Real.exp_nonneg _))
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hExp hCP)
  calc
    _ = ∫⁻ t in Ioi 0, besselTraceScaledHeat t z * gammaPDF β 1 t := by
      rw [besselTraceKernel, ← lintegral_add_compl _ measurableSet_Ioi, hNeg, add_zero]
    _ ≤ ENNReal.ofReal C * ∫⁻ t in Ioi 0, ENNReal.ofReal (P t) := by
      rw [← lintegral_const_mul _ hPm.ennreal_ofReal]
      exact setLIntegral_mono' measurableSet_Ioi hPoint
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hPInt hP₀]
      change ENNReal.ofReal C * ENNReal.ofReal (∫ t in Ioi 0, t^(-a - 1) * Real.exp (-(b / t))) = _
      rw [bessel_trace_heat_majorant_integral ha hb, hR, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (by dsimp [D]; positivity)]
      congr 1
      dsimp [D]
      ring

end YauGap.Spectral
