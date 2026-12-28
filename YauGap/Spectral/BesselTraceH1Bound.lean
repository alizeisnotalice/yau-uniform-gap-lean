module

public import YauGap.Spectral.BesselTraceH1
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace LineDeriv SchwartzMap

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact first-order coordinate energy is controlled by the
squared operator norm of the actual derivative. -/
theorem bessel_trace_schwartz_energy_one_le (u : 𝓢(E, ℂ)) :
    besselTraceSchwartzEnergy 1 u ≤ (∫⁻ x, ENNReal.ofReal (‖u x‖^2)) +
      (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (((2 * Real.pi)^2)⁻¹) *
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (u : E → ℂ) x‖^2) := by
  classical
  let m := Module.finrank ℝ E
  let e := stdOrthonormalBasis ℝ E
  let c : ℝ := ((2*Real.pi)^2)⁻¹
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let d (j : Fin m) : 𝓢(E, ℂ) := ∂_{e j} u
  have hOf (f : 𝓢(E, ℂ)) : ENNReal.ofReal (∫ x, ‖f x‖^2) = ∫⁻ x, ENNReal.ofReal (‖f x‖^2) :=
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
        (f.memLp 2 (by simp))) (ae_of_all _ fun _ => sq_nonneg _)
  have hDeriv (j : Fin m) (x : E) : ‖d j x‖ ≤ ‖fderiv ℝ (u : E → ℂ) x‖ := by
    dsimp only [d]
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (u : E → ℂ) x) (e j)).trans_eq
      (by rw [e.orthonormal.norm_eq_one j, mul_one])
  have hIntD (j : Fin m) : 0 ≤ ∫ x, ‖d j x‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hD : ENNReal.ofReal (∑ j, ∫ x, ‖d j x‖^2) ≤
      (m : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (u : E → ℂ) x‖^2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hIntD j)]
    simp_rw [hOf (d _)]
    calc
      _ ≤ ∑ _ : Fin m, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (u : E → ℂ) x‖^2) :=
        Finset.sum_le_sum fun j _ =>
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg (d j x)) (hDeriv j x) 2)
      _ = _ := by simp [nsmul_eq_mul]
  rw [bessel_trace_schwartz_energy_one e u]
  change ENNReal.ofReal ((∫ x, ‖u x‖^2) + c * ∑ j, ∫ x, ‖d j x‖^2) ≤ _
  rw [ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hc (Finset.sum_nonneg fun j _ => hIntD j)), hOf u, ENNReal.ofReal_mul hc]
  apply add_le_add le_rfl
  refine (mul_le_mul_right hD (ENNReal.ofReal c)).trans_eq ?_
  dsimp only [c, m]
  ac_rfl

end YauGap.Spectral
