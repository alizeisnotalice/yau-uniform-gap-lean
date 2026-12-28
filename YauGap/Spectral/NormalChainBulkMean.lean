module

public import YauGap.Spectral.NormalChainLocal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Set

namespace YauGap.Spectral

variable {S : Type*} [MeasurableSpace S]

/-- Centering on the moving area probability controls the otherwise
unfixed volume mean. The Poincaré estimate and uniform trace for the
volume-mean-zero function give the full bulk L² estimate. -/
theorem normal_chain_bulk_mean_bound (ν τ : Measure S) [IsFiniteMeasure ν] [IsProbabilityMeasure τ]
    (v : S → ℝ) (hV : MemLp v 2 ν) (hT : MemLp v 2 τ)
    (hCenter : (∫ x, v x ∂τ) = 0) (c P K energy : ℝ)
    (hMean : (∫ x, v x ∂ν) = ν.real univ * c)
    (hPoincare : (∫ x, (v x-c)^2 ∂ν) ≤ P * energy)
    (hTrace : (∫ x, (v x-c)^2 ∂τ) ≤ K * energy) :
    (∫ x, (v x)^2 ∂ν) ≤ (P + ν.real univ * K) * energy := by
  have hτ : τ.real univ = 1 := by simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hDiffInt : (∫ x, v x - c ∂τ) = -c := by
    rw [integral_sub (hT.integrable (by norm_num)) (integrable_const c),
      integral_const, smul_eq_mul, hτ, one_mul, hCenter, zero_sub]
  have hDiff2 : MemLp (fun x => v x-c) 2 τ := hT.sub (memLp_const c)
  have hEq := normal_chain_mean_square_decomposition τ (fun x => v x-c) hDiff2 (-c)
    (by simpa only [hτ, one_mul] using hDiffInt)
  simp only [sub_neg_eq_add, sub_add_cancel, hτ, one_mul, neg_sq] at hEq
  have hC : c^2 ≤ K * energy := by
    have h0 : 0 ≤ ∫ x, (v x)^2 ∂τ := integral_nonneg (fun _ => sq_nonneg _)
    linarith
  rw [normal_chain_mean_square_decomposition ν v hV c hMean]
  calc
    _ ≤ P * energy + ν.real univ * (K * energy) :=
      add_le_add hPoincare (mul_le_mul_of_nonneg_left hC measureReal_nonneg)
    _ = _ := by ring

end YauGap.Spectral
