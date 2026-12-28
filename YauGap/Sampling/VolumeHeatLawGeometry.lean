module

public import YauGap.Sampling.VolumeHeatAverage
public import YauGap.Sampling.VolumeHeatBarrier

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The intrinsic heat barrier passes to the normalized evolved law,
with its explicit dimension-only growth constant. -/
theorem volumeHeatAverage_ball_le_spread_barrier
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hB : MeasurableSet B) (hmass : 0 < μ B) {n : ℕ} (hn : 0 < n)
    {r ρ : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1) (hρ : 0 < ρ) (x : X)
    (h_comparison : ∀ y ∈ B,
      κ y (ball x ρ) ≤ ENNReal.ofReal (volumeHeatBarrier n ρ (r ^ 2) (dist y x ^ 2))) :
    volumeHeatAverage κ μ B (ball x ρ) ≤
      ENNReal.ofReal (Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * (ρ / r) ^ n) := by
  apply volumeHeatAverage_mass_le_of_kernel_bound κ μ B hB _ measurableSet_ball hmass
  intro y hy
  exact (h_comparison y hy).trans
    (ENNReal.ofReal_le_ofReal (volumeHeatBarrier_at_square_le hn hρ hr hrsmall (sq_nonneg _)))

/-- The heat spread estimate combined with support of the original
restriction on a `3r` ball gives the effective trace probability at
least half its mass inside the `Cr` ball. -/
theorem volumeHeatAverage_real_ball_ge_half_of_spread
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hB : MeasurableSet B) (hmass : 0 < μ B) (x : X) (n : ℕ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C) (hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2)
    (h_support : B ⊆ closedBall x (3 * r))
    (h_spread : ∀ᵐ y ∂μ.restrict B, (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ y) ≤
      ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * r ^ 2)) :
    1 / 2 ≤ (volumeHeatAverage κ μ B).real (ball x (C * r)) := by
  letI : IsProbabilityMeasure (volumeHeatAverage κ μ B) :=
    volumeHeatAverage_isProbabilityMeasure κ μ B hmass
  apply probability_real_ball_mass_ge_half_of_second_moment _ x (mul_pos hC hr)
  have hg : Measurable (fun v => ENNReal.ofReal (dist v x ^ 2)) :=
    ((measurable_id.dist measurable_const).pow_const _).ennreal_ofReal
  have h_support_point (y : X) (hy : y ∈ B) :
      dist y x ^ 2 + 2 * (n : ℝ) * r ^ 2 ≤ (C * r) ^ 2 / 2 := by
    have h_dist : dist y x ≤ 3 * r := mem_closedBall.1 (h_support hy)
    have h_sq := pow_le_pow_left₀ dist_nonneg h_dist 2
    have h_choose := mul_le_mul_of_nonneg_right hChoose (sq_nonneg r)
    nlinarith
  have h_m : 0 < μ.real B := ENNReal.toReal_pos hmass.ne' (measure_ne_top μ B)
  rw [lintegral_volumeHeatAverage κ μ B hmass _ hg]
  calc
    _ ≤ ENNReal.ofReal (1 / μ.real B) *
        (∫⁻ _ in B, ENNReal.ofReal ((C * r) ^ 2 / 2) ∂μ) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB, h_spread] with y hy h_y
      exact h_y.trans (ENNReal.ofReal_le_ofReal (h_support_point y hy))
    _ = ENNReal.ofReal ((C * r) ^ 2 / 2) := by
      rw [setLIntegral_const, one_div, ENNReal.ofReal_inv_of_pos h_m,
        show ENNReal.ofReal (μ.real B) = μ B from ENNReal.ofReal_toReal (measure_ne_top μ B),
        mul_comm _ (μ B), ← mul_assoc, ENNReal.inv_mul_cancel hmass.ne' (measure_ne_top μ B), one_mul]
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, one_div, div_eq_mul_inv]

end YauGap.Sampling
