module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # From the regular Hessian energy to the coordinate directional energy -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

/-- A positive lower bound for the metric density transfers vanishing
weighted square energy to Lebesgue square energy. -/
theorem integral_sq_tendsto_zero_of_density_ge {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} {R J : ℕ → X → ℝ} {c : ℝ} (hc : 0 < c)
    (hJ : ∀ᶠ i in atTop, ∀ᵐ x ∂(μ i), c ≤ J i x)
    (hI : ∀ᶠ i in atTop, Integrable (fun x => R i x ^ 2 * J i x) (μ i))
    (hR : Tendsto (fun i => ∫ x, R i x ^ 2 * J i x ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, R i x ^ 2 ∂μ i) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun i => c⁻¹ * (∫ x, R i x ^ 2 * J i x ∂μ i))
  · exact Eventually.of_forall fun i => integral_nonneg fun x => sq_nonneg _
  · filter_upwards [hJ, hI] with i hi hfi
    have hine : (∫ x, c * R i x ^ 2 ∂μ i) ≤ ∫ x, R i x ^ 2 * J i x ∂μ i := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg hc.le (sq_nonneg _)) hfi
      filter_upwards [hi] with x hx
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    rw [integral_const_mul] at hine
    simpa only [div_eq_mul_inv, mul_comm c⁻¹] using (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hine)
  · simpa using hR.const_mul c⁻¹

/-- A finite weighted squared norm with positive density gives the
ordinary (L^2) condition for the regular coefficient. -/
theorem memLp_two_of_integrable_sq_mul_density {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {R J : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hR : AEStronglyMeasurable R μ) (hJ : ∀ᵐ x ∂μ, c ≤ J x)
    (hI : Integrable (fun x => R x ^ 2 * J x) μ) : MemLp R 2 μ := by
  apply (integrable_norm_rpow_iff hR (p := 2) (by norm_num) (by simp)).mp
  apply ((hI.const_mul c⁻¹).mono' (by fun_prop))
  filter_upwards [hJ] with x hx
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, abs_of_nonneg (sq_nonneg (R x))]
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

/-- Testing a regular Hessian on a fixed direction only changes its
squared-energy bound by a factor of the fourth power of the direction
length. -/
theorem integral_directional_sq_tendsto_zero
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℕ → Measure X} {H : ℕ → X → (E [×2]→L[ℝ] ℝ)}
    (hH : ∀ᶠ i in atTop, Integrable (fun x => ‖H i x‖ ^ 2) (μ i))
    (hH₀ : Tendsto (fun i => ∫ x, ‖H i x‖ ^ 2 ∂μ i) atTop (𝓝 0)) (v : E) :
    Tendsto (fun i => ∫ x, H i x ![v, v] ^ 2 ∂μ i) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun i => ‖v‖ ^ 4 * (∫ x, ‖H i x‖ ^ 2 ∂μ i))
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [hH] with i hi
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul (‖v‖ ^ 4))
    refine ae_of_all _ ?_
    intro x
    have hh : |H i x ![v, v]| ≤ ‖H i x‖ * ‖v‖ ^ 2 := by
      simpa [Real.norm_eq_abs, Fin.prod_univ_two, pow_two] using (H i x).le_opNorm ![v, v]
    calc
      _ = |H i x ![v, v]| ^ 2 := (sq_abs _).symm
      _ ≤ (‖H i x‖ * ‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = _ := by ring
  · simpa using hH₀.const_mul (‖v‖ ^ 4)

end YauGap.Limit
