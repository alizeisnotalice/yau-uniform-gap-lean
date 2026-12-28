module

public import YauGap.Sampling.VolumeHeatCost
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

variable {X : Type*} [MeasurableSpace X]

/-- Updating an ambient extension on a trace-null set does not change
its heat quadratic form. Stationarity transports the same null set
through the kernel, so both entries may be replaced. -/
theorem stationary_heat_quadratic_congr_ae (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X X) [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ)
    {f g : X → ℝ} (h_eq : f =ᵐ[μ] g) :
    (∫ x, f x * (∫ y, f y ∂κ x) ∂μ) = ∫ x, g x * (∫ y, g y ∂κ x) ∂μ := by
  have h_eq' : f =ᵐ[κ ∘ₘ μ] g := by rwa [hstat]
  apply integral_congr_ae
  filter_upwards [h_eq, Measure.ae_ae_of_ae_comp h_eq'] with x hx hkernel
  rw [hx, integral_congr_ae hkernel]

/-- The weighted estimate passes to the limit of smooth approximants
preserving the trace. The ambient energy convergence is separate from
pointwise convergence of the functions. Fatou handles the singular
weight near points of small density radius. -/
theorem weighted_volume_cost_le_of_trace_preserving_approx
    (ν μ : Measure X) (S : Set X) (w : X → ℝ≥0∞) (hw : Measurable w)
    (h_wfin : ∀ x, w x ≠ ∞) (K : ℝ≥0∞) (hK : K ≠ ∞) (σ : ℝ)
    (z : X → ℝ) (approximant : ℕ → X → ℝ) (h_m : ∀ j, Measurable (approximant j))
    (h_trace : ∀ j, approximant j =ᵐ[μ] z)
    (h_lim : ∀ᵐ x ∂ν.restrict S, Tendsto (fun j => approximant j x) atTop (𝓝 (z x)))
    (ambient : ℕ → ℝ≥0∞) (Eambient Etrace : ℝ≥0∞)
    (h_energy : Tendsto ambient atTop (𝓝 Eambient))
    (h_bound : ∀ j, (∫⁻ x in S, w x * ENNReal.ofReal (approximant j x ^ 2) ∂ν) ≤
      K * (ENNReal.ofReal σ * ambient j + (∫⁻ y, ENNReal.ofReal (approximant j y ^ 2) ∂μ) + Etrace)) :
    (∫⁻ x in S, w x * ENNReal.ofReal (z x ^ 2) ∂ν) ≤
      K * (ENNReal.ofReal σ * Eambient + (∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂μ) + Etrace) := by
  let F (j : ℕ) (x : X) := w x * ENNReal.ofReal (approximant j x ^ 2)
  let T := ∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂μ
  have h_F (j : ℕ) : Measurable (F j) := hw.mul ((h_m j).pow_const _).ennreal_ofReal
  have h_rhs (j : ℕ) : (∫⁻ x in S, F j x ∂ν) ≤ K * (ENNReal.ofReal σ * ambient j + T + Etrace) := by
    have h_norm : (∫⁻ y, ENNReal.ofReal (approximant j y ^ 2) ∂μ) = T := by
      apply lintegral_congr_ae
      exact (h_trace j).mono (fun _ hy => congrArg (fun u : ℝ => ENNReal.ofReal (u ^ 2)) hy)
    simpa only [F, h_norm] using h_bound j
  have h_point : ∀ᵐ x ∂ν.restrict S,
      w x * ENNReal.ofReal (z x ^ 2) = liminf (fun j => F j x) atTop := by
    filter_upwards [h_lim] with x hx
    have h_pow := ENNReal.continuous_ofReal.tendsto _ |>.comp (hx.pow 2)
    have h_lim' : Tendsto (fun j => F j x) atTop (𝓝 (w x * ENNReal.ofReal (z x ^ 2))) :=
      ENNReal.Tendsto.const_mul h_pow (Or.inr (h_wfin x))
    exact h_lim'.liminf_eq.symm
  have h_rhs_lim : Tendsto (fun j => K * (ENNReal.ofReal σ * ambient j + T + Etrace)) atTop
      (𝓝 (K * (ENNReal.ofReal σ * Eambient + T + Etrace))) :=
    ENNReal.Tendsto.const_mul
      (((ENNReal.Tendsto.const_mul h_energy (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds).add
        tendsto_const_nhds) (Or.inr hK)
  calc
    _ = ∫⁻ x in S, liminf (fun j => F j x) atTop ∂ν := lintegral_congr_ae h_point
    _ ≤ liminf (fun j => ∫⁻ x in S, F j x ∂ν) atTop := lintegral_liminf_le h_F
    _ ≤ liminf (fun j => K * (ENNReal.ofReal σ * ambient j + T + Etrace)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall h_rhs)
    _ = _ := h_rhs_lim.liminf_eq

end YauGap.Sampling
