module

public import YauGap.Spectral.BesselTraceMovingContinuous
public import YauGap.Spectral.BesselTraceMovingBound
public import YauGap.Spectral.BesselTraceTensor

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal ContDiff MeasureTheory Topology InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual moving trace of continuous profiles with true spherical
L² small discrepancy and smooth approximation of bounded tangent jets.
The exceptional sets and their mass come from the radial tensor
distribution, not an assumed growth bound for the moving measures. -/
theorem bessel_trace_moving_continuous_of_bound (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ E = (n+1)+1)
    (η ξ : ℕ → Measure (BesselTraceSphere E)) [∀ i, IsFiniteMeasure (η i)] [∀ i, IsFiniteMeasure (ξ i)]
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hη : ∀ i, η i univ ≤ ENNReal.ofReal M) (hξ : ∀ i, ξ i univ ≤ ENNReal.ofReal N)
    (D : ∀ i x, BesselTraceRadialBound (η i) (ξ i) n x)
    (u : ℕ → E → ℝ) (v : E → ℝ) (hu : ∀ i, Continuous (u i)) (hv : Continuous v)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hClose : Tendsto (fun i => ∫⁻ x in sphere (0 : E) 1,
      ENNReal.ofReal (‖u i x-v x‖^2) ∂(μHE[n+1] : Measure E)) atTop (𝓝 0))
    (hApprox : ∀ i, ∃ f : ℕ → E → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
      Tendsto (fun j => ∫⁻ x in sphere (0 : E) 1,
        ENNReal.ofReal (‖f j x-(u i x-v x)‖^2) ∂(μHE[n+1] : Measure E)) atTop (𝓝 0) ∧
      (∀ j, (∫⁻ x in sphere (0 : E) 1,
        ENNReal.ofReal (‖f j x‖^2 + ‖Sampling.sphereVolumeGradient (f j) x‖^2) ∂(μHE[n+1] : Measure E)) ≤ B)) :
    MovingInMeasure η (fun i x => u i x.val) (fun x => v x.val) := by
  let β : ℝ := 3/4
  have hβ₀ : 1/2 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  obtain ⟨C, A, hC, hA, hTrace⟩ := bessel_trace_continuous_atlas n hn hDim hβ₀ hβ₁
  let d (i : ℕ) := ∫⁻ x in sphere (0 : E) 1, ENNReal.ofReal (‖u i x-v x‖^2) ∂(μHE[n+1] : Measure E)
  let e (i : ℕ) := (d i)^(1-β) * (d i+A*B)^β
  have hD₀ : Tendsto (fun i => (d i)^(1-β)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (sub_pos.mpr hβ₁)] using hClose.ennrpow_const (1-β)
  have hD₁ : Tendsto (fun i => (d i+A*B)^β) atTop (𝓝 ((A*B)^β)) := by
    have h := (hClose.add (tendsto_const_nhds (x := A*B))).ennrpow_const β
    simpa only [zero_add] using h
  have he : Tendsto e atTop (𝓝 0) := by
    have hAB : (A*B)^β ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num [β]) (ENNReal.mul_ne_top hA hB)
    simpa only [zero_mul] using ENNReal.Tendsto.mul hD₀ (Or.inr hAB) hD₁ (Or.inr ENNReal.zero_ne_top)
  refine bessel_trace_moving_from_uniform_of_bound η ξ n M N hM hN hη hξ D
    (fun i x => u i x.val) (fun x => v x.val)
    (fun i => ((hu i).comp continuous_subtypeVal).measurable)
    ((hv.comp continuous_subtypeVal).measurable) e he C hC (fun i μ K hK hBall => ?_)
  obtain ⟨f, hf, hLim, hEn⟩ := hApprox i
  have H := hTrace μ K hK hBall (fun x => u i x-v x) ((hu i).sub hv) f hf hLim B hEn
  simpa only [Real.dist_eq, Real.norm_eq_abs, e, d, mul_assoc] using H

end YauGap.Spectral
