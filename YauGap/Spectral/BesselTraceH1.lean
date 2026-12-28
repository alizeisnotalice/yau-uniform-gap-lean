module

public import YauGap.Spectral.BesselTraceSobolev

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinate Bessel energy at order one is the physical (L^2)
energy plus the squared directional derivative energies, in the Fourier
normalization used by the Bessel potential. -/
theorem bessel_trace_schwartz_energy_one {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (u : 𝓢(E, ℂ)) :
    besselTraceSchwartzEnergy 1 u = ENNReal.ofReal
      ((∫ x, ‖u x‖^2) + ((2 * Real.pi)^2)⁻¹ *
        ∑ j, ∫ x, ‖(fderiv ℝ (u : E → ℂ) x) (e j)‖^2) := by
  classical
  let c : ℝ := (2 * Real.pi)^2
  let d (j : ι) : 𝓢(E, ℂ) := ∂_{e j} u
  have hc : 0 < c := by dsimp only [c]; positivity
  have hInt (f : 𝓢(E, ℂ)) : Integrable (fun x => ‖f x‖^2) :=
    (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
      (f.memLp 2 (by simp))
  have hIntD : Integrable (fun x => ∑ j, ‖𝓕 (d j) x‖^2) :=
    integrable_finsetSum _ (fun j _ => hInt (𝓕 (d j)))
  have hFourier (j : ι) (x : E) :
      ‖𝓕 (d j) x‖^2 = c * (‖⟪x, e j⟫_ℝ‖^2 * ‖𝓕 u x‖^2) := by
    have hg : (fun z : E => ⟪z, e j⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e j)).hasTemperateGrowth
    rw [show 𝓕 (d j) = (2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun z : E => ⟪z, e j⟫_ℝ) (𝓕 u) from
      SchwartzMap.fourier_lineDerivOp_eq u (e j)]
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Real.norm_of_nonneg Real.pi_pos.le]
    dsimp only [c]
    ring
  have hPt (x : E) : (1 + ‖x‖^2) * ‖𝓕 u x‖^2 =
      ‖𝓕 u x‖^2 + c⁻¹ * ∑ j, ‖𝓕 (d j) x‖^2 := by
    simp_rw [hFourier]
    rw [← Finset.mul_sum, ← Finset.sum_mul, e.sum_sq_norm_inner_left,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    ring
  unfold besselTraceSchwartzEnergy
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖𝓕 u x‖^2 + c⁻¹ * ∑ j, ‖𝓕 (d j) x‖^2) := by
      apply lintegral_congr
      intro x
      rw [ENNReal.rpow_one, ← ENNReal.ofReal_mul (by positivity), hPt]
    _ = _ := ?_
  have hD' : Integrable (fun x => c⁻¹ * ∑ j, ‖𝓕 (d j) x‖^2) := hIntD.const_mul _
  have hSum : Integrable (fun x => ‖𝓕 u x‖^2 + c⁻¹ * ∑ j, ‖𝓕 (d j) x‖^2) :=
    (hInt (𝓕 u)).add hD'
  rw [← ofReal_integral_eq_lintegral_ofReal hSum (ae_of_all _ fun x => by positivity)]
  congr 1
  rw [integral_add (hInt (𝓕 u)) hD', integral_const_mul,
    integral_finsetSum _ (fun j _ => hInt (𝓕 (d j))), SchwartzMap.integral_norm_sq_fourier]
  simp_rw [SchwartzMap.integral_norm_sq_fourier, d, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

end YauGap.Spectral
