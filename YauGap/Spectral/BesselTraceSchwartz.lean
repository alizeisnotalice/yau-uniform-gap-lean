module

public import YauGap.Spectral.BesselTraceFourierMix
public import YauGap.Spectral.BesselTraceOperator
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped Convolution ENNReal FourierTransform SchwartzMap Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Fourier weight defining the Euclidean Schwartz Sobolev norm. -/
noncomputable def besselTraceWeight (p : ℝ) (z : E) : ℂ :=
  Complex.ofReal ((1 + ‖z‖^2 : ℝ)^p)

noncomputable def besselTraceSchwartzData (p : ℝ) (u : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselTraceWeight p) u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bessel_trace_kernel_neg (p : ℝ) (z : E) :
    besselTraceKernel p (-z) = besselTraceKernel p z := by
  simp only [besselTraceKernel, besselTraceScaledHeat, besselTraceGaussian, norm_neg]

/-- Convolution with the true Bessel kernel inverts the positive-order
Bessel multiplier pointwise on Schwartz functions. -/
theorem bessel_trace_schwartz_kernel_convolution {p : ℝ} (hp : 0 < p) (u : 𝓢(E, ℂ)) :
    ((besselTraceSchwartzData p u : E → ℂ) ⋆[mul ℂ ℂ]
      (fun z : E => ((besselTraceKernel p z).toReal : ℂ))) = (u : E → ℂ) := by
  let f := besselTraceSchwartzData p u
  let J (z : E) := ((besselTraceKernel p z).toReal : ℂ)
  let F : E → ℂ := (f : E → ℂ) ⋆[mul ℂ ℂ] J
  have hTem : (besselTraceWeight p : E → ℂ).HasTemperateGrowth := by
    unfold besselTraceWeight
    fun_prop
  have hJ : Integrable J := (bessel_trace_kernel_integrable (E := E) hp).ofReal
  have hBound : BddAbove (range fun x => ‖f x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 f, by
      rintro _ ⟨x, rfl⟩
      exact SchwartzMap.norm_le_seminorm ℝ f x⟩
  have hCont : Continuous F :=
    hBound.continuous_convolution_left_of_integrable (mul ℂ ℂ) f.continuous hJ
  have hInt : Integrable F := f.integrable.integrable_convolution (mul ℂ ℂ) hJ
  have hFD (w : E) : 𝓕 (f : E → ℂ) w = besselTraceWeight p w * 𝓕 (u : E → ℂ) w := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    dsimp only [f, besselTraceSchwartzData]
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hTem, smul_eq_mul]
  have hFF : 𝓕 F = 𝓕 (u : E → ℂ) := by
    funext w
    have hPos : 0 < 1 + ‖w‖^2 := by positivity
    have hInv : besselTraceWeight p w * besselTraceWeight (-p) w = 1 := by
      simp only [besselTraceWeight, ← Complex.ofReal_mul,
        ← Real.rpow_add hPos, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
    rw [show 𝓕 F w = 𝓕 (f : E → ℂ) w * 𝓕 J w from
        Real.fourier_mul_convolution_eq f.integrable hJ w,
      hFD, show 𝓕 J w = besselTraceWeight (-p) w from bessel_trace_kernel_fourier hp w,
      mul_right_comm, hInv, one_mul]
  have hFI : Integrable (𝓕 F) := by
    rw [hFF, SchwartzMap.fourier_coe]
    exact (𝓕 u).integrable
  have hFInv := hCont.fourierInv_fourier_eq hInt hFI
  change F = (u : E → ℂ)
  rw [← hFInv, hFF, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- Taking the real part gives pointwise evaluation by the same ordinary
real potential used in the trace estimate. -/
theorem bessel_trace_schwartz_real_potential {β : ℝ} (hβ : 0 < β)
    (u : 𝓢(E, ℂ)) (x : E) :
    besselTracePotential β (fun y => (besselTraceSchwartzData (β / 2) u y).re) x = (u x).re := by
  let f := besselTraceSchwartzData (β / 2) u
  let J (z : E) := ((besselTraceKernel (β / 2) z).toReal : ℂ)
  have hp : 0 < β / 2 := div_pos hβ (by norm_num)
  have hJ : Integrable J := (bessel_trace_kernel_integrable (E := E) hp).ofReal
  have hConv := congrFun (bessel_trace_schwartz_kernel_convolution hp u) x
  change ((f : E → ℂ) ⋆[mul ℂ ℂ] J) x = u x at hConv
  rw [convolution_def] at hConv
  have hI : Integrable (fun y : E => f y * J (x - y)) := by
    have hBound : ∀ y, ‖f y‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := SchwartzMap.norm_le_seminorm ℝ f
    have hNorm : Integrable (fun y : E => SchwartzMap.seminorm ℝ 0 0 f * ‖J (x - y)‖) :=
      ((hJ.comp_sub_left x).norm).const_mul _
    refine hNorm.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (f.continuous.measurable.mul (Complex.measurable_ofReal.comp ((bessel_trace_kernel_measurable (β / 2)).ennreal_toReal.comp
        (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hBound y) (norm_nonneg (J (x-y)))
  have hRe := congrArg Complex.reCLM hConv
  change Complex.reCLM (∫ y : E, f y * J (x-y)) = (u x).re at hRe
  rw [← Complex.reCLM.integral_comp_comm hI] at hRe
  rw [besselTracePotential, ← hRe]
  apply integral_congr_ae
  filter_upwards with y
  change _ = (f y * J (x-y)).re
  dsimp only [J]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  rw [← neg_sub x y, bessel_trace_kernel_neg]

end YauGap.Spectral
