module

public import YauGap.Spectral.BesselTraceFourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def besselTraceTimeDensity (p : ℝ) (t : ℝ) (z : E) : ℝ :=
  besselTraceGaussian (t / (4 * Real.pi^2)) z * gammaPDFReal p 1 t

omit [FiniteDimensional ℝ E] in
private theorem bessel_trace_time_density_measurable (p : ℝ) :
    Measurable (uncurry (besselTraceTimeDensity p : ℝ → E → ℝ)) := by
  let T : ℝ × E → ℝ := fun q => q.1 / (4 * Real.pi^2)
  have hT : Measurable T := measurable_fst.div_const _
  unfold besselTraceTimeDensity besselTraceGaussian uncurry
  exact (((measurable_const.mul hT).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp measurable_snd).pow_const (2 : ℕ)).neg.div
        (measurable_const.mul hT)))).mul ((measurable_gammaPDFReal p 1).comp measurable_fst)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bessel_trace_gaussian_nonnegative {t : ℝ} (ht : 0 ≤ t) (z : E) :
    0 ≤ besselTraceGaussian t z := by
  unfold besselTraceGaussian
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

private theorem bessel_trace_time_density_nonneg {p : ℝ} (hp : 0 < p) (t : ℝ) (z : E) :
    0 ≤ besselTraceTimeDensity p t z := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg (bessel_trace_gaussian_nonnegative (div_nonneg ht (by positivity)) z)
      (gammaPDFReal_nonneg hp zero_lt_one t)
  · simp only [besselTraceTimeDensity, gammaPDFReal, ite_eq_right ht, mul_zero, le_refl]

private theorem bessel_trace_kernel_density_integral {p : ℝ} (hp : 0 < p) (z : E) :
    (besselTraceKernel p z).toReal = ∫ t, besselTraceTimeDensity p t z := by
  have hMeas : Measurable (fun t => besselTraceTimeDensity p t z) :=
    (bessel_trace_time_density_measurable p).comp (measurable_id.prodMk measurable_const)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t =>
    bessel_trace_time_density_nonneg hp t z) hMeas.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun t => by
    change ENNReal.ofReal (besselTraceGaussian (t / (4 * Real.pi^2)) z) *
      ENNReal.ofReal (gammaPDFReal p 1 t) =
        ENNReal.ofReal (besselTraceGaussian (t / (4 * Real.pi^2)) z * gammaPDFReal p 1 t)
    rw [mul_comm (besselTraceGaussian _ z),
      ENNReal.ofReal_mul (gammaPDFReal_nonneg hp zero_lt_one t), mul_comm]

private theorem bessel_trace_time_density_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (uncurry (besselTraceTimeDensity p : ℝ → E → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
  let H := besselTraceTimeDensity p (E := E)
  have hMeas := bessel_trace_time_density_measurable (E := E) p
  refine ⟨hMeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hNorm (v : ℝ × E) : ‖uncurry H v‖ₑ = ENNReal.ofReal (H v.1 v.2) :=
    Real.eNorm_eq_ofReal (bessel_trace_time_density_nonneg hp v.1 v.2)
  change (∫⁻ v, ‖uncurry H v‖ₑ ∂(volume : Measure ℝ).prod (volume : Measure E)) < ∞
  simp_rw [hNorm]
  have hm : Measurable (fun v : ℝ × E => ENNReal.ofReal (H v.1 v.2)) := hMeas.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  suffices hOne : (∫⁻ t : ℝ, ∫⁻ z : E, ENNReal.ofReal (H t z)) = 1 by
    rw [hOne]
    exact ENNReal.one_lt_top
  have hNZ : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  rw [← lintegral_gammaPDF_eq_one hp (show 0 < (1 : ℝ) from zero_lt_one)]
  apply lintegral_congr_ae
  filter_upwards [hNZ] with t ht
  by_cases hT : 0 < t
  · have htime : 0 < t / (4 * Real.pi^2) := by positivity
    let g (z : E) := besselTraceGaussian (t / (4 * Real.pi^2)) z
    have hEval : (∫ z : E, g z) = 1 := bessel_trace_gaussian_mass htime
    have hInt : Integrable g := by
      by_contra hNo
      rw [integral_undef hNo] at hEval
      exact zero_ne_one hEval
    have hD : 0 ≤ gammaPDFReal p 1 t := gammaPDFReal_nonneg hp zero_lt_one t
    have hg : Measurable g :=
      (((continuous_norm.measurable.pow_const (2 : ℕ)).neg.div_const _).exp).const_mul _
    simp_rw [H, besselTraceTimeDensity, ENNReal.ofReal_mul (bessel_trace_gaussian_nonnegative htime.le _)]
    change (∫⁻ z : E, ENNReal.ofReal (g z) * gammaPDF p 1 t) = _
    rw [lintegral_mul_const _ hg.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun z => bessel_trace_gaussian_nonnegative htime.le z),
      hEval, ENNReal.ofReal_one, one_mul]
  · have hNeg : t < 0 := lt_of_le_of_ne (le_of_not_gt hT) ht
    simp [H, besselTraceTimeDensity, gammaPDFReal, not_le.mpr hNeg, gammaPDF_of_neg hNeg]

/-- The gamma-mixed kernel is integrable as an ordinary real function. -/
theorem bessel_trace_kernel_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : E => (besselTraceKernel p z).toReal) := by
  have hInt := bessel_trace_time_density_integrable (E := E) hp
  have h : Integrable (fun z : E => ∫ t : ℝ, besselTraceTimeDensity p t z) :=
    hInt.integral_prod_right
  simpa only [bessel_trace_kernel_density_integral hp] using h

/-- The actual Euclidean kernel of order (2p) has Fourier transform
`(1 + ‖w‖²)^(-p)`, identifying the positive kernel with the
real Bessel multiplier. -/
theorem bessel_trace_kernel_fourier {p : ℝ} (hp : 0 < p) (w : E) :
    𝓕 (fun z : E => ((besselTraceKernel p z).toReal : ℂ)) w =
      Complex.ofReal ((1+‖w‖^2 : ℝ)^(-p)) := by
  let A (z : E) := Complex.exp (↑(-2 * Real.pi * ⟪z, w⟫_ℝ) * Complex.I)
  let H := besselTraceTimeDensity (E := E) p
  let F (t : ℝ) (z : E) := A z * (H t z : ℂ)
  have hInner : Measurable (fun z : E => ⟪z,w⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hA : Measurable A := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (hInner.const_mul _)).mul_const _)
  have hF : Measurable (uncurry F) := (hA.comp measurable_snd).mul
    (Complex.continuous_ofReal.measurable.comp (bessel_trace_time_density_measurable p))
  have hFI : Integrable (uncurry F) ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (bessel_trace_time_density_integrable (E := E) hp).mono hF.aestronglyMeasurable
      (ae_of_all _ fun q => by
        change ‖A q.2 * (H q.1 q.2 : ℂ)‖ ≤ ‖H q.1 q.2‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hMix :
      𝓕 (fun z : E => ((besselTraceKernel p z).toReal : ℂ)) w =
        ∫ z : E, ∫ t : ℝ, F t z := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change A z * ((besselTraceKernel p z).toReal : ℂ) = ∫ t : ℝ, F t z
      rw [bessel_trace_kernel_density_integral hp]
      have hCast : ((∫ t : ℝ, H t z : ℝ) : ℂ) = ∫ t : ℝ, (H t z : ℂ) :=
        integral_ofReal.symm
      rw [hCast, ← integral_const_mul]
  rw [hMix, ← integral_integral_swap hFI]
  have hPt : (fun t : ℝ => ∫ z : E, F t z) =ᵐ[(volume : Measure ℝ)]
      fun t => ((Real.exp (-t * ‖w‖^2) * gammaPDFReal p 1 t : ℝ) : ℂ) := by
    have hNZ : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
    filter_upwards [hNZ] with t ht
    by_cases hT : 0 < t
    · have hInt : (∫ z : E, F t z) =
          (𝓕 (fun z : E => (besselTraceGaussian (t / (4 * Real.pi^2)) z : ℂ)) w) *
            (gammaPDFReal p 1 t : ℂ) := by
        rw [Real.fourier_eq', ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun z => by
          simp only [F, H, besselTraceTimeDensity, A, Complex.ofReal_mul, smul_eq_mul, mul_assoc])
      rw [hInt, bessel_trace_fourier_heat w hT, Complex.ofReal_mul]
    · have hNeg : t < 0 := lt_of_le_of_ne (le_of_not_gt hT) ht
      simp [F, H, besselTraceTimeDensity, gammaPDFReal, not_le.mpr hNeg]
  rw [integral_congr_ae hPt]
  calc
    _ = ((∫ t : ℝ, Real.exp (-t * ‖w‖^2) * gammaPDFReal p 1 t : ℝ) : ℂ) := integral_ofReal
    _ = _ := congrArg Complex.ofReal (bessel_trace_gamma_laplace hp (sq_nonneg _))

end YauGap.Spectral
