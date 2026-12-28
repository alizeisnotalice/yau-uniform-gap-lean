module

public import YauGap.Spectral.BesselTraceKernel
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem bessel_trace_fourier_const_mul (c : ℂ) (f : E → ℂ) (w : E) :
    𝓕 (fun x => c * f x) w = c * 𝓕 f w := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [smul_eq_mul]; ring)

/-- The rescaled Gaussian has scalar Fourier multiplier
`exp (-t * ‖w‖²)` with the mathlib Fourier convention. -/
theorem bessel_trace_fourier_heat (w : E) {t : ℝ} (ht : 0 < t) :
    𝓕 (fun z : E => (besselTraceGaussian (t / (4 * Real.pi^2)) z : ℂ)) w =
      (Real.exp (-t * ‖w‖^2) : ℂ) := by
  let T : ℝ := t / (4 * Real.pi^2)
  let a : ℝ := 1 / (4 * T)
  let d : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let C : ℝ := (4 * Real.pi * T)^(-d)
  have hT : 0 < T := by dsimp [T]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hCBase : 0 < 4 * Real.pi * T := by positivity
  have hPoint (z : E) : (besselTraceGaussian T z : ℂ) =
      (C : ℂ) * Complex.exp (-(a : ℂ) * (‖z‖ : ℂ)^2) := by
    change (↑(C * Real.exp (-‖z‖^2 / (4 * T))) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    have hReal : -‖z‖^2 / (4*T) = -a * ‖z‖^2 := by dsimp [a]; ring
    exact_mod_cast hReal
  change 𝓕 (fun z : E => (besselTraceGaussian T z : ℂ)) w = _
  simp_rw [hPoint]
  rw [bessel_trace_fourier_const_mul, fourier_gaussian_innerProductSpace
    (show 0 < (a : ℂ).re by simpa only [Complex.ofReal_re])]
  have hD : (Module.finrank ℝ E / 2 : ℂ) = (d : ℂ) := by simp only [d, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hB : Real.pi / a = 4 * Real.pi * T := by
    simp only [a, div_one, div_div_eq_mul_div]
    ring
  have hExp : -Real.pi^2 * ‖w‖^2 / a = -t * ‖w‖^2 := by
    dsimp [a, T]
    field_simp [ht.ne', Real.pi_pos.ne'] <;> ring
  have hC : C * (Real.pi / a)^d = 1 := by
    rw [hB]
    dsimp only [C]
    rw [Real.rpow_neg hCBase.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hCBase _).ne']
  rw [hD, ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le),
    ← mul_assoc, ← Complex.ofReal_mul, hC, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
  congr 1
  exact_mod_cast hExp

/-- Correctly normalized real heat kernel has mass one. -/
theorem bessel_trace_gaussian_mass {t : ℝ} (ht : 0 < t) :
    (∫ z : E, besselTraceGaussian t z) = 1 := by
  let a : ℝ := 1 / (4 * t)
  let d : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hT : 0 < 4 * Real.pi * t := by positivity
  have hPoint (z : E) : besselTraceGaussian t z = (4 * Real.pi * t)^(-d) *
      Real.exp (-a * ‖z‖^2) := by
    unfold besselTraceGaussian
    congr 2
    dsimp [a]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  change (4 * Real.pi * t)^(-d) * (Real.pi / a)^d = 1
  have hB : Real.pi / a = 4 * Real.pi * t := by
    simp only [a, div_one, div_div_eq_mul_div]
    ring
  rw [hB, Real.rpow_neg hT.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hT _).ne']

/-- The Laplace transform of the normalized unit-rate Gamma time.
This identifies the time-mixed heat multiplier. -/
theorem bessel_trace_gamma_laplace {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (∫ t : ℝ, Real.exp (-t*q) * gammaPDFReal p 1 t) = (1+q)^(-p) := by
  let r : ℝ := 1+q
  let G (t : ℝ) := t^(p-1) * Real.exp (-(r*t))
  have hr : 0 < r := by dsimp [r]; positivity
  have hΓ := Real.Gamma_pos_of_pos hp
  have hEval : (∫ t in Ioi (0 : ℝ), G t) = (1/r)^p * Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr
  have hNo : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  have hPt : (fun t : ℝ => Real.exp (-t*q) * gammaPDFReal p 1 t) =ᵐ[(volume : Measure ℝ)]
      (Ioi (0 : ℝ)).indicator (fun t => (Real.Gamma p)⁻¹ * G t) := by
    filter_upwards [hNo] with t ht
    by_cases h : 0 < t
    · rw [indicator_of_mem h]
      simp only [gammaPDFReal, ite_eq_left h.le, Real.one_rpow, one_div, one_mul, G]
      rw [show Real.exp (-t*q) * ((Real.Gamma p)⁻¹ * t^(p-1) * Real.exp (-t)) =
        (Real.Gamma p)⁻¹ * (t^(p-1) * (Real.exp (-t*q) * Real.exp (-t))) by ring]
      rw [← Real.exp_add]
      congr 3
      dsimp [r]
      ring
    · have ht₀ : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
      rw [indicator_of_notMem h]
      simp only [gammaPDFReal, ite_eq_right (not_le.mpr ht₀), mul_zero]
  rw [integral_congr_ae hPt, integral_indicator measurableSet_Ioi, integral_const_mul, hEval]
  change (Real.Gamma p)⁻¹ * ((1/r)^p * Real.Gamma p) = r^(-p)
  rw [mul_comm ((1/r)^p), ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul, one_div,
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]

end YauGap.Spectral
