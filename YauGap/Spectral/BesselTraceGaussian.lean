module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rewrite a weighted sum of two squared distances using their exact
barycenter. -/
theorem bessel_trace_gaussian_complete_square (y z : E) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    a * ‖y‖^2 + b * ‖y - z‖^2 =
      (a + b) * ‖y - (b / (a + b)) • z‖^2 + (a*b/(a+b)) * ‖z‖^2 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (div_nonneg hb.le hab.le), mul_pow]
  field_simp [hab.ne']
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual Gaussian convolution in finite-dimensional real space. The
integration is over Euclidean volume and the center is translated using
Haar invariance. -/
theorem bessel_trace_gaussian_convolution (z : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y : E, Real.exp (-a * ‖y‖^2) * Real.exp (-b * ‖y - z‖^2)) =
      (Real.pi / (a + b)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(a*b/(a+b)) * ‖z‖^2) := by
  have hab : 0 < a + b := add_pos ha hb
  let z₀ : E := (b / (a + b)) • z
  have hPoint (y : E) : Real.exp (-a * ‖y‖^2) * Real.exp (-b * ‖y - z‖^2) =
      Real.exp (-(a + b) * ‖y - z₀‖^2) * Real.exp (-(a*b/(a+b)) * ‖z‖^2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h := bessel_trace_gaussian_complete_square y z ha hb
    change a * ‖y‖^2 + b * ‖y - z‖^2 = (a + b) * ‖y - z₀‖^2 + _ at h
    linarith only [h]
  simp_rw [hPoint]
  rw [integral_mul_const]
  simp_rw [show ∀ y : E, y - z₀ = y + -z₀ from fun y => sub_eq_add_neg y z₀]
  rw [integral_add_right_eq_self (fun y : E => Real.exp (-(a + b) * ‖y‖ ^ 2)) (-z₀)]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hab]

/-- The usual, volume-normalized Euclidean heat kernel, as a nonnegative
real-valued radial function of the displacement. -/
noncomputable def besselTraceGaussian (t : ℝ) (z : E) : ℝ :=
  (4 * Real.pi * t) ^ (-((Module.finrank ℝ E : ℝ) / 2)) * Real.exp (-‖z‖^2 / (4 * t))

/-- The product of two heat kernels, integrated over the intermediate
point, is the heat kernel at the sum of their positive times. -/
theorem bessel_trace_gaussian_semigroup (x z : E) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ y : E, besselTraceGaussian t (y - x) * besselTraceGaussian s (y - z)) =
      besselTraceGaussian (t + s) (x - z) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let a : ℝ := 1 / (4 * t)
  let b : ℝ := 1 / (4 * s)
  have hta : 0 < 4 * t := mul_pos (by norm_num) ht
  have hsb : 0 < 4 * s := mul_pos (by norm_num) hs
  have ha : 0 < a := one_div_pos.mpr hta
  have hb : 0 < b := one_div_pos.mpr hsb
  let C : ℝ := (4 * Real.pi * t)^(-d) * (4 * Real.pi * s)^(-d)
  have hShift : (∫ y : E, besselTraceGaussian t (y - x) * besselTraceGaussian s (y - z)) =
      ∫ y : E, besselTraceGaussian t y * besselTraceGaussian s (y - (z - x)) := by
    conv_rhs => rw [← integral_add_right_eq_self
      (fun y : E => besselTraceGaussian t y * besselTraceGaussian s (y - (z - x))) (-x)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
  have hFactor (y : E) : besselTraceGaussian t y * besselTraceGaussian s (y - (z - x)) =
      C * (Real.exp (-a * ‖y‖^2) * Real.exp (-b * ‖y - (z - x)‖^2)) := by
    have h₁ : -‖y‖^2 / (4 * t) = -a * ‖y‖^2 := by dsimp [a]; ring
    have h₂ : -‖y - (z - x)‖^2 / (4 * s) = -b * ‖y - (z - x)‖^2 := by dsimp [b]; ring
    simp only [besselTraceGaussian, C, d, h₁, h₂]
    ac_rfl
  rw [hShift]
  simp_rw [hFactor]
  rw [integral_const_mul, bessel_trace_gaussian_convolution (z - x) ha hb]
  have hRatio : a * b / (a + b) = 1 / (4 * (t + s)) := by
    dsimp only [a, b]
    field_simp [ht.ne', hs.ne', (add_pos ht hs).ne']
    ring
  have hBase : (Real.pi / (a + b)) / ((4 * Real.pi * t) * (4 * Real.pi * s)) =
      (4 * Real.pi * (t + s))⁻¹ := by
    dsimp only [a, b]
    field_simp [ht.ne', hs.ne', (add_pos ht hs).ne', Real.pi_pos.ne']
    ring
  have hC : C * (Real.pi / (a + b))^d = (4 * Real.pi * (t + s))^(-d) := by
    dsimp only [C]
    have hT : 0 ≤ 4 * Real.pi * t := by positivity
    have hS : 0 ≤ 4 * Real.pi * s := by positivity
    have hSum : 0 ≤ 4 * Real.pi * (t + s) := by positivity
    have hP : 0 ≤ Real.pi / (a + b) := by positivity
    rw [← Real.mul_rpow hT hS, Real.rpow_neg (mul_nonneg hT hS), mul_comm,
      ← div_eq_mul_inv, ← Real.div_rpow hP (mul_nonneg hT hS), hBase, Real.inv_rpow hSum,
      ← Real.rpow_neg hSum]
  change C * ((Real.pi / (a + b))^d * Real.exp (-(a*b/(a+b)) * ‖z - x‖^2)) = _
  rw [← mul_assoc, hC, hRatio, norm_sub_rev]
  unfold besselTraceGaussian
  congr 2
  ring

end YauGap.Spectral
