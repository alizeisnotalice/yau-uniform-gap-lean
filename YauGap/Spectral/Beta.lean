module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace YauGap.Spectral

/-- The integer Beta integral in the coordinate (z=t/(1-t)). -/
noncomputable def betaMoment (a b : ℕ) (z : ℝ) : ℝ := z^a / (1 + z)^(a + b + 2)

private noncomputable def betaCoord (t : ℝ) : ℝ := t / (1 - t)

private theorem betaCoord_inj : Set.InjOn betaCoord (Ioo 0 1) := by
  intro x hx y hy he
  have hx' : (1 - x) ≠ 0 := by linarith [hx.2]
  have hy' : (1 - y) ≠ 0 := by linarith [hy.2]
  have h := (div_eq_div_iff hx' hy').mp he
  linarith

private theorem betaCoord_image : betaCoord '' (Ioo 0 1) = Ioi 0 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hz
    have hz' : 0 < z := hz
    have hd : 0 < 1 + z := by linarith
    refine ⟨z / (1 + z), ⟨div_pos hz' hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    unfold betaCoord
    have h : 1 - z / (1 + z) = 1 / (1 + z) := by
      field_simp
      ring
    rw [h]
    field_simp

private theorem betaCoord_deriv (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt betaCoord ((1 - x)^2)⁻¹ (Ioo 0 1) x := by
  have h : 1 - x ≠ 0 := by linarith [hx.2]
  have hderiv : HasDerivAt betaCoord
      ((1 * (1 - x) - x * (-1)) / (1 - x)^2) x :=
    (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) h
  have hnum : 1 * (1 - x) - x * (-1) = 1 := by ring
  exact (by simpa only [hnum, one_div] using hderiv.hasDerivWithinAt)

private theorem betaMoment_transform (a b : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    |((1 - x)^2)⁻¹| • betaMoment a b (betaCoord x) = x^a * (1 - x)^b := by
  have h : 0 < 1 - x := sub_pos.mpr hx.2
  have hsum : 1 + betaCoord x = (1 - x)⁻¹ := by
    unfold betaCoord
    field_simp
    ring
  rw [abs_of_nonneg (by positivity), smul_eq_mul, betaMoment, hsum, betaCoord,
    div_pow, inv_pow, div_inv_eq_mul, pow_add, pow_add]
  field_simp

/-- Positive-half-line integrability for every pair of nonnegative integer exponents. -/
theorem integrableOn_betaMoment (a b : ℕ) : IntegrableOn (betaMoment a b) (Ioi (0 : ℝ)) := by
  rw [← betaCoord_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      betaCoord_deriv betaCoord_inj]
  have hc : Continuous (fun x : ℝ => x^a * (1 - x)^b) := by fun_prop
  refine (hc.integrableOn_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).mono_set Ioo_subset_Icc_self
    |>.congr_fun ?_ measurableSet_Ioo
  intro x hx
  exact (betaMoment_transform a b x hx).symm

private theorem integral_unit_beta (a b : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, x^a * (1 - x)^b) =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  have ha : 0 < (((a : ℂ) + 1)).re := by simp; positivity
  have hb : 0 < (((b : ℂ) + 1)).re := by simp; positivity
  have hs : (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast]
  calc
    _ = Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1) := by
      simp [Complex.betaIntegral, Complex.cpow_natCast]
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb, hs,
        Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
        Complex.Gamma_nat_eq_factorial]

/-- Evaluation of the positive-half-line moments by the factorial Beta formula. -/
theorem integral_betaMoment (a b : ℕ) :
    (∫ z in Ioi (0 : ℝ), betaMoment a b z) =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  rw [← betaCoord_image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo betaCoord_deriv betaCoord_inj]
  trans ∫ x in Ioo (0 : ℝ) 1, x^a * (1 - x)^b
  · exact setIntegral_congr_fun measurableSet_Ioo (betaMoment_transform a b)
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_unit_beta a b


private theorem integral_betaMoment_step (a b : ℕ) :
    ((b : ℝ) + 1) * (∫ z in Ioi (0 : ℝ), betaMoment (a + 1) b z) =
    ((a : ℝ) + 1) * (∫ z in Ioi (0 : ℝ), betaMoment a (b + 1) z) := by
  rw [integral_betaMoment, integral_betaMoment,
    show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
    Nat.factorial_succ b, Nat.factorial_succ a]
  push_cast
  ring

/-- The scalar normal-frequency mismatch, with (k=2p-3) in the paper. -/
theorem integral_betaMoment_error (k : ℕ) :
    (∫ z in Ioi (0 : ℝ), (z - 1)^2 * betaMoment (k + 2) (k + 2) z) =
      ((2 * (k : ℝ) + 8) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) *
        (∫ z in Ioi (0 : ℝ), betaMoment (k + 2) (k + 2) z) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let m₀ := betaMoment (k + 2) (k + 2)
  let m₁ := betaMoment (k + 3) (k + 1)
  let m₂ := betaMoment (k + 4) k
  have hi₀ : Integrable m₀ μ := integrableOn_betaMoment _ _
  have hi₁ : Integrable m₁ μ := integrableOn_betaMoment _ _
  have hi₂ : Integrable m₂ μ := integrableOn_betaMoment _ _
  have heq (z : ℝ) : (z - 1)^2 * m₀ z = m₂ z - 2 * m₁ z + m₀ z := by
    dsimp [m₀, m₁, m₂, betaMoment]
    rw [show k + 2 + (k + 2) + 2 = k + 4 + k + 2 by omega,
      show k + 3 + (k + 1) + 2 = k + 4 + k + 2 by omega]
    rw [show k + 4 = k + 2 + 2 by omega, show k + 3 = k + 2 + 1 by omega]
    rw [pow_add z (k + 2) 2, pow_add z (k + 2) 1]
    ring
  change (∫ z, (z - 1)^2 * m₀ z ∂μ) = _
  simp_rw [heq]
  have himinus : Integrable (fun z => m₂ z - 2 * m₁ z) μ := hi₂.sub (hi₁.const_mul 2)
  rw [integral_add himinus hi₀, integral_sub hi₂ (hi₁.const_mul 2), integral_const_mul]
  have h₁ : ((k : ℝ) + 2) * (∫ z, m₁ z ∂μ) = ((k : ℝ) + 3) * (∫ z, m₀ z ∂μ) := by
    dsimp [μ, m₁, m₀]
    convert integral_betaMoment_step (k + 2) (k + 1) using 2 <;> push_cast <;> ring
  have h₂ : ((k : ℝ) + 1) * (∫ z, m₂ z ∂μ) = ((k : ℝ) + 4) * (∫ z, m₁ z ∂μ) := by
    dsimp [μ, m₂, m₁]
    convert integral_betaMoment_step (k + 3) k using 2
    push_cast
    ring
  have hd₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  have h₁' : (∫ z, m₁ z ∂μ) = ((k : ℝ) + 3) * (∫ z, m₀ z ∂μ) / ((k : ℝ) + 2) :=
    (eq_div_iff hd₂).mpr ((mul_comm _ _).trans h₁)
  have h₂' : (∫ z, m₂ z ∂μ) = ((k : ℝ) + 4) * (∫ z, m₁ z ∂μ) / ((k : ℝ) + 1) :=
    (eq_div_iff hd₁).mpr ((mul_comm _ _).trans h₂)
  change (∫ z, m₂ z ∂μ) - 2 * (∫ z, m₁ z ∂μ) + (∫ z, m₀ z ∂μ) =
    ((2 * (k : ℝ) + 8) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) * (∫ z, m₀ z ∂μ)
  rw [h₂', h₁']
  field_simp
  ring


/-- The scalar value of the filter (4^p P^p R^p) at relative frequency (z). -/
noncomputable def scalarFilter (p : ℕ) (z : ℝ) :=
  (4 : ℝ)^p * (z / (1 + z)^2)^p

private theorem scalarFilter_density (p : ℕ) (hp : 2 ≤ p) {z : ℝ} (hz : 0 < z) :
    (scalarFilter p z)^2 / z = (16 : ℝ)^p * betaMoment (2*p-1) (2*p-1) z := by
  have hnum : (z^p)^2 = z^(2*p-1) * z := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hden : (((1 + z)^2)^p)^2 = (1+z)^((2*p-1)+(2*p-1)+2) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  have hc : ((4 : ℝ)^p)^2 = (16 : ℝ)^p := by
    rw [pow_right_comm]
    norm_num
  unfold scalarFilter betaMoment
  rw [mul_pow, div_pow, div_pow, hnum, hden, hc]
  have hd : 0 < 1 + z := by linarith
  field_simp [hz.ne', hd.ne']

/-- The integrated squared filter has the manuscript's exact normalization. -/
theorem integral_scalarFilter_mass (p : ℕ) (hp : 2 ≤ p) :
    (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) =
      (16 : ℝ)^p *
        ((2*p-1).factorial : ℝ)^2 /
          ((2*p-1 + (2*p-1) + 1).factorial : ℝ) := by
  calc
    _ = ∫ z in Ioi (0 : ℝ), (16 : ℝ)^p * betaMoment (2*p-1) (2*p-1) z :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hz => scalarFilter_density p hp hz)
    _ = _ := by rw [integral_const_mul, integral_betaMoment]; ring

/-- The exact integrated squared mismatch for relative frequencies is the
normalized filter mass times the Beta variance factor from Lemma 2.1. -/
theorem integral_scalarFilter_mismatch (p : ℕ) (hp : 2 ≤ p) :
    (∫ z in Ioi (0 : ℝ), ((z - 1) * scalarFilter p z)^2 / z) =
      ((4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2))) *
        (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) := by
  let k := 2*p-3
  have hnum : 2*p-1 = k+2 := by dsimp [k]; omega
  have hk : (k : ℝ) = 2 * (p : ℝ) - 3 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega : 3 ≤ 2*p), Nat.cast_mul]
    norm_num
  have hmass :
      (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) =
      (16 : ℝ)^p * (∫ z in Ioi (0 : ℝ), betaMoment (k + 2) (k + 2) z) := by
    rw [← integral_const_mul, ← hnum]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz => scalarFilter_density p hp hz)
  calc
    _ = ∫ z in Ioi (0 : ℝ), (16 : ℝ)^p * ((z - 1)^2 * betaMoment (k + 2) (k + 2) z) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change ((z - 1) * scalarFilter p z)^2 / z =
        (16 : ℝ)^p * ((z - 1)^2 * betaMoment (k + 2) (k + 2) z)
      rw [mul_pow, mul_div_assoc, scalarFilter_density p hp hz, hnum]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_betaMoment_error, hmass, hk]
      ring


theorem scalarFilter_mass_pos (p : ℕ) (hp : 2 ≤ p) :
    0 < ∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z := by
  rw [integral_scalarFilter_mass p hp]
  positivity

/-- Dividing by the positive filter mass gives the exact normalized error. -/
theorem scalarFilter_mismatch_ratio (p : ℕ) (hp : 2 ≤ p) :
    (∫ z in Ioi (0 : ℝ), ((z - 1) * scalarFilter p z)^2 / z) /
      (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) =
      (4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2)) := by
  rw [integral_scalarFilter_mismatch p hp, mul_div_cancel_right₀ _ (scalarFilter_mass_pos p hp).ne']

end YauGap.Spectral
