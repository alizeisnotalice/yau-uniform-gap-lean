module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Set
open scoped ENNReal

/-- The spectral inequality used for each nonconstant mode in the
intrinsic heat fluctuation estimate. -/
theorem heat_spectral_defect_nonneg_le {eig : ℝ} (heig : 0 ≤ eig) (r : ℝ) :
    0 ≤ 1 - Real.exp (-(r ^ 2 * eig)) ∧
      1 - Real.exp (-(r ^ 2 * eig)) ≤ r ^ 2 * eig := by
  have ht : 0 ≤ r ^ 2 * eig := mul_nonneg (sq_nonneg r) heig
  have h₁ := Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  rw [Real.exp_zero] at h₁
  have h₂ := Real.add_one_le_exp (-(r ^ 2 * eig))
  constructor <;> linarith

/-- Sum the spectral heat defects with squared coefficients. This is the
spectral summation after identifying the trace Dirichlet energy. -/
theorem sum_heat_spectral_defects_le {ι : Type*} (eig b : ι → ℝ)
    (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i) (r : ℝ)
    (henergy : Summable (fun i => eig i * b i)) :
    Summable (fun i => (1 - Real.exp (-(r ^ 2 * eig i))) * b i) ∧
      2 * (∑' i, (1 - Real.exp (-(r ^ 2 * eig i))) * b i) ≤
        2 * r ^ 2 * ∑' i, eig i * b i := by
  have hbound (i : ι) : (1 - Real.exp (-(r ^ 2 * eig i))) * b i ≤
      r ^ 2 * (eig i * b i) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heat_spectral_defect_nonneg_le (heig i) r).2 (hb i)
  have hbig : Summable (fun i => r ^ 2 * (eig i * b i)) := henergy.mul_left _
  have hsmall : Summable (fun i => (1 - Real.exp (-(r ^ 2 * eig i))) * b i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (heat_spectral_defect_nonneg_le (heig i) r).1 (hb i)) hbound hbig
  refine ⟨hsmall, ?_⟩
  have h := hsmall.tsum_le_tsum hbound hbig
  rw [henergy.tsum_mul_left] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The global error budget used in the dyadic sum, from the heat
fluctuation's spectral identity. -/
theorem lintegral_heat_fluctuation_le_spectral_energy
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (e : X → ℝ≥0∞)
    (eig b : ι → ℝ) (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i) (r : ℝ)
    (henergy : Summable (fun i => eig i * b i))
    (hidentity : (∫⁻ x, e x ∂μ) = ENNReal.ofReal
      (2 * ∑' i, (1 - Real.exp (-(r ^ 2 * eig i))) * b i)) :
    (∫⁻ x, e x ∂μ) ≤ ENNReal.ofReal (2 * ∑' i, eig i * b i) * ENNReal.ofReal (r ^ 2) := by
  rw [hidentity, ← ENNReal.ofReal_mul]
  · apply ENNReal.ofReal_le_ofReal
    convert (sum_heat_spectral_defects_le eig b heig hb r henergy).2 using 1
    ring
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun i => mul_nonneg (heig i) (hb i))

/-- A probability heat kernel controls its second moment by twice the
point value squared plus twice the centered fluctuation. -/
theorem heat_second_moment_le_value_add_fluctuation {X : Type*} [MeasurableSpace X]
    (κ : Measure X) [IsProbabilityMeasure κ] (z : X → ℝ) (hz : Measurable z) (a : ℝ) :
    (∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂κ) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (a ^ 2) +
        (2 : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ((z y - a) ^ 2) ∂κ := by
  have hpoint (y : X) : ENNReal.ofReal (z y ^ 2) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (a ^ 2) +
        (2 : ℝ≥0∞) * ENNReal.ofReal ((z y - a) ^ 2) := by
    have hreal : z y ^ 2 ≤ 2 * a ^ 2 + 2 * (z y - a) ^ 2 := by
      nlinarith [sq_nonneg (z y - 2 * a)]
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
    exact h
  have hmeas : Measurable (fun y => ENNReal.ofReal ((z y - a) ^ 2)) :=
    ((hz.sub measurable_const).pow_const _).ennreal_ofReal
  have h := lintegral_mono hpoint (μ := κ)
  rw [lintegral_add_left measurable_const, lintegral_const_mul 2 hmeas] at h
  simpa only [lintegral_const, measure_univ, mul_one] using h

/-- The restricted Cauchy–Schwarz bound for the absolute heat average.
It keeps the restricted mass in the estimate, including a zero-mass
restriction. -/
theorem heat_restricted_absolute_average_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (S : Set X) (z : X → ℝ) (hz : Measurable z) :
    (∫⁻ y in S, ENNReal.ofReal |z y| ∂ν) ≤
      (∫⁻ y in S, ENNReal.ofReal (z y ^ 2) ∂ν) ^ (1 / 2 : ℝ) * ν S ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hf : Measurable (fun y => ENNReal.ofReal |z y|) :=
    (continuous_abs.measurable.comp hz).ennreal_ofReal
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hpq hf.aemeasurable
    (g := fun _ => 1) measurable_const.aemeasurable
  have hpow (y : X) : (ENNReal.ofReal |z y|) ^ (2 : ℝ) = ENNReal.ofReal (z y ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    simp
  simpa only [Pi.mul_apply, mul_one, hpow, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] using h

/-- If a restricted heat probability has mass at least one half, its
normalized absolute average is bounded by the full second moment. -/
theorem heat_normalized_absolute_average_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (S : Set X) (z : X → ℝ) (hz : Measurable z)
    (hzsq : Integrable (fun y => z y ^ 2) ν) (hm : 1 / 2 ≤ ν.real S) :
    IntegrableOn (fun y => |z y|) S ν ∧
      (∫ y in S, |z y| ∂ν) / ν.real S ≤ Real.sqrt (2 * (∫ y, z y ^ 2 ∂ν)) := by
  let m := ν.real S
  let I := ∫ y in S, |z y| ∂ν
  let J := ∫ y in S, z y ^ 2 ∂ν
  let T := ∫ y, z y ^ 2 ∂ν
  have hmpos : 0 < m := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hm
  have hpos : 0 ≤ᵐ[ν.restrict S] (fun y => z y ^ 2) := ae_of_all _ (fun _ => sq_nonneg _)
  have habs : 0 ≤ᵐ[ν.restrict S] (fun y => |z y|) := ae_of_all _ (fun _ => abs_nonneg _)
  have hAm : AEStronglyMeasurable (fun y => |z y|) (ν.restrict S) :=
    (continuous_abs.measurable.comp hz).aestronglyMeasurable
  have hJfin : (∫⁻ y in S, ENNReal.ofReal (z y ^ 2) ∂ν) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hpos).1 hzsq.integrableOn.hasFiniteIntegral
  have hbound := heat_restricted_absolute_average_le ν S z hz
  have hbfin : ((∫⁻ y in S, ENNReal.ofReal (z y ^ 2) ∂ν) ^ (1 / 2 : ℝ) *
      ν S ^ (1 / 2 : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hJfin.ne)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν _))
  have hIfin : (∫⁻ y in S, ENNReal.ofReal |z y| ∂ν) ≠ ∞ :=
    (hbound.trans_lt hbfin.lt_top).ne
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hAm habs).1 hIfin, ?_⟩
  have hreal := (ENNReal.toReal_le_toReal hIfin hbfin).2 hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← integral_eq_lintegral_of_nonneg_ae habs hAm,
    ← integral_eq_lintegral_of_nonneg_ae hpos hzsq.integrableOn.aestronglyMeasurable,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
  have hIJ : I ≤ Real.sqrt J * Real.sqrt m := hreal
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => sq_nonneg _)
  have hJT : J ≤ T := setIntegral_le_integral hzsq (ae_of_all _ (fun _ => sq_nonneg _))
  have hI2 : I ^ 2 ≤ J * m := by
    calc
      I ^ 2 ≤ (Real.sqrt J * Real.sqrt m) ^ 2 := pow_le_pow_left₀ hI hIJ 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hJ, Real.sq_sqrt hmpos.le]
  change I / m ≤ Real.sqrt (2 * T)
  apply (Real.le_sqrt (div_nonneg hI hmpos.le) (by linarith)).2
  calc
    (I / m) ^ 2 ≤ J / m := by
      rw [div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hmpos)).2
      rw [show J / m * m ^ 2 = J * m by field_simp [hmpos.ne']]
      exact hI2
    _ ≤ 2 * T := by
      apply (div_le_iff₀ hmpos).2
      nlinarith [mul_nonneg (show 0 ≤ T by linarith) (sub_nonneg.2 hm)]

/-- From the two oscillation estimates in the proof of the pointwise
volume bound and the heat law's half-mass property, obtain the squared
pointwise estimate. The heat second moment is left intact for the later
Dirichlet fluctuation estimate. -/
theorem pointwise_square_le_from_heat_oscillations {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (S : Set X) (z : X → ℝ) (hz : Measurable z)
    (hzsq : Integrable (fun y => z y ^ 2) ν) (hm : 1 / 2 ≤ ν.real S)
    (x : X) {average a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcenter : |z x - average| ≤ a)
    (hoscInt : IntegrableOn (fun y => |z y - average|) S ν)
    (hosc : (∫ y in S, |z y - average| ∂ν) ≤ b) :
    z x ^ 2 ≤ 3 * a ^ 2 + 12 * b ^ 2 + 6 * (∫ y, z y ^ 2 ∂ν) := by
  let m := ν.real S
  let T := ∫ y, z y ^ 2 ∂ν
  let B := Real.sqrt (2 * T)
  have hmpos : 0 < m := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hm
  obtain ⟨habsInt, habs⟩ := heat_normalized_absolute_average_le ν S z hz hzsq hm
  have htriangle (y : X) : |average| ≤ |z y - average| + |z y| := by
    calc
      |average| = |(average - z y) + z y| := by congr 1; ring
      _ ≤ |average - z y| + |z y| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm average (z y)]
  have hbar : m * |average| ≤ b + ∫ y in S, |z y| ∂ν := by
    have h := integral_mono (integrable_const |average|) (hoscInt.add habsInt) htriangle
    rw [integral_add' hoscInt habsInt, integral_const] at h
    have h' : m * |average| ≤ (∫ y in S, |z y - average| ∂ν) + ∫ y in S, |z y| ∂ν := by
      simpa [m, Measure.real, smul_eq_mul] using h
    linarith
  have hbar' : |average| ≤ 2 * b + B := by
    have habs' := (div_le_iff₀ hmpos).1 habs
    have hb' : b ≤ 2 * b * m := by
      nlinarith [mul_nonneg hb (sub_nonneg.2 hm)]
    exact le_of_mul_le_mul_left (by nlinarith [hbar, hb', habs']) hmpos
  have hzabs : |z x| ≤ a + 2 * b + B := by
    have htriangle' : |z x| ≤ |z x - average| + |average| := by
      simpa using abs_sub_le (z x) average 0
    linarith
  have hT : 0 ≤ T := integral_nonneg (fun _ => sq_nonneg _)
  have hB : B ^ 2 = 2 * T := Real.sq_sqrt (by positivity)
  calc
    z x ^ 2 = |z x| ^ 2 := (sq_abs _).symm
    _ ≤ (a + 2 * b + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzabs 2
    _ ≤ 3 * a ^ 2 + 12 * b ^ 2 + 6 * T := by
      nlinarith [sq_nonneg (a - 2 * b), sq_nonneg (a - B), sq_nonneg (2 * b - B)]

end YauGap.Sampling
