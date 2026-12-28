module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem local_aemeasurable_rpow {μ : Measure X} {f : X→ℝ≥0∞}
    (hf : AEMeasurable f μ) (a : ℝ) : AEMeasurable (fun x=>f x^a) μ :=
  (ENNReal.continuous_rpow_const (y:=a)).measurable.comp_aemeasurable hf

theorem local_measurable_rpow {f : X→ℝ≥0∞} (hf : Measurable f) (a : ℝ) :
    Measurable (fun x=>f x^a) :=
  (ENNReal.continuous_rpow_const (y:=a)).measurable.comp hf

/-- Weighted Hölder including genuinely zero weights, for nonnegative
measurable integrands and arbitrary measures. -/
theorem local_weighted_holder_two (μ : Measure X) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) (f g : X→ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x,f x^a * g x^b ∂μ)≤(∫⁻ x,f x ∂μ)^a*(∫⁻ x,g x ∂μ)^b := by
  rcases ha.eq_or_lt with h|h
  · have he : b=1 := by linarith
    rw [←h,he]
    simp
  · rcases hb.eq_or_lt with h'|h'
    · have he : a=1 := by linarith
      rw [←h',he]
      simp
    · have H : Real.HolderConjugate a⁻¹ b⁻¹ := ⟨by simpa using hab,inv_pos.mpr h,inv_pos.mpr h'⟩
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ H (local_aemeasurable_rpow hf a) (local_aemeasurable_rpow hg b)
      change (∫⁻ x,f x^a*g x^b ∂μ)≤
        (∫⁻ x,(f x^a)^a⁻¹ ∂μ)^(1/a⁻¹)*(∫⁻ x,(g x^b)^b⁻¹ ∂μ)^(1/b⁻¹) at hH
      simp_rw [←ENNReal.rpow_mul,mul_inv_cancel₀ h.ne',mul_inv_cancel₀ h'.ne',ENNReal.rpow_one,
        one_div,inv_inv] at hH
      exact hH

/-- Three-factor weighted Hölder. Positive and zero factor weights both
retain the same literal integrals, including endpoint exponents. -/
theorem local_weighted_holder_three (μ : Measure X) {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hSum : a+b+c=1) (f g h : X→ℝ≥0∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    (∫⁻ x,f x^a*g x^b*h x^c ∂μ)≤(∫⁻ x,f x ∂μ)^a*(∫⁻ x,g x ∂μ)^b*(∫⁻ x,h x ∂μ)^c := by
  by_cases hbc : b+c=0
  · have hb' : b=0 := by linarith
    have hc' : c=0 := by linarith
    have ha' : a=1 := by linarith
    rw [ha',hb',hc']; simp
  let t := b+c
  have ht : 0<t := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
  let F (x : X) := g x^(b/t)*h x^(c/t)
  have hF : AEMeasurable F μ := (local_aemeasurable_rpow hg _).mul (local_aemeasurable_rpow hh _)
  have hbt : 0≤b/t := div_nonneg hb ht.le
  have hct : 0≤c/t := div_nonneg hc ht.le
  have hbc' : b/t+c/t=1 := by unfold t; field_simp [hbc]
  have hAt : a+t=1 := by unfold t; linarith
  have hFbound := local_weighted_holder_two μ hbt hct hbc' g h hg hh
  have hAB := local_weighted_holder_two μ ha ht.le hAt f F hf hF
  have he : (fun x=>f x^a*(F x)^t)=(fun x=>f x^a*g x^b*h x^c) := by
    funext x
    unfold F
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']
    ring
  change (∫⁻ x,f x^a*(F x)^t ∂μ)≤_ at hAB
  rw [show (fun x=>f x^a*(F x)^t)=(fun x=>f x^a*g x^b*h x^c) from he] at hAB
  refine hAB.trans ?_
  calc
    _≤(∫⁻ x,f x ∂μ)^a*((∫⁻ x,g x ∂μ)^(b/t)*(∫⁻ x,h x ∂μ)^(c/t))^t := by gcongr
    _=_ := by rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']; ring

end YauGap.Sampling
