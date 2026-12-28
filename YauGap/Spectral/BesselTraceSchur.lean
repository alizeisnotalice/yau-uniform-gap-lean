module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YauGap.Spectral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem bessel_trace_young_two (a b : ℝ≥0∞) : 2 * (a * b) ≤ a^2 + b^2 := by
  by_cases ha : a = ∞
  · simp [ha, ENNReal.top_pow]
  by_cases hb : b = ∞
  · simp [hb, ENNReal.top_pow]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  have h : (2 : ℝ) * ((a : ℝ) * (b : ℝ)) ≤ (a : ℝ)^2 + (b : ℝ)^2 := by
    nlinarith only [sq_nonneg ((a : ℝ) - (b : ℝ))]
  exact_mod_cast h

private theorem bessel_trace_cauchy_square {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, f z * g z ∂μ)^2 ≤ (∫⁻ z, f z^2 ∂μ) * (∫⁻ z, g z^2 ∂μ) := by
  have hH : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hH hf.aemeasurable hg.aemeasurable
  have hPow (u : ℝ≥0∞) : (u ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = u := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have h' := pow_le_pow_left₀ zero_le h 2
  simpa only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, hPow] using h'

/-- The symmetric Schur quadratic estimate for the actual product measure.
There is no assumed bounded operator behind the scalar kernel. -/
theorem bessel_trace_symmetric_schur (η : Measure X) [SFinite η]
    (G : X × X → ℝ≥0∞) (hG : Measurable G)
    (hSym : ∀ x y, G (x, y) = G (y, x)) (C : ℝ≥0∞)
    (hRow : ∀ x, (∫⁻ y, G (x, y) ∂η) ≤ C)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, G p * g p.1 * g p.2 ∂η.prod η) ≤ C * ∫⁻ x, g x^2 ∂η := by
  let F (p : X × X) := G p * g p.1 * g p.2
  let P (p : X × X) := G p * g p.1^2
  let Q (p : X × X) := G p * g p.2^2
  have hFm : Measurable F := (hG.mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
  have hPm : Measurable P := hG.mul ((hg.comp measurable_fst).pow_const _)
  have hQm : Measurable Q := hG.mul ((hg.comp measurable_snd).pow_const _)
  have hIntP : (∫⁻ p, P p ∂η.prod η) ≤ C * ∫⁻ x, g x^2 ∂η := by
    rw [lintegral_prod _ hPm.aemeasurable, ← lintegral_const_mul C (hg.pow_const _)]
    refine lintegral_mono fun x => ?_
    change (∫⁻ y, G (x, y) * g x ^ 2 ∂η) ≤ C * g x ^ 2
    have hGx : Measurable (fun y => G (x, y)) := hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hGx]
    exact mul_le_mul_left (hRow x) _
  have hSame : (∫⁻ p, Q p ∂η.prod η) = ∫⁻ p, P p ∂η.prod η := by
    rw [← lintegral_prod_swap (μ := η) (ν := η)]
    exact lintegral_congr fun p => by simp only [Q, P, Prod.swap, hSym p.2 p.1]
  have hBound : 2 * (∫⁻ p, F p ∂η.prod η) ≤
      (∫⁻ p, P p ∂η.prod η) + (∫⁻ p, Q p ∂η.prod η) := by
    rw [← lintegral_const_mul 2 hFm, ← lintegral_add_left hPm]
    refine lintegral_mono fun p => ?_
    calc
      _ = G p * (2 * (g p.1 * g p.2)) := by dsimp [F]; ac_rfl
      _ ≤ G p * (g p.1^2 + g p.2^2) := mul_le_mul_right (bessel_trace_young_two _ _) _
      _ = _ := mul_add _ _ _
  rw [hSame, ← two_mul] at hBound
  exact ((ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp hBound).trans hIntP

/-- Restriction of a positive potential kernel to the testing space. -/
noncomputable def besselTraceApply (ν : Measure Y) (J : X × Y → ℝ≥0∞) (f : Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, J (x, y) * f y ∂ν

/-- The scalar Gram kernel is the product of the restriction kernel and
its transpose, integrated over the source. -/
noncomputable def besselTraceGram (ν : Measure Y) (J : X × Y → ℝ≥0∞) (p : X × X) : ℝ≥0∞ :=
  ∫⁻ y, J (p.1, y) * J (p.2, y) ∂ν

private theorem bessel_trace_gram_measurable (ν : Measure Y) [SFinite ν]
    (J : X × Y → ℝ≥0∞) (hJ : Measurable J) : Measurable (besselTraceGram ν J) := by
  have hM : Measurable (fun p : (X × X) × Y => J (p.1.1, p.2) * J (p.1.2, p.2)) :=
    (hJ.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hJ.comp (measurable_fst.snd.prodMk measurable_snd))
  exact hM.lintegral_prod_right'

private theorem bessel_trace_adjoint_square (η : Measure X) (ν : Measure Y) [SFinite η] [SFinite ν]
    (J : X × Y → ℝ≥0∞) (hJ : Measurable J) (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, (besselTraceApply η (J ∘ Prod.swap) g y)^2 ∂ν) =
      ∫⁻ p, besselTraceGram ν J p * g p.1 * g p.2 ∂η.prod η := by
  let W (p : X × X) (y : Y) := (J (p.1, y) * g p.1) * (J (p.2, y) * g p.2)
  have hW : Measurable (uncurry W) :=
    ((hJ.comp ((measurable_fst.fst).prodMk measurable_snd)).mul (hg.comp measurable_fst.fst)).mul
      ((hJ.comp ((measurable_fst.snd).prodMk measurable_snd)).mul (hg.comp measurable_fst.snd))
  calc
    _ = ∫⁻ y, ∫⁻ p, W p y ∂η.prod η ∂ν := by
      apply lintegral_congr
      intro y
      change (∫⁻ x, J (x, y) * g x ∂η)^2 = _
      have hF : Measurable (fun x => J (x, y) * g x) :=
        (hJ.comp (measurable_id.prodMk measurable_const)).mul hg
      rw [pow_two, ← lintegral_prod_mul hF.aemeasurable hF.aemeasurable]
    _ = ∫⁻ p, ∫⁻ y, W p y ∂ν ∂η.prod η := (lintegral_lintegral_swap hW.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      have hP : Measurable (fun y => J (p.1, y) * J (p.2, y)) :=
        (hJ.comp (measurable_const.prodMk measurable_id)).mul
          (hJ.comp (measurable_const.prodMk measurable_id))
      calc
        _ = ∫⁻ y, (J (p.1, y) * J (p.2, y)) * (g p.1 * g p.2) ∂ν :=
          lintegral_congr fun y => by dsimp [W]; ac_rfl
        _ = _ := by rw [lintegral_mul_const _ hP]; simp only [besselTraceGram, mul_assoc]

private theorem bessel_trace_adjoint_pair (η : Measure X) (ν : Measure Y) [SFinite η] [SFinite ν]
    (J : X × Y → ℝ≥0∞) (hJ : Measurable J) (f : Y → ℝ≥0∞) (hf : Measurable f)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, besselTraceApply ν J f x * g x ∂η) =
      ∫⁻ y, f y * besselTraceApply η (J ∘ Prod.swap) g y ∂ν := by
  calc
    _ = ∫⁻ x, ∫⁻ y, J (x, y) * f y * g x ∂ν ∂η := by
      apply lintegral_congr
      intro x
      have hF : Measurable (fun y => J (x, y) * f y) :=
        (hJ.comp (measurable_const.prodMk measurable_id)).mul hf
      rw [besselTraceApply, lintegral_mul_const _ hF]
    _ = ∫⁻ y, ∫⁻ x, J (x, y) * f y * g x ∂η ∂ν :=
      lintegral_lintegral_swap (((hJ.mul (hf.comp measurable_snd)).mul
        (hg.comp measurable_fst)).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro y
      have hF : Measurable (fun x => J (x, y) * g x) :=
        (hJ.comp (measurable_id.prodMk measurable_const)).mul hg
      change (∫⁻ x, J (x, y) * f y * g x ∂η) = f y * ∫⁻ x, J (x, y) * g x ∂η
      rw [← lintegral_const_mul _ hF]
      exact lintegral_congr fun x => by ac_rfl

/-- A row bound for the actual Gram kernel gives the squared (L²)
restriction estimate. Positive truncations of the resulting potential
provide the dual tests even before the potential is known to be square
integrable against the target measure. -/
theorem bessel_trace_gram_bound (η : Measure X) [IsFiniteMeasure η] (ν : Measure Y) [SFinite ν]
    (J : X × Y → ℝ≥0∞) (hJ : Measurable J) (C : ℝ≥0∞)
    (hRow : ∀ x, (∫⁻ y, besselTraceGram ν J (x, y) ∂η) ≤ C)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (besselTraceApply ν J f x)^2 ∂η) ≤ C * ∫⁻ y, f y^2 ∂ν := by
  let u := besselTraceApply ν J f
  let g (j : ℕ) (x : X) := min (u x) (j : ℝ≥0∞)
  have hUm : Measurable u := (hJ.mul (hf.comp measurable_snd)).lintegral_prod_right'
  have hGm (j : ℕ) : Measurable (g j) := hUm.min measurable_const
  let E := C * ∫⁻ y, f y^2 ∂ν
  have hBound (j : ℕ) : (∫⁻ x, (g j x)^2 ∂η) ≤ E := by
    let Q := ∫⁻ x, (g j x)^2 ∂η
    have hQtop : Q ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top j)) (measure_ne_top η _))
      ((lintegral_mono fun x => pow_le_pow_left₀ zero_le (min_le_right (u x) (j : ℝ≥0∞)) 2).trans_eq
        (lintegral_const ((j : ℝ≥0∞)^2)))
    have hAdjM : Measurable (besselTraceApply η (J ∘ Prod.swap) (g j)) :=
      ((hJ.comp measurable_swap).mul ((hGm j).comp measurable_snd)).lintegral_prod_right'
    have hCS := bessel_trace_cauchy_square ν hf hAdjM
    have hSchur := bessel_trace_symmetric_schur η (besselTraceGram ν J)
      (bessel_trace_gram_measurable ν J hJ) (fun x y => lintegral_congr fun z => mul_comm _ _)
      C hRow (g j) (hGm j)
    have hL : Q ≤ ∫⁻ x, u x * g j x ∂η := lintegral_mono fun x => by
      rw [pow_two]
      exact mul_le_mul_left (min_le_left (u x) (j : ℝ≥0∞)) (g j x)
    have hU : (∫⁻ x, u x * g j x ∂η)^2 ≤ E * Q := by
      rw [bessel_trace_adjoint_pair η ν J hJ f hf (g j) (hGm j)]
      refine hCS.trans ?_
      rw [bessel_trace_adjoint_square η ν J hJ (g j) (hGm j)]
      exact (mul_le_mul_right hSchur _).trans_eq (by simp only [E, Q, mul_left_comm, mul_assoc])
    by_cases hQ0 : Q = 0
    · simp only [Q] at hQ0
      rw [hQ0]
      exact zero_le
    · have h := (pow_le_pow_left₀ zero_le hL 2).trans hU
      rw [pow_two] at h
      exact (ENNReal.mul_le_mul_iff_left hQ0 hQtop).mp h
  have hMono : Monotone (fun j x => (g j x)^2) := fun i j hij x =>
    pow_le_pow_left₀ zero_le (min_le_min_left _ (by exact_mod_cast hij)) 2
  have hLim (x : X) : Tendsto (fun j => (g j x)^2) atTop (𝓝 ((u x)^2)) := by
    have hU : Tendsto (fun j : ℕ => g j x) atTop (𝓝 (u x)) := by
      simpa only [g, min_eq_left le_top] using (tendsto_const_nhds (x := u x)).min
        ENNReal.tendsto_nat_nhds_top
    exact ((ENNReal.continuous_pow 2).tendsto (u x)).comp hU
  have hSup (x : X) : (u x)^2 = ⨆ j, (g j x)^2 :=
    tendsto_nhds_unique (hLim x) (tendsto_atTop_iSup (fun i j hij => hMono hij x))
  change (∫⁻ x, (u x)^2 ∂η) ≤ E
  simp_rw [hSup]
  rw [lintegral_iSup (fun j => (hGm j).pow_const _) hMono]
  exact iSup_le hBound

end YauGap.Spectral
