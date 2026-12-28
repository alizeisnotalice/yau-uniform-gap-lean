module

public import YauGap.Sampling.LocalGreenDerivativePower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Critical inverse-power row with explicit logarithm

Layer cake and Tonelli bound the critical truncated kernel without a
rounded dyadic-depth parameter or an assumption on total surface area. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal Topology

namespace YauGap.Sampling

variable {Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem localGreen_critical_primitive (n : ℕ) (hn : 0<n) {s R : ℝ}
    (hs : 0<s) (hsR : s≤R) :
    (∫ t in s..R,(n:ℝ)*t^(-(n:ℝ)-1))=s^(-(n:ℝ))-R^(-(n:ℝ)) := by
  have h0 : (0:ℝ)∉uIcc s R:=by simp [uIcc_of_le hsR,hs.not_ge]
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,h0⟩),
    show -(n:ℝ)-1+1=-(n:ℝ) by ring]
  field_simp [hn'.ne'] <;> ring

/-- Actual single-center critical inverse-power integral on the indicated
truncated annulus. The scale ratio occurs only through the logarithm. -/
theorem localGreen_critical_row (η : Measure Z) (n : ℕ) (hn : 0<n) (p : Z)
    {δ R K : ℝ} (hδ : 0<δ) (hδR : δ≤R) (hK : 0≤K)
    (hGrowth : ∀ t:ℝ,0<t→t≤R→η (closedBall p t)≤ENNReal.ofReal (K*t^n)) :
    (∫⁻ y in {y | δ≤dist y p∧dist y p≤R},
      ENNReal.ofReal ((dist y p)^(-(n:ℝ)))∂η)≤
      ENNReal.ofReal (K*(1+(n:ℝ)*Real.log (R/δ))) := by
  let S : Set Z := {y | δ≤dist y p∧dist y p≤R}
  let ν := η.restrict S
  let Q := fun t:ℝ=>(n:ℝ)*t^(-(n:ℝ)-1)
  let A : Set (Z×ℝ) := {z | z.2∈Icc δ R∧dist z.1 p≤z.2}
  let F (y:Z) (t:ℝ) : ℝ≥0∞ :=
    A.indicator (fun z=>ENNReal.ofReal (Q z.2)) (y,t)
  have hR : 0<R:=hδ.trans_le hδR
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
  have hA : MeasurableSet A :=
    (measurable_snd measurableSet_Icc).inter
      (measurableSet_le (measurable_fst.dist measurable_const) measurable_snd)
  have hQm : Measurable Q:=by
    have hEq : Q=(fun t:ℝ=>(n:ℝ)*(t^(n+1))⁻¹) := by
      funext t
      dsimp [Q]
      rw [show -(n:ℝ)-1=-((n+1:ℕ):ℝ) by push_cast;ring,
        Real.rpow_neg_natCast,zpow_neg,zpow_natCast]
    rw [hEq]
    exact measurable_const.mul ((measurable_id.pow_const _).inv)
  have hFm : Measurable (uncurry F) := (hQm.comp measurable_snd).ennreal_ofReal.indicator hA
  have hνfin : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show S⊆closedBall p R from fun y hy=>mem_closedBall.mpr hy.2)).trans_lt
      ((hGrowth R hR le_rfl).trans_lt ENNReal.ofReal_lt_top)
  letI : IsFiniteMeasure ν:=hνfin
  have hRow (y : Z) (hy : y∈S) :
      (∫⁻ t,F y t∂volume)=
        ENNReal.ofReal ((dist y p)^(-(n:ℝ))-R^(-(n:ℝ))) := by
    let s:=dist y p
    have hs : 0<s:=hδ.trans_le hy.1
    have hsR : s≤R:=hy.2
    have he : F y=(Icc s R).indicator (fun t=>ENNReal.ofReal (Q t)) := by
      funext t
      by_cases ht : t∈Icc s R
      · have htA : (y,t)∈A:=⟨⟨hy.1.trans ht.1,ht.2⟩,ht.1⟩
        dsimp only [F]
        rw [indicator_of_mem htA,indicator_of_mem ht]
      · have htA : (y,t)∉A:=fun h=>ht ⟨h.2,h.1.2⟩
        dsimp only [F]
        rw [indicator_of_notMem htA,indicator_of_notMem ht]
    rw [he,lintegral_indicator measurableSet_Icc]
    have hInt : IntervalIntegrable Q volume s R :=
      (intervalIntegral.intervalIntegrable_rpow (μ:=volume) (a:=s) (b:=R)
        (r:=-(n:ℝ)-1) (Or.inr (by simp [uIcc_of_le hsR,hs.not_ge]))).const_mul _
    have hI : IntegrableOn Q (Icc s R) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hsR).mp hInt
    have hNN : 0≤ᵐ[volume.restrict (Icc s R)] Q :=
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht=>
        mul_nonneg hn'.le (Real.rpow_nonneg (hs.le.trans ht.1) _)
    rw [←ofReal_integral_eq_lintegral_ofReal hI hNN,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le hsR]
    exact congrArg ENNReal.ofReal (localGreen_critical_primitive n hn hs hsR)
  have hPoint : ∀ᵐ y∂ν, ENNReal.ofReal (dist y p^(-(n:ℝ)))=
      ENNReal.ofReal (R^(-(n:ℝ)))+∫⁻ t,F y t∂volume := by
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    have hd : 0≤dist y p^(-(n:ℝ))-R^(-(n:ℝ)) :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hδ.trans_le hy.1) hy.2 (neg_nonpos.mpr hn'.le))
    rw [hRow y hy,←ENNReal.ofReal_add (Real.rpow_nonneg hR.le _) hd]
    congr 1
    ring
  have hConst : ENNReal.ofReal (R^(-(n:ℝ)))*ν univ≤ENNReal.ofReal K := by
    have hM : ν univ≤ENNReal.ofReal (K*R^n) := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show S⊆closedBall p R from fun y hy=>mem_closedBall.mpr hy.2)).trans
        (hGrowth R hR le_rfl)
    calc
      _≤ENNReal.ofReal (R^(-(n:ℝ)))*ENNReal.ofReal (K*R^n) := by gcongr
      _=_:=by rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        Real.rpow_neg hR.le,Real.rpow_natCast]; congr 1;field_simp [hR.ne']
  have hCol (t : ℝ) :
      (∫⁻ y,F y t∂ν)≤ (Icc δ R).indicator (fun t=>ENNReal.ofReal
        ((n:ℝ)*K*t⁻¹)) t := by
    by_cases ht : t∈Icc δ R
    · have ht0:=hδ.trans_le ht.1
      have hEq : (fun y=>F y t)=(closedBall p t).indicator (fun _=>ENNReal.ofReal (Q t)) := by
        funext y
        by_cases hy : y∈closedBall p t
        · dsimp only [F]
          rw [indicator_of_mem (show (y,t)∈A from ⟨ht,hy⟩),indicator_of_mem hy]
        · dsimp only [F]
          rw [indicator_of_notMem (show (y,t)∉A from fun h=>hy h.2),indicator_of_notMem hy]
      rw [hEq,lintegral_indicator_const measurableSet_closedBall,indicator_of_mem ht]
      have hm : ν (closedBall p t)≤η (closedBall p t) := Measure.restrict_le_self _
      calc
        _≤ENNReal.ofReal (Q t)*ENNReal.ofReal (K*t^n) := by gcongr; exact hm.trans (hGrowth t ht0 ht.2)
        _=_:=by
          rw [←ENNReal.ofReal_mul (mul_nonneg hn'.le (Real.rpow_nonneg ht0.le _))]
          congr 1
          rw [←Real.rpow_natCast t n,show (n:ℝ)*t^(-(n:ℝ)-1)*(K*t^(n:ℝ))=
            (n:ℝ)*K*(t^(-(n:ℝ)-1)*t^(n:ℝ)) by ring,←Real.rpow_add ht0,
            show -(n:ℝ)-1+(n:ℝ)=-1 by ring,Real.rpow_neg_one]
    · have hEq : (fun y=>F y t)=0:=by
        funext y
        dsimp only [F]
        rw [indicator_of_notMem (show (y,t)∉A from fun h=>ht h.1)]
        rfl
      rw [hEq]
      change (∫⁻ _ : Z, (0:ℝ≥0∞)∂ν)≤_
      rw [lintegral_zero,indicator_of_notMem ht]
  have hT : (∫⁻ t,(∫⁻ y,F y t∂ν)∂volume)≤
      ENNReal.ofReal ((n:ℝ)*K*Real.log (R/δ)) := by
    calc
      _≤∫⁻ t,(Icc δ R).indicator (fun t=>ENNReal.ofReal ((n:ℝ)*K*t⁻¹)) t∂volume :=
        lintegral_mono hCol
      _=_:=by
        rw [lintegral_indicator measurableSet_Icc]
        have hh := intervalIntegral.intervalIntegrable_rpow (μ:=volume) (a:=δ) (b:=R)
          (r:=(-1:ℝ)) (Or.inr (by simp [uIcc_of_le hδR,hδ.not_ge]))
        have hInt : IntervalIntegrable (fun t:ℝ=>(n:ℝ)*K*t⁻¹) volume δ R := by
          simpa only [Real.rpow_neg_one] using hh.const_mul ((n:ℝ)*K)
        have hI : IntegrableOn (fun t:ℝ=>(n:ℝ)*K*t⁻¹) (Icc δ R) volume :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hδR).mp hInt
        have hNN : 0≤ᵐ[volume.restrict (Icc δ R)] fun t:ℝ=>(n:ℝ)*K*t⁻¹ :=
          ae_restrict_of_forall_mem measurableSet_Icc (fun t ht=>by
            exact mul_nonneg (mul_nonneg hn'.le hK) (inv_nonneg.mpr (hδ.le.trans ht.1)))
        rw [←ofReal_integral_eq_lintegral_ofReal hI hNN,integral_Icc_eq_integral_Ioc,
          ←intervalIntegral.integral_of_le hδR,intervalIntegral.integral_const_mul,
          integral_inv (by simp [uIcc_of_le hδR,hδ.not_ge])]
  have hLog : 0≤(n:ℝ)*K*Real.log (R/δ) :=
    mul_nonneg (mul_nonneg hn'.le hK) (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith)))
  change (∫⁻ y,ENNReal.ofReal (dist y p^(-(n:ℝ)))∂ν)≤_
  calc
    _=∫⁻ y,ENNReal.ofReal (R^(-(n:ℝ)))+∫⁻ t,F y t∂volume∂ν := lintegral_congr_ae hPoint
    _=ENNReal.ofReal (R^(-(n:ℝ)))*ν univ+∫⁻ y,∫⁻ t,F y t∂volume∂ν := by
      rw [lintegral_add_left measurable_const,lintegral_const]
    _=ENNReal.ofReal (R^(-(n:ℝ)))*ν univ+∫⁻ t,∫⁻ y,F y t∂ν∂volume := by
      rw [lintegral_lintegral_swap hFm.aemeasurable]
    _≤ENNReal.ofReal K+ENNReal.ofReal ((n:ℝ)*K*Real.log (R/δ)):=add_le_add hConst hT
    _=_:=by rw [←ENNReal.ofReal_add hK hLog];congr 1;ring

end YauGap.Sampling
