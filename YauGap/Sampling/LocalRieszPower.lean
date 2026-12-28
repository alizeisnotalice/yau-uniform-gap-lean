module

public import YauGap.Sampling.VolumeSegment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Actual truncated inverse power kernel. The diagonal is excluded, and the
support has upper radius 2R; no mass hypothesis is hidden in the definition. -/
noncomputable def localInversePower (a R : ℝ) (x y : X) : ℝ≥0∞ :=
  {p : X × X | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2*R}.indicator
    (fun p=>ENNReal.ofReal (dist p.2 p.1 ^ (-a))) (x,y)

noncomputable def localInversePowerAnnulus (a s : ℝ) (x y : X) : ℝ≥0∞ :=
  {p : X × X | s≤dist p.2 p.1 ∧ dist p.2 p.1 < 2*s}.indicator
    (fun p=>ENNReal.ofReal (dist p.2 p.1 ^ (-a))) (x,y)

private theorem measurable_localInversePower_indicator (a : ℝ) (U : Set (X×X))
    (hU : MeasurableSet U) (hp : ∀ z∈U,0<dist z.2 z.1) :
    Measurable (U.indicator (fun z=>ENNReal.ofReal (dist z.2 z.1 ^ (-a)))) := by
  have H : Measurable (fun z : X×X=>ENNReal.ofReal (Real.exp (Real.log (dist z.2 z.1)*(-a)))) :=
    (Real.measurable_exp.comp ((Real.measurable_log.comp (measurable_snd.dist measurable_fst)).mul measurable_const)).ennreal_ofReal
  have he : U.indicator (fun z=>ENNReal.ofReal (dist z.2 z.1 ^(-a)))=
      U.indicator (fun z=>ENNReal.ofReal (Real.exp (Real.log (dist z.2 z.1)*(-a)))) := by
    classical
    funext z
    by_cases h : z∈U
    · rw [indicator_of_mem h,indicator_of_mem h,Real.rpow_def_of_pos (hp z h)]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  rw [he]
  exact H.indicator hU

theorem measurable_localInversePower (a R : ℝ) :
    Measurable (Function.uncurry (localInversePower (X:=X) a R)) :=
  measurable_localInversePower_indicator a _
    ((measurableSet_lt measurable_const (measurable_snd.dist measurable_fst)).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
    (fun z hz=>hz.1)

theorem measurable_localInversePowerAnnulus (a s : ℝ) :
    Measurable (Function.uncurry (localInversePowerAnnulus (X:=X) a s)) :=
  measurable_localInversePower_indicator a _
    ((measurableSet_le measurable_const (measurable_snd.dist measurable_fst)).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
    (fun z hz=>by have h : s≤dist z.2 z.1 ∧ dist z.2 z.1<2*s := hz; linarith)

theorem localInversePower_symm (a R : ℝ) (x y : X) :
    localInversePower a R x y=localInversePower a R y x := by
  classical
  simp only [localInversePower,indicator_apply,mem_ofPred_eq,dist_comm x y]

theorem localInversePower_le_tsum_annulus (a : ℝ) {R : ℝ} (hR : 0<R) (x y : X) :
    localInversePower a R x y≤∑' j : ℕ,localInversePowerAnnulus a (volumeDyadicRadius R j) x y := by
  classical
  let U : Set (X×X) := {p | 0<dist p.2 p.1 ∧ dist p.2 p.1<2*R}
  by_cases hu : (x,y)∈U
  · have hd : 0<dist y x ∧ dist y x<2*R := hu
    obtain ⟨j,hj⟩ : ∃ j,volumeDyadicRadius R j≤dist y x ∧ dist y x<2*volumeDyadicRadius R j := by
      by_cases hc : dist y x<R
      · exact exists_volumeDyadic_band hd.1 hc
      · exact ⟨0,by simpa [volumeDyadicRadius] using le_of_not_gt hc,by simpa [volumeDyadicRadius] using hd.2⟩
    have hj' : (x,y)∈{p : X×X | volumeDyadicRadius R j≤dist p.2 p.1 ∧
        dist p.2 p.1<2*volumeDyadicRadius R j} := hj
    rw [show localInversePower a R x y=localInversePowerAnnulus a (volumeDyadicRadius R j) x y by
      rw [localInversePower,indicator_of_mem hu,localInversePowerAnnulus,indicator_of_mem hj']]
    exact le_tsum (fun j=>localInversePowerAnnulus a (volumeDyadicRadius R j) x y) j
  · rw [localInversePower,indicator_of_notMem hu]
    exact zero_le

theorem localInversePower_annulus_le (a : ℝ) (ha : 0≤a) {s : ℝ} (hs : 0<s) (x y : X) :
    localInversePowerAnnulus a s x y≤(ball x (2*s)).indicator (fun _=>ENNReal.ofReal (s^(-a))) y := by
  classical
  unfold localInversePowerAnnulus
  by_cases h : (x,y)∈{p : X×X | s≤dist p.2 p.1 ∧ dist p.2 p.1<2*s}
  · rw [indicator_of_mem h]
    have h' : s≤dist y x ∧ dist y x<2*s := h
    rw [indicator_of_mem (mem_ball.mpr h'.2)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hs h'.1 (neg_nonpos.mpr ha))
  · rw [indicator_of_notMem h]; exact zero_le

theorem localInversePower_annulus_integral {a s : ℝ} (ha : 0≤a) (hs : 0<s)
    (η : Measure X) (n : ℕ) (C : ℝ)
    (hC : 0≤C) (x : X) (hGrowth : η (ball x (2*s))≤ENNReal.ofReal (C*(2*s)^n)) :
    (∫⁻ y,localInversePowerAnnulus a s x y ∂η)≤ENNReal.ofReal ((C*2^n)*s^((n:ℝ)-a)) := by
  calc
    _≤∫⁻ y,(ball x (2*s)).indicator (fun _=>ENNReal.ofReal (s^(-a))) y ∂η :=
      lintegral_mono (localInversePower_annulus_le a ha hs x)
    _=ENNReal.ofReal (s^(-a))*η (ball x (2*s)) := lintegral_indicator_const measurableSet_ball _
    _≤ENNReal.ofReal (s^(-a))*ENNReal.ofReal (C*(2*s)^n) := by gcongr
    _=_ := by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
      congr 1
      rw [mul_pow,←Real.rpow_natCast s n]
      rw [show s^(-a)*(C*((2:ℝ)^n*s^(n:ℝ)))=(C*2^n)*(s^(-a)*s^(n:ℝ)) by ring,
        ←Real.rpow_add hs]
      ring

theorem localInversePower_dyadic_rpow_summable (R : ℝ) (hR : 0<R) {b : ℝ} (hb : 0<b) :
    Summable (fun j : ℕ=>volumeDyadicRadius R j ^ b) := by
  have hq : |(1/2:ℝ)^b|<1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have H : Summable (fun j : ℕ=>((1/2:ℝ)^b)^j) := summable_geometric_of_abs_lt_one hq
  have he (j : ℕ) : volumeDyadicRadius R j ^ b=R^b*((1/2:ℝ)^b)^j := by
    unfold volumeDyadicRadius
    rw [show R/(2:ℝ)^j=R*(1/2)^j by rw [div_eq_mul_inv,one_div,inv_pow]]
    rw [Real.mul_rpow hR.le (by positivity)]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(1/2:ℝ)),mul_comm (j:ℝ) b,
      Real.rpow_mul (by norm_num : 0≤(1/2:ℝ)),Real.rpow_natCast]
  simp_rw [he]
  exact H.mul_left _

/-- Uniform row estimate for an inverse power strictly below the growth
dimension. This is the precise finite summability input for the positive
Green iteration; all powers, scales and measures are the real ones. -/
theorem localInversePower_integral_uniform (η : Measure X) (n : ℕ) {a R C : ℝ}
    (ha : 0≤a) (han : a<(n:ℝ)) (hR : 0<R) (hC : 0≤C)
    (hGrowth : ∀ x : X,∀ r : ℝ,0<r → r≤2*R → η (ball x r)≤ENNReal.ofReal (C*r^n)) :
    ∃ B : ℝ≥0∞, B≠∞ ∧ ∀ x, (∫⁻ y,localInversePower a R x y ∂η)≤B := by
  let b := (n:ℝ)-a
  let G (j : ℕ) := (C*2^n)*volumeDyadicRadius R j ^ b
  have hS : Summable G := (localInversePower_dyadic_rpow_summable R hR (sub_pos.mpr han)).mul_left _
  refine ⟨∑' j : ℕ,ENNReal.ofReal (G j),hS.tsum_ofReal_ne_top,?_⟩
  intro x
  calc
    _≤∫⁻ y,∑' j : ℕ,localInversePowerAnnulus a (volumeDyadicRadius R j) x y ∂η :=
      lintegral_mono (localInversePower_le_tsum_annulus a hR x)
    _=∑' j : ℕ,∫⁻ y,localInversePowerAnnulus a (volumeDyadicRadius R j) x y ∂η := by
      apply lintegral_tsum
      intro j
      exact ((measurable_localInversePowerAnnulus a (volumeDyadicRadius R j)).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _≤_ := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hs := volumeDyadicRadius_pos hR j
      exact localInversePower_annulus_integral ha hs η n C hC x
        (hGrowth x _ (by positivity) (by linarith [volumeDyadicRadius_le_start hR.le j]))

theorem localInversePower_rpow {a R p : ℝ} (hp : 0<p) (x y : X) :
    localInversePower a R x y ^ p=localInversePower (a*p) R x y := by
  classical
  unfold localInversePower
  by_cases h : 0<dist y x ∧ dist y x<2*R
  · rw [indicator_of_mem h,indicator_of_mem h]
    change ENNReal.ofReal (dist y x ^ (-a)) ^ p=ENNReal.ofReal (dist y x ^ (-(a*p)))
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (dist_nonneg (x:=y) (y:=x)) _) hp.le,
      ←Real.rpow_mul dist_nonneg,neg_mul]
  · rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.zero_rpow_of_pos hp]

end YauGap.Sampling
