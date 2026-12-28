module

public import YauGap.Sampling.LocalSphereAnnulusPositive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace YauGap.Sampling

open Set MeasureTheory Metric
open scoped ContDiff Topology Interval

/-- A genuine positive lower plateau on the whole inner ball,
independent of the small regularization radius. -/
noncomputable def localCompactPlateau (n : ℕ) (c d : ℝ) : ℝ :=
  ((d-c)/2)*((1-Real.smoothTransition (1/2))/(4*d)^(((n:ℝ)+1)/2))

theorem localCompactPlateau_pos (n : ℕ) {c d : ℝ} (hc : 0<c) (hcd : c<d) :
    0<localCompactPlateau n c d := by
  unfold localCompactPlateau
  exact mul_pos (div_pos (sub_pos.mpr hcd) (by norm_num))
    (div_pos (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))
      (Real.rpow_pos_of_pos (by linarith) _))

theorem localCompactRadialProfile_plateau (n : ℕ) {a b c d q : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) (hq : q≤c) :
    localCompactPlateau n c d≤localCompactRadialProfile n a b c d q := by
  let F:=localCompactRadialFlux n a b c d
  let w:=((n:ℝ)+1)/2
  let k:=(1-Real.smoothTransition (1/2))/(4*d)^w
  let l:=(c+d)/2
  have hlc : c≤l := by dsimp [l];linarith
  have hld : l≤d := by dsimp [l];linarith
  have hc : 0<c := ha.trans (hab.trans_le hbc)
  have hC := (contDiff_localCompactRadialFlux n ha hab hbc hcd hd).continuous
  have hF (t : ℝ) : 0≤F t := localCompactRadialFlux_nonneg n hab hbc hcd t
  have hB (t : ℝ) (ht : t∈Icc c l) : k≤F t := by
    have htd := ht.2.trans hld
    have ht0 : 0<t := hc.trans_le ht.1
    have ht4 : t<4 := htd.trans_lt hd
    have hRamp : localSmoothRamp c d t≤Real.smoothTransition (1/2) :=
      Real.smoothTransition.monotone ((div_le_iff₀ (sub_pos.mpr hcd)).2 (by dsimp [l] at ht;linarith [ht.2]))
    have hW : localChordFluxWeight n t≤(4*d)^w := by
      unfold localChordFluxWeight
      exact Real.rpow_le_rpow (mul_nonneg ht0.le (sub_nonneg.mpr ht4.le))
        (by nlinarith [mul_le_mul_of_nonneg_left htd (by norm_num : 0≤(4:ℝ)),sq_nonneg t])
        (by positivity)
    have hNum : 0≤1-Real.smoothTransition (1/2) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    unfold F localCompactRadialFlux
    rw [ite_eq_left ⟨ht0,ht4⟩,localSmoothRamp_one hab (hbc.trans ht.1)]
    exact (div_le_div_of_nonneg_left hNum (localChordFluxWeight_pos n ⟨ht0,ht4⟩) hW).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left hRamp _) (localChordFluxWeight_pos n ⟨ht0,ht4⟩).le)
  calc
    _=∫ _ in c..l,k := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold localCompactPlateau l k w
      ring
    _≤∫ t in c..l,F t :=
      intervalIntegral.integral_mono_on hlc intervalIntegrable_const (hC.intervalIntegrable _ _) hB
    _≤∫ t in c..d,F t := intervalIntegral.integral_mono_interval le_rfl hlc hld
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t _=>hF t)) (hC.intervalIntegrable _ _)
    _≤∫ t in q..d,F t := intervalIntegral.integral_mono_interval hq hcd.le le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t _=>hF t)) (hC.intervalIntegrable _ _)

/-- Upper bound by the order-one potential in actual chord distance,
uniform as the inner annulus tends to a point. -/
theorem localCompactRadialProfile_inverse_power (n : ℕ) (hn : 2≤n)
    {a b c d q : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d)
    (hd : d≤1) (hq : 0<q) :
    localCompactRadialProfile n a b c d q≤(2/((n:ℝ)-1))*q^((1-(n:ℝ))/2) := by
  let w:=((n:ℝ)+1)/2
  have hd4 : d<4 := by linarith
  have hC := (contDiff_localCompactRadialFlux n ha hab hbc hcd hd4).continuous
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  by_cases hqd : q≤d
  · have hFlux (t : ℝ) (ht : t∈Icc q d) :
        localCompactRadialFlux n a b c d t≤t^(-w) := by
      have ht0 : 0<t := hq.trans_le ht.1
      have ht1 : t≤1 := ht.2.trans hd
      have ht4 : t<4 := by linarith
      have hWF : t^w≤localChordFluxWeight n t := by
        unfold localChordFluxWeight
        exact Real.rpow_le_rpow ht0.le (by nlinarith [mul_nonneg ht0.le (show 0≤3-t by linarith)])
          (by positivity)
      unfold localCompactRadialFlux
      rw [ite_eq_left ⟨ht0,ht4⟩,Real.rpow_neg ht0.le]
      calc
        _≤1/localChordFluxWeight n t := div_le_div_of_nonneg_right
          (by linarith [localSmoothRamp_le_one a b t,localSmoothRamp_nonneg c d t])
          (localChordFluxWeight_pos n ⟨ht0,ht4⟩).le
        _≤1/t^w := div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos ht0 _) hWF
        _=_ := one_div _
    have hne0 : (0:ℝ)∉uIcc q d := by simp [uIcc_of_le hqd,hq.not_ge]
    have hInt := intervalIntegral.intervalIntegrable_rpow (μ:=volume) (a:=q) (b:=d)
      (r:=-w) (Or.inr hne0)
    have hW : -w+1≠0 := by dsimp [w];linarith
    calc
      _≤∫ t in q..d,t^(-w) :=
        intervalIntegral.integral_mono_on hqd (hC.intervalIntegrable _ _) hInt hFlux
      _=(d^(-w+1)-q^(-w+1))/(-w+1) := by
        rw [integral_rpow (Or.inr ⟨fun h=>hW (by rw [h];norm_num),hne0⟩)]
      _=(q^(-w+1)-d^(-w+1))/(w-1) := by
        rw [show -w+1=-(w-1) by ring,div_neg]
        ring
      _≤q^(-w+1)/(w-1) := div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (hq.trans_le hqd).le _))
        (by dsimp [w];linarith)
      _=_ := by
        rw [show -w+1=(1-(n:ℝ))/2 by dsimp [w];ring,
          show w-1=((n:ℝ)-1)/2 by dsimp [w];ring]
        field_simp [show (n:ℝ)-1≠0 by linarith]
  · rw [localCompactRadialProfile_zero_high n hab hbc hcd (le_of_not_ge hqd)]
    have hn1 : 0<(n:ℝ)-1 := by linarith
    exact mul_nonneg (div_nonneg (by norm_num) hn1.le) (Real.rpow_nonneg hq.le _)

end YauGap.Sampling
