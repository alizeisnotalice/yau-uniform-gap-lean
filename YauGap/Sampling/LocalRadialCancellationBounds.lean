module

public import YauGap.Sampling.LocalRadialCancellationRows

/-! # Actual shell and dyadic mass estimates with a linear growth coefficient -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Set Function MeasureTheory Metric
open scoped ENNReal InnerProductSpace Topology

section Generic

variable {Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem localCancellation_dyadic_bound (η:Measure Z) [IsFiniteMeasure η]
    (n:ℕ) (p:Z) {K R a:ℝ} (hK:0≤K) (hR:0<R) (hR₁:R≤1)
    (ha:0≤a) (hna:1≤(n:ℝ)-a)
    (hGrowth:∀ s:ℝ,0<s→s≤R→η.real (closedBall p s)≤K*s^n) :
    (∫⁻ y,localInversePower a (R/2) p y∂η) ≤ ENNReal.ofReal (K*2^n) := by
  let s (j:ℕ) := volumeDyadicRadius (R/2) j
  let V (j:ℕ) := (K*2^n)*((R/2)*(1/2:ℝ)^j)
  have hs (j:ℕ):0<s j := volumeDyadicRadius_pos (half_pos hR) j
  have hsR (j:ℕ):s j≤R/2 := volumeDyadicRadius_le_start (half_pos hR).le j
  have hs₁ (j:ℕ):s j≤1 := by linarith only [hsR j,hR₁]
  have hsEq (j:ℕ):s j=(R/2)*(1/2:ℝ)^j := by
    dsimp [s,volumeDyadicRadius]
    rw [div_eq_mul_inv,one_div,inv_pow]
  have hG (j:ℕ) : η (ball p (2*s j))≤ENNReal.ofReal (K*(2*s j)^n) := by
    refine (measure_mono ball_subset_closedBall).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top η _)]
    exact ENNReal.ofReal_le_ofReal (hGrowth _ (mul_pos (by norm_num) (hs j)) (by linarith only [hsR j]))
  have hsum : Summable V := by
    have H : Summable (fun j:ℕ=>(1/2:ℝ)^j) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    exact ((H.mul_left (R/2)).mul_left (K*2^n))
  have htsum : ∑' j,V j = K*2^n*R := by
    dsimp only [V]
    rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)]
    ring
  calc
    _ ≤ ∫⁻ y,∑' j,localInversePowerAnnulus a (s j) p y∂η :=
      lintegral_mono (localInversePower_le_tsum_annulus a (half_pos hR) p)
    _ = ∑' j,∫⁻ y,localInversePowerAnnulus a (s j) p y∂η := by
      apply lintegral_tsum
      intro j
      exact ((measurable_localInversePowerAnnulus a (s j)).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    _ ≤ ∑' j,ENNReal.ofReal ((K*2^n)*(s j)^((n:ℝ)-a)) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact localInversePower_annulus_integral ha (hs j) η n K hK p (hG j)
    _ ≤ ∑' j,ENNReal.ofReal (V j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply ENNReal.ofReal_le_ofReal
      dsimp only [V]
      rw [← hsEq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (hs j).le (hs₁ j) hna) (by positivity)
    _ = ENNReal.ofReal (K*2^n*R) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j=>by dsimp [V];positivity) hsum,htsum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hR₁)

theorem localCancellation_dyadic_abs_bound (η:Measure Z) [IsFiniteMeasure η]
    (n:ℕ) (p:Z) {K R a:ℝ} (hK:0≤K) (hR:0<R) (hR₁:R≤1)
    (ha:0≤a) (hna:1≤(n:ℝ)-a)
    (hGrowth:∀ s:ℝ,0<s→s≤R→η.real (closedBall p s)≤K*s^n)
    (f:Z→ℝ) (hf:Integrable f η)
    (hF:∀ᵐ y∂η, |f y|≤{y:Z|0<dist y p ∧ dist y p<R}.indicator (fun y=>dist y p ^ (-a)) y) :
    |∫ y,f y∂η| ≤ K*2^n := by
  have hE : ∀ᵐ y∂η,ENNReal.ofReal |f y|≤localInversePower a (R/2) p y := by
    filter_upwards [hF] with y hy
    apply (ENNReal.ofReal_le_ofReal hy).trans
    have hr : 2*(R/2)=R := by ring
    by_cases H : 0<dist y p ∧ dist y p<R
    · rw [indicator_of_mem H,localInversePower,indicator_of_mem (show (p,y)∈
        {r:Z×Z|0<dist r.2 r.1 ∧ dist r.2 r.1<2*(R/2)} from by change 0<dist y p ∧ dist y p<2*(R/2); rw [hr]; exact H)]
    · rw [indicator_of_notMem H,ENNReal.ofReal_zero]
      exact zero_le
  have hI := lintegral_mono_ae hE
  have hB := localCancellation_dyadic_bound η n p hK hR hR₁ ha hna hGrowth
  have h := hI.trans hB
  rw [← ofReal_integral_eq_lintegral_ofReal hf.abs (Eventually.of_forall fun _=>abs_nonneg _)] at h
  exact (abs_integral_le_integral_abs (f:=f)).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h)

/-- A bounded contribution on a single comparable endpoint shell. The closed
ball includes all equality endpoints and the estimate is uniform in s. -/
theorem localCancellation_closedBall_const (η:Measure Z) [IsFiniteMeasure η]
    (n:ℕ) (p:Z) {K D s:ℝ} (hK:0≤K) (hD:0≤D) (hs:0<s)
    (hGrowth:η.real (closedBall p s)≤K*s^n) :
    (∫ y,(closedBall p s).indicator (fun _=>D/s^n) y∂η)≤D*K := by
  rw [integral_indicator isClosed_closedBall.measurableSet,integral_const,smul_eq_mul,
    Measure.real,Measure.restrict_apply_univ]
  calc
    _ ≤ K*s^n*(D/s^n) := mul_le_mul_of_nonneg_right (show (η (closedBall p s)).toReal ≤ K*s^n from hGrowth) (by positivity)
    _ = _ := by field_simp <;> ring

theorem localCancellation_two_shell_abs_bound (η:Measure Z) [IsFiniteMeasure η]
    (n:ℕ) (p:Z) {K D e b:ℝ} (hK:0≤K) (hD:0≤D) (he:0<e) (hb:0<b)
    (hGe:η.real (closedBall p e)≤K*e^n)
    (hGb:η.real (closedBall p b)≤K*b^n)
    (f:Z→ℝ) (hf:Integrable f η)
    (hF:∀ᵐ y∂η, |f y|≤(closedBall p e).indicator (fun _=>D/e^n) y +
      (closedBall p b).indicator (fun _=>D/b^n) y) :
    |∫ y,f y∂η|≤2*D*K := by
  have hE : Integrable ((closedBall p e).indicator (fun _=>D/e^n)) η :=
    (integrable_const _).indicator isClosed_closedBall.measurableSet
  have hB : Integrable ((closedBall p b).indicator (fun _=>D/b^n)) η :=
    (integrable_const _).indicator isClosed_closedBall.measurableSet
  have hI := integral_mono_ae hf.abs (hE.add hB) hF
  rw [integral_add' hE hB] at hI
  have h₁ := localCancellation_closedBall_const η n p hK hD he hGe
  have h₂ := localCancellation_closedBall_const η n p hK hD hb hGb
  exact (abs_integral_le_integral_abs (f:=f)).trans (by linarith only [hI,h₁,h₂])

end Generic

end YauGap.Sampling
