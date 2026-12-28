module

public import YauGap.Sampling.LocalRadialStationarity
public import YauGap.Sampling.LocalRieszPower
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Comparable-endpoint smooth radial cutoffs for the stationary identities -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology ENNReal

/-- Smooth cutoff in squared chord radius, with comparably sized endpoint
transition shells. -/
def localCancellationCutoff (e b : ℝ) (q : ℝ) : ℝ :=
  Real.smoothTransition ((q-e^2/4)/(3*e^2/4)) *
    Real.smoothTransition ((b^2-q)/(3*b^2/4))

theorem localCancellationCutoff_smooth (e b : ℝ) :
    ContDiff ℝ ∞ (localCancellationCutoff e b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem localCancellationCutoff_range (e b q : ℝ) : localCancellationCutoff e b q ∈ Icc (0:ℝ) 1 := by
  unfold localCancellationCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem localCancellationCutoff_zero {e b q : ℝ} (he : 0<e) (hb : 0<b)
    (hq : q≤e^2/4 ∨ b^2≤q) : localCancellationCutoff e b q=0 := by
  unfold localCancellationCutoff
  rcases hq with H | H
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (by positivity)),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (by positivity)),mul_zero]

theorem localCancellationCutoff_one {e b q : ℝ} (he : 0<e) (hb : 0<b)
    (hq : e^2≤q ∧ q≤b^2/4) : localCancellationCutoff e b q=1 := by
  unfold localCancellationCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (show 0<3*e^2/4 by positivity)).2 (by linarith only [hq.1])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (show 0<3*b^2/4 by positivity)).2 (by linarith only [hq.2])),
    one_mul]

theorem localCancellationCutoff_deriv_zero_below {e b q : ℝ} (he : 0<e) (hb : 0<b)
    (hq : q<e^2/4) : deriv (localCancellationCutoff e b) q=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hq] with z hz
  exact localCancellationCutoff_zero he hb (Or.inl hz.le)

theorem localCancellationCutoff_deriv_zero_above {e b q : ℝ} (he : 0<e) (hb : 0<b)
    (hq : b^2<q) : deriv (localCancellationCutoff e b) q=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with z hz
  exact localCancellationCutoff_zero he hb (Or.inr hz.le)

/-- The fixed smooth transition has a genuine bounded ordinary derivative. -/
theorem localCancellation_transition_deriv_bound :
    ∃ C : ℝ, 0<C ∧ ∀ t:ℝ, |deriv Real.smoothTransition t|≤C := by
  have h : Continuous (deriv Real.smoothTransition) :=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv_one
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun t:ℝ=>|deriv Real.smoothTransition t|) h.abs.continuousOn
    (K:=Icc (0:ℝ) 1)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t=>?_⟩
  by_cases ht : t∈Icc (0:ℝ) 1
  · exact (hB (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · have hz : deriv Real.smoothTransition t=0 := by
      rcases not_and_or.mp ht with h₁|h₂
      · apply HasDerivAt.deriv
        apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h₁)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      · apply HasDerivAt.deriv
        apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h₂)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
    rw [hz,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

theorem localCancellation_transition_deriv_zero {t : ℝ} (ht : t∉Icc (0:ℝ) 1) :
    deriv Real.smoothTransition t=0 := by
  rcases not_and_or.mp ht with h₁|h₂
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (lt_of_not_ge h₁)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge h₂)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

/-- derivative bound with separate endpoint shell indicators (no logarithmic
loss across the middle annuli). -/
theorem localCancellationCutoff_deriv_bound {D : ℝ} (hD : 0≤D)
    (h : ∀ t,|deriv Real.smoothTransition t|≤D)
    {e b : ℝ} (he : 0<e) (hb : 0<b) (q : ℝ) :
    |deriv (localCancellationCutoff e b) q| ≤
      (Icc (e^2/4) (e^2)).indicator (fun _=>D/(3*e^2/4)) q +
      (Icc (b^2/4) (b^2)).indicator (fun _=>D/(3*b^2/4)) q := by
  classical
  let A := fun t:ℝ=>(t-e^2/4)/(3*e^2/4)
  let B := fun t:ℝ=>(b^2-t)/(3*b^2/4)
  have hA : HasDerivAt A (1/(3*e^2/4)) q := by
    dsimp [A]
    exact ((hasDerivAt_id q).sub_const _).div_const _
  have hB : HasDerivAt B (-1/(3*b^2/4)) q := by
    dsimp [B]
    exact ((hasDerivAt_id q).const_sub _).div_const _
  have h' := (((Real.smoothTransition.contDiff.differentiable_one (A q)).hasDerivAt.comp q hA).mul
    ((Real.smoothTransition.contDiff.differentiable_one (B q)).hasDerivAt.comp q hB)).deriv
  change deriv (localCancellationCutoff e b) q = _ at h'
  simp only [Function.comp_apply] at h'
  rw [h']
  have hU : |deriv Real.smoothTransition (A q)|/(3*e^2/4) ≤
      (Icc (e^2/4) (e^2)).indicator (fun _=>D/(3*e^2/4)) q := by
    by_cases hx : q∈Icc (e^2/4) (e^2)
    · rw [indicator_of_mem hx]
      exact div_le_div_of_nonneg_right (h _) (by positivity)
    · rw [indicator_of_notMem hx, localCancellation_transition_deriv_zero (show A q∉Icc (0:ℝ) 1 from by
        intro ha
        apply hx
        have hE : 0<3*e^2/4 := by positivity
        exact ⟨by have H := (le_div_iff₀ hE).mp ha.1; linarith,
          by have H := (div_le_iff₀ hE).mp ha.2; linarith⟩),abs_zero,zero_div]
  have hV : |deriv Real.smoothTransition (B q)|/(3*b^2/4) ≤
      (Icc (b^2/4) (b^2)).indicator (fun _=>D/(3*b^2/4)) q := by
    by_cases hx : q∈Icc (b^2/4) (b^2)
    · rw [indicator_of_mem hx]
      exact div_le_div_of_nonneg_right (h _) (by positivity)
    · rw [indicator_of_notMem hx,localCancellation_transition_deriv_zero (show B q∉Icc (0:ℝ) 1 from by
        intro hb₁
        apply hx
        have H : 0<3*b^2/4 := by positivity
        exact ⟨by have K := (div_le_iff₀ H).mp hb₁.2; linarith,
          by have K := (le_div_iff₀ H).mp hb₁.1; linarith⟩),abs_zero,zero_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤1/(3*e^2/4)),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans ?_
    rwa [mul_one_div]
  · rw [abs_mul,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _),abs_div,abs_neg,abs_one,
      abs_of_nonneg (by positivity : 0≤3*b^2/4)]
    rw [mul_one_div]
    refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans hV

/-- A singular real power multiplied by this cutoff is globally smooth,
including zero and all negative squared-radius arguments. -/
def localCancellationPower (e b a : ℝ) (q : ℝ) : ℝ :=
  localCancellationCutoff e b q * q^a

theorem localCancellationPower_smooth {e b : ℝ} (he : 0<e) (hb : 0<b) (a : ℝ) :
    ContDiff ℝ ∞ (localCancellationPower e b a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q=0
  · subst q
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show (0:ℝ)<e^2/4 by positivity)] with q hq
    change localCancellationPower e b a q=0
    rw [localCancellationPower,localCancellationCutoff_zero he hb (Or.inl hq.le),zero_mul]
  · exact (localCancellationCutoff_smooth e b).contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne hq)

theorem localCancellationPower_deriv {e b : ℝ} (he : 0<e) (hb : 0<b)
    (a q : ℝ) :
    deriv (localCancellationPower e b a) q =
      deriv (localCancellationCutoff e b) q * q^a + a * localCancellationCutoff e b q * q^(a-1) := by
  by_cases hq : q=0
  · subst q
    have heq : localCancellationPower e b a =ᶠ[𝓝 0] fun _=>0 := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<e^2/4 by positivity)] with t ht
      rw [localCancellationPower,localCancellationCutoff_zero he hb (Or.inl ht.le),zero_mul]
    rw [heq.deriv_eq,deriv_const,localCancellationCutoff_deriv_zero_below he hb (by positivity),
      localCancellationCutoff_zero he hb (Or.inl (by positivity)),zero_mul,mul_zero,zero_mul,zero_add]
  · have H := (((localCancellationCutoff_smooth e b).differentiable (by simp) q).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hq))).deriv
    exact H.trans (by ring)

end YauGap.Sampling
