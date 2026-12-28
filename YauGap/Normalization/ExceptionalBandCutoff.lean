module

public import YauGap.Normalization.ExceptionalBandHigh

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Normalization

def exceptionalBump (R : ℝ) (x : ℝ) := amplitudeBump (x/R)

theorem exceptionalBump_smooth (R : ℝ) : ContDiff ℝ ∞ (exceptionalBump R) :=
  amplitudeBump.contDiff.comp (contDiff_id.div_const _)

theorem exceptionalBump_range (R x:ℝ) : 0≤exceptionalBump R x ∧ exceptionalBump R x≤1 :=
  ⟨amplitudeBump.nonneg,amplitudeBump.le_one⟩

theorem exceptionalBump_one {R x:ℝ} (hR:0<R) (hx:|x|≤R) :
    exceptionalBump R x=1 := by
  apply amplitudeBump.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hR]
  change |x|/R≤1
  exact (div_le_iff₀ hR).mpr (by simpa using hx)

theorem exceptionalBump_zero {R x:ℝ} (hR:0<R) (hx:2*R≤|x|) :
    exceptionalBump R x=0 := by
  change amplitudeBump (x/R)=0
  by_contra! h
  have hS : x/R∈Function.support (amplitudeBump:ℝ→ℝ) := h
  rw [amplitudeBump.support_eq,mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hR] at hS
  change |x|/R<2 at hS
  exact (not_lt_of_ge hx) ((div_lt_iff₀ hR).mp hS)

theorem exceptionalBump_deriv_bound {D:ℝ} (hD:∀x:ℝ,|deriv amplitudeBump x|≤D)
    {R:ℝ} (hR:0<R) (x:ℝ) : |deriv (exceptionalBump R) x|≤D/R := by
  have hA : Differentiable ℝ (amplitudeBump:ℝ→ℝ) := (amplitudeBump.contDiff (n:=⊤)).differentiable (by simp)
  have h := ((hA (x/R)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const R)).deriv
  change deriv (exceptionalBump R) x=deriv amplitudeBump (x/R)*(1/R) at h
  rw [h,abs_mul,abs_of_nonneg (by positivity : 0≤1/R)]
  exact (mul_le_mul_of_nonneg_right (hD _) (by positivity)).trans_eq (by ring)

theorem exceptionalBump_deriv_zero_inner {R x:ℝ} (hR:0<R) (hx:|x|<R) :
    deriv (exceptionalBump R) x=0 := by
  have hE : exceptionalBump R =ᶠ[𝓝 x] fun _=>1 := by
    filter_upwards [(continuous_abs.continuousAt.eventually (gt_mem_nhds hx))] with y hy
    exact exceptionalBump_one hR hy.le
  rw [hE.deriv_eq,deriv_const]

theorem exceptionalBump_deriv_zero_outer {R x:ℝ} (hR:0<R) (hx:2*R < |x|) :
    deriv (exceptionalBump R) x=0 := by
  have hE : exceptionalBump R =ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [(continuous_abs.continuousAt.eventually (lt_mem_nhds hx))] with y hy
    exact exceptionalBump_zero hR hy.le
  rw [hE.deriv_eq,deriv_const]

def exceptionalCutoff (ε:ℝ) (x:ℝ) := 1-exceptionalBump (ε/2) x

theorem exceptionalCutoff_smooth (ε:ℝ) : ContDiff ℝ ∞ (exceptionalCutoff ε) :=
  contDiff_const.sub (exceptionalBump_smooth _)

theorem exceptionalCutoff_range (ε x:ℝ) : 0≤exceptionalCutoff ε x ∧ exceptionalCutoff ε x≤1 := by
  obtain ⟨h₁,h₂⟩ := exceptionalBump_range (ε/2) x
  unfold exceptionalCutoff
  constructor <;> linarith

theorem exceptionalCutoff_one {ε x:ℝ} (hε:0<ε) (hx:ε≤|x|) : exceptionalCutoff ε x=1 := by
  unfold exceptionalCutoff
  rw [exceptionalBump_zero (by positivity) (by linarith),sub_zero]

theorem exceptionalCutoff_le_square {ε:ℝ} (hε:0<ε) (x:ℝ) :
    exceptionalCutoff ε x≤(4/ε^2)*x^2 := by
  by_cases h : |x|≤ε/2
  · unfold exceptionalCutoff
    rw [exceptionalBump_one (by positivity) h,sub_self]
    positivity
  · apply (exceptionalCutoff_range ε x).2.trans
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have hp := pow_le_pow_left₀ (show 0≤ε/2 by positivity) (le_of_not_ge h) 2
    rw [sq_abs] at hp
    nlinarith only [hp]

theorem exceptionalCutoff_deriv_bound {D:ℝ} (hD:∀x:ℝ,|deriv amplitudeBump x|≤D)
    {ε:ℝ} (hε:0<ε) (x:ℝ) : |deriv (exceptionalCutoff ε) x|≤D/(ε/2) := by
  have h := ((hasDerivAt_const x (1:ℝ)).sub (((exceptionalBump_smooth (ε/2)).differentiable (by simp) x).hasDerivAt)).deriv
  change deriv (exceptionalCutoff ε) x=0-deriv (exceptionalBump (ε/2)) x at h
  rw [h,zero_sub,abs_neg]
  exact exceptionalBump_deriv_bound hD (by positivity) x

end YauGap.Normalization
