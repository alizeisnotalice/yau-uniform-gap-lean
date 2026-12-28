module
public import YauGap.Rotation.SurfaceDivergenceSplit

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_transition_deriv_bound :
    ∃ B:ℝ,0≤B ∧ ∀ s,|deriv Real.smoothTransition s|≤B:=by
  have hC:Continuous (deriv Real.smoothTransition):=
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by simp)
  obtain ⟨A,hA⟩:=((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hC.abs).bddAbove
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro s
  by_cases hs:s∈Icc (0:ℝ) 1
  · exact (hA ⟨s,hs,rfl⟩).trans (le_max_right _ _)
  · have he:s<0∨1<s:=by by_contra h; push_neg at h; exact hs ⟨h.1,h.2⟩
    rcases he with h|h
    · have hE:Real.smoothTransition=ᶠ[𝓝 s] fun _=>0:=by
        filter_upwards [Iio_mem_nhds h] with z hz
        exact Real.smoothTransition.zero_of_nonpos (show z<0 from hz).le
      rw [hE.deriv_eq,deriv_const,abs_zero]; exact le_max_left _ _
    · have hE:Real.smoothTransition=ᶠ[𝓝 s] fun _=>1:=by
        filter_upwards [Ioi_mem_nhds h] with z hz
        exact Real.smoothTransition.one_of_one_le (show 1<z from hz).le
      rw [hE.deriv_eq,deriv_const,abs_zero]; exact le_max_left _ _

theorem surfaceKernelCutoff_deriv_formula (j:ℕ)(s:ℝ):
    deriv (surfaceKernelCutoff j) s=
      -((j:ℝ)+1)*deriv Real.smoothTransition ((1-s)*((j:ℝ)+1)-1):=by
  have hD:HasDerivAt (fun z:ℝ=>(1-z)*((j:ℝ)+1)-1) (-((j:ℝ)+1)) s:=by
    have hh:=(((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const ((j:ℝ)+1)).sub_const 1
    convert hh using 1 <;> first | rfl | ring
  have h:HasDerivAt (surfaceKernelCutoff j) _ s:=
    ((show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable_one _).hasDerivAt.comp s hD
  rw [h.deriv,mul_comm]

theorem surfaceKernelCutoff_deriv_support (j:ℕ)(s:ℝ)
    (h:deriv (surfaceKernelCutoff j) s≠0):
    (1-s)*((j:ℝ)+1)≤2:=by
  by_contra! hs
  have hE:surfaceKernelCutoff j=ᶠ[𝓝 s] fun _=>1:=by
    have hC:Continuous (fun z:ℝ=>(1-z)*((j:ℝ)+1)-1):=
      ((continuous_const.sub continuous_id).mul_const _).sub continuous_const
    have hgt:1<(1-s)*((j:ℝ)+1)-1:=by linarith
    filter_upwards [hC.continuousAt.tendsto (Ioi_mem_nhds hgt)] with z hz
    exact Real.smoothTransition.one_of_one_le (show 1<(1-z)*((j:ℝ)+1)-1 from hz).le
  exact h (hE.deriv_eq.trans (deriv_const _ _))

theorem surfaceKernelCutoff_deriv_eventually_zero {s:ℝ}(hs:s<1):
    ∀ᶠ j:ℕ in atTop,deriv (surfaceKernelCutoff j) s=0:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (2/(1-s))
  filter_upwards [eventually_ge_atTop N] with j hj
  by_contra h
  have hB:=surfaceKernelCutoff_deriv_support j s h
  have hlt:2/(1-s)<(j:ℝ)+1:=hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)
  have hgt:2<(j:ℝ)+1-(j:ℝ)*s-s:=by
    have ht:2<((j:ℝ)+1)*(1-s):=(div_lt_iff₀ (sub_pos.mpr hs)).mp hlt
    linarith
  nlinarith only [hB,hgt]

/-- The cutoff derivative is multiplied by TWO genuine chord factors. This
is the uniform diagonal cancellation needed for dominated convergence. -/
theorem surfaceKernelCutoff_chord_bound {x y:V}(hx:‖x‖=1)(hy:‖y‖=1)
    (B:ℝ)(hB:0≤B)(hDer:∀ s,|deriv Real.smoothTransition s|≤B)(j:ℕ):
    |deriv (surfaceKernelCutoff j) ⟪x,y⟫_ℝ| * dist x y^2≤4*B:=by
  let s:=⟪x,y⟫_ℝ
  by_cases hz:deriv (surfaceKernelCutoff j) s=0
  · change |deriv (surfaceKernelCutoff j) s| * dist x y^2≤_
    rw [hz,abs_zero,zero_mul]; positivity
  · have hp:=surfaceKernelCutoff_deriv_support j s hz
    have hd:dist x y^2=2*(1-s):=by
      rw [dist_eq_norm,norm_sub_sq_real,hx,hy]
      dsimp[s];ring
    have hb:|deriv (surfaceKernelCutoff j) s|≤((j:ℝ)+1)*B:=by
      rw [surfaceKernelCutoff_deriv_formula,abs_mul,abs_neg,abs_of_nonneg (show 0≤(j:ℝ)+1 by positivity)]
      exact mul_le_mul_of_nonneg_left (hDer _) (by positivity)
    change |deriv (surfaceKernelCutoff j) s| * dist x y^2≤_
    calc
      _≤(((j:ℝ)+1)*B)*dist x y^2:=mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _=2*B*((1-s)*((j:ℝ)+1)):=by rw [hd];ring
      _≤2*B*2:=mul_le_mul_of_nonneg_left hp (by positivity)
      _=_:=by ring

end YauGap.Rotation
