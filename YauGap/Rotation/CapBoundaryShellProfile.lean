module
public import YauGap.Rotation.CapBoundaryShellRadial
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace YauGap.Rotation

private theorem capTransition_d₁ (u:ℝ) (hu:u∉Icc (0:ℝ) 1):
    deriv Real.smoothTransition u=0 := by
  rcases not_and_or.mp hu with ha|ha
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (lt_of_not_ge ha)] with z hz
    exact Real.smoothTransition.zero_of_nonpos hz.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge ha)] with z hz
    exact Real.smoothTransition.one_of_one_le hz.le

private theorem capTransition_d₂ (u:ℝ) (hu:u∉Icc (0:ℝ) 1):
    deriv (deriv Real.smoothTransition) u=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with z hz
  exact capTransition_d₁ z hz

private theorem capTransition_d₁_C1 : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (show ContDiff ℝ (1+1) Real.smoothTransition from Real.smoothTransition.contDiff).deriv'

private theorem capTransition_d₂_C0 : Continuous (deriv (deriv Real.smoothTransition)) :=
    capTransition_d₁_C1.continuous_deriv_one

private theorem capTransition_deriv_one : deriv Real.smoothTransition 1=0 := by
  have hClosed : IsClosed {u:ℝ|deriv Real.smoothTransition u=0}:=
    isClosed_eq capTransition_d₁_C1.continuous continuous_const
  have hh : Ioi (1:ℝ) ⊆ {u:ℝ|deriv Real.smoothTransition u=0}:=by
    intro u hu
    exact capTransition_d₁ u (fun H=>not_le_of_gt hu H.2)
  have hSub:=closure_minimal hh hClosed
  rw [closure_Ioi] at hSub
  exact hSub le_rfl

def capTransitionProfile1 (u:ℝ):ℝ:=deriv Real.smoothTransition u

def capTransitionProfile2 (u:ℝ):ℝ:=-u*deriv (deriv Real.smoothTransition) u

def capTransitionProfile3 (u:ℝ):ℝ:=2*capTransitionProfile1 u-capTransitionProfile2 u

theorem capTransitionProfile1_continuous : Continuous capTransitionProfile1 :=
  capTransition_d₁_C1.continuous

theorem capTransitionProfile2_continuous : Continuous capTransitionProfile2 :=
  continuous_id.neg.mul capTransition_d₂_C0

theorem capTransitionProfile3_continuous : Continuous capTransitionProfile3 :=
  (continuous_const.mul capTransitionProfile1_continuous).sub capTransitionProfile2_continuous

theorem capTransitionProfile1_zero (u:ℝ) (hu:u∉Icc (0:ℝ) 1):
    capTransitionProfile1 u=0 := capTransition_d₁ u hu

theorem capTransitionProfile2_zero (u:ℝ) (hu:u∉Icc (0:ℝ) 1):
    capTransitionProfile2 u=0 := by simp [capTransitionProfile2,capTransition_d₂ u hu]

theorem capTransitionProfile3_zero (u:ℝ) (hu:u∉Icc (0:ℝ) 1):
    capTransitionProfile3 u=0 := by simp [capTransitionProfile3,capTransitionProfile1_zero u hu,capTransitionProfile2_zero u hu]

theorem capTransitionProfile1_mass : (∫ u in (0:ℝ)..1,capTransitionProfile1 u)=1 := by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=Real.smoothTransition) (f':=capTransitionProfile1) (a:=0) (b:=1)
    (fun u _=>(Real.smoothTransition.contDiff.differentiable_one u).hasDerivAt)
    (capTransitionProfile1_continuous.intervalIntegrable 0 1)
  simpa [Real.smoothTransition.one,Real.smoothTransition.zero] using H

theorem capTransitionProfile2_mass : (∫ u in (0:ℝ)..1,capTransitionProfile2 u)=1 := by
  let H (u:ℝ):ℝ:=Real.smoothTransition u-u*deriv Real.smoothTransition u
  have h (u:ℝ):HasDerivAt H (capTransitionProfile2 u) u:=by
    have hd₁ := (Real.smoothTransition.contDiff.differentiable_one u).hasDerivAt
    have hd₂ := (capTransition_d₁_C1.differentiable_one u).hasDerivAt
    have H' := hd₁.sub ((hasDerivAt_id u).mul hd₂)
    change HasDerivAt H _ u at H'
    convert H' using 1
    simp only [capTransitionProfile2,id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>h u)
    (capTransitionProfile2_continuous.intervalIntegrable 0 1)]
  simp [H,capTransition_deriv_one,Real.smoothTransition.one,Real.smoothTransition.zero]

theorem capTransitionProfile3_mass : (∫ u in (0:ℝ)..1,capTransitionProfile3 u)=1 := by
  unfold capTransitionProfile3
  rw [intervalIntegral.integral_sub
    (capTransitionProfile1_continuous.const_mul 2 |>.intervalIntegrable _ _)
    (capTransitionProfile2_continuous.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,capTransitionProfile1_mass,capTransitionProfile2_mass]
  norm_num

/-- The derivative profiles after the true dilation x↦x/t. -/
theorem capTransition_deriv_scaled {t:ℝ} (ht:0<t) (s:ℝ):
    deriv (fun x:ℝ=>Real.smoothTransition (x/t)) s = capTransitionProfile1 (s/t)/t := by
  have hh := (Real.smoothTransition.contDiff.differentiable_one (s/t)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const t)
  change HasDerivAt (fun x:ℝ=>Real.smoothTransition (x/t))
    (deriv Real.smoothTransition (s/t) * (1/t)) s at hh
  rw [hh.deriv,capTransitionProfile1]
  ring

theorem capTransition_second_scaled {t:ℝ} (ht:0<t) (s:ℝ):
    -s*deriv (deriv (fun x:ℝ=>Real.smoothTransition (x/t))) s=capTransitionProfile2 (s/t)/t := by
  have he : deriv (fun x:ℝ=>Real.smoothTransition (x/t))=fun s=>deriv Real.smoothTransition (s/t)/t:=by
    funext u
    exact capTransition_deriv_scaled ht u
  rw [he]
  have hh := ((capTransition_d₁_C1.differentiable_one (s/t)).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const t)).div_const t
  change HasDerivAt (fun x:ℝ=>deriv Real.smoothTransition (x/t)/t)
    (deriv (deriv Real.smoothTransition) (s/t)*(1/t)/t) s at hh
  rw [hh.deriv]
  unfold capTransitionProfile2
  ring

theorem capTransition_combo_scaled {t:ℝ} (ht:0<t) (s:ℝ):
    2*deriv (fun x:ℝ=>Real.smoothTransition (x/t)) s+
      s*deriv (deriv (fun x:ℝ=>Real.smoothTransition (x/t))) s =
      capTransitionProfile3 (s/t)/t := by
  have h:=capTransition_second_scaled ht s
  rw [capTransition_deriv_scaled ht s,capTransitionProfile3]
  linarith [show (2*capTransitionProfile1 (s/t)-capTransitionProfile2 (s/t))/t
    =2*(capTransitionProfile1 (s/t)/t)-capTransitionProfile2 (s/t)/t by ring]

end YauGap.Rotation
