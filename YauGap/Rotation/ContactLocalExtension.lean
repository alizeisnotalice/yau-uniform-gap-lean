module

public import YauGap.Rotation.ContactMetricNormalization
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Local smooth touching supports and local Lipschitz functions are
converted to global representatives only on the support of the test.
Neither operation changes any actual local first or second derivative. -/
@[expose] public noncomputable section
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff
namespace YauGap.Rotation

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem localContDiff_two_extension {F:E→ℝ} {x:E} (hF:ContDiffAt ℝ 2 F x) :
    ∃ G:E→ℝ,ContDiff ℝ 2 G ∧ G=ᶠ[𝓝 x]F := by
  have hgood:{y|ContDiffAt ℝ 2 F y}∈𝓝 x:=hF.eventually (by norm_num)
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hgood
  let β : ContDiffBump x:=⟨r/4,r/2,by positivity,by linarith⟩
  let G (y:E):ℝ:=β y*F y
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy:y∈tsupport (β:E→ℝ)
    · have hb:y∈ball x r:=by
        rw [β.tsupport_eq] at hy
        exact (closedBall_subset_ball (by linarith :r/2<r)) hy
      exact (show ContDiffAt ℝ 2 (β:E→ℝ) y from β.contDiffAt).mul (hball hb)
    · have H:∀ᶠ z in 𝓝 y,z∉tsupport (β:E→ℝ):=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hy
      have hEq:G=ᶠ[𝓝 y](fun _=>0):=H.mono fun z hz=>by
        have h0 : β z=0:=notMem_support.mp (fun hs=>hz (subset_tsupport _ hs))
        simp [G,h0]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  · filter_upwards [β.eventuallyEq_one] with y hy
    simp [G,hy]

theorem local_upper_support_global {u F:E→ℝ} {x:E} (hF:ContDiffAt ℝ 2 F x)
    (he:F x=u x) (hs:∀ᶠ y in 𝓝 x,u y≤F y) :
    ∃ G:E→ℝ,ContDiff ℝ 2 G ∧ G x=u x ∧
      (∀ᶠ y in 𝓝 x,u y≤G y) ∧
      fderiv ℝ G x=fderiv ℝ F x ∧ iteratedFDeriv ℝ 2 G x=iteratedFDeriv ℝ 2 F x := by
  obtain ⟨G,hG,hEq⟩:=localContDiff_two_extension hF
  refine ⟨G,hG,hEq.self_of_nhds.trans he,?_,?_,?_⟩
  · filter_upwards [hEq,hs] with y hy hsy
    rw [hy]
    exact hsy
  · exact hEq.fderiv_eq
  · exact (hEq.iteratedFDeriv ℝ 2).self_of_nhds

theorem upper_support_fderiv_eq {u F:E→ℝ} {x:E}
    (hu:DifferentiableAt ℝ u x) (hF:DifferentiableAt ℝ F x)
    (he:F x=u x) (hs:∀ᶠ y in 𝓝 x,u y≤F y) :
    fderiv ℝ F x=fderiv ℝ u x := by
  have hmin:IsLocalMin (fun y=>F y-u y) x:=by
    unfold IsLocalMin
    filter_upwards [hs] with y hy
    change F x-u x≤F y-u y
    rw [he,sub_self]
    exact sub_nonneg.mpr hy
  have H:=hmin.fderiv_eq_zero
  change fderiv ℝ (F-u) x=0 at H
  rw [fderiv_sub hF hu] at H
  exact sub_eq_zero.mp H

end YauGap.Rotation
