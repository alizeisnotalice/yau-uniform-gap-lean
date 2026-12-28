module
public import YauGap.Rotation.ContactCaccioppoli
public import YauGap.Geometry.PatchTransitions

/-! Actual intrinsic derivative of an arbitrary ambient trace, using
regular chart derivatives rather than the potentially nondifferentiable
ambient logarithmic distance. Smooth transition maps give invariance
even at nondifferentiability points (both derivatives then equal zero). -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ} {M:Set (E (n+2))} {O V:Set (E n)}
 {X Y:E n→E (n+2)} {a b:E n} {f g:E (n+2)→ℝ}

theorem chartTrace_derivative_transition (hX:Patch M O X) (hY:Patch M V Y)
    (ha:a∈O) (hb:b∈V) (he:X a=Y b) :
    ∃ T:E n→E n,ContDiffAt ℝ ∞ T a ∧ T a=b ∧ (Y∘T)=ᶠ[𝓝 a]X ∧
      ((f∘Y)∘T)=ᶠ[𝓝 a](f∘X) := by
  obtain ⟨t,ht,htb,hcomp⟩:=Geometry.exists_smoothPatchTransition hX hY ha hb he
  have hEq:(Y∘t)=ᶠ[𝓝 a]X:=hcomp.mono fun _ hz=>hz.2
  refine ⟨t,ht,htb,hEq,?_⟩
  filter_upwards [hEq] with z hz
  exact congrArg f hz

theorem chartTrace_differentiable_iff (hX:Patch M O X) (hY:Patch M V Y)
    (ha:a∈O) (hb:b∈V) (he:X a=Y b) :
    DifferentiableAt ℝ (f∘X) a ↔ DifferentiableAt ℝ (f∘Y) b := by
  constructor
  · intro h
    obtain ⟨T,hT,hTa,_,hEq⟩:=chartTrace_derivative_transition (f:=f) hY hX hb ha he.symm
    have hd:DifferentiableAt ℝ (f∘X) (T b):=hTa ▸ h
    exact (hd.comp b (hT.differentiableAt (by simp))).congr_of_eventuallyEq hEq.symm
  · intro h
    obtain ⟨T,hT,hTb,_,hEq⟩:=chartTrace_derivative_transition (f:=f) hX hY ha hb he
    have hd:DifferentiableAt ℝ (f∘Y) (T a):=hTb ▸ h
    exact (hd.comp a (hT.differentiableAt (by simp))).congr_of_eventuallyEq hEq.symm

theorem chartTrace_grad_eq (hX:Patch M O X) (hY:Patch M V Y)
    (ha:a∈O) (hb:b∈V) (he:X a=Y b) :
    chartGradAlong X (f∘X) a=chartGradAlong Y (f∘Y) b := by
  by_cases hdiff:DifferentiableAt ℝ (f∘X) a
  · have hdY: DifferentiableAt ℝ (f∘Y) b:=(chartTrace_differentiable_iff hX hY ha hb he).mp hdiff
    obtain ⟨T,hT,hTb,hComp,hEq⟩:=chartTrace_derivative_transition (f:=f) hX hY ha hb he
    have hdT:=hT.differentiableAt (by simp)
    have hDY:DifferentiableAt ℝ Y (T a):=by rw [hTb];exact (hY.2.1.contDiffAt (hY.1.mem_nhds hb)).differentiableAt (by simp)
    have hdfY:DifferentiableAt ℝ (f∘Y) (T a):=by rw [hTb];exact hdY
    have hDX:= (hDY.hasFDerivAt.comp a hdT.hasFDerivAt).fderiv
    have hDF:= (hdfY.hasFDerivAt.comp a hdT.hasFDerivAt).fderiv
    rw [hComp.fderiv_eq,hTb] at hDX
    rw [hEq.fderiv_eq,hTb] at hDF
    let p:=chartGradAlong X (f∘X) a
    let q:=chartGradAlong Y (f∘Y) b
    have hPair (w:E n):⟪p-q,fderiv ℝ X a w⟫_ℝ=0:=by
      rw [inner_sub_left,show ⟪p,fderiv ℝ X a w⟫_ℝ=fderiv ℝ (f∘X) a w from chartGradAlong_inner_tangent hX ha _ _]
      have hW: fderiv ℝ X a w=fderiv ℝ Y b (fderiv ℝ T a w):=DFunLike.congr_fun hDX w
      have hW': fderiv ℝ (f∘X) a w=fderiv ℝ (f∘Y) b (fderiv ℝ T a w):=DFunLike.congr_fun hDF w
      rw [hW,hW',show ⟪q,fderiv ℝ Y b (fderiv ℝ T a w)⟫_ℝ=fderiv ℝ (f∘Y) b (fderiv ℝ T a w) from
        chartGradAlong_inner_tangent hY hb _ _,sub_self]
    have hq:tangent X a q=q:=by
      rw [patch_tangent_eq hX hY ha hb he]
      exact tangentProjection_tangent Y b _
    have hqMem:q∈LinearMap.range (fderiv ℝ X a).toLinearMap:=
      Submodule.starProjection_eq_self_iff.mp hq
    obtain ⟨w,hw⟩:=hqMem
    have hmem:p-q=fderiv ℝ X a (chartGradCoeffs X (f∘X) a-w):=by
      change fderiv ℝ X a w=q at hw
      rw [map_sub,hw]
      rfl
    have H:=hPair (chartGradCoeffs X (f∘X) a-w)
    rw [←hmem,real_inner_self_eq_norm_sq] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp H))
  · have hndY:¬DifferentiableAt ℝ (f∘Y) b:=fun h=>
      hdiff ((chartTrace_differentiable_iff hX hY ha hb he).mpr h)
    simp [chartGradAlong,chartGradCoeffs,fderiv_zero_of_not_differentiableAt hdiff,
      fderiv_zero_of_not_differentiableAt hndY,Matrix.mulVec,dotProduct]

def intrinsicTraceGradient (M:Set (E (n+2))) (f:E (n+2)→ℝ) (x:E (n+2)) : E (n+2) := by
  classical
  exact if h:∃ p,∃ O X a,Patch M O X ∧ a∈O ∧ X a=x ∧ p=chartGradAlong X (f∘X) a
    then h.choose else 0

theorem intrinsicTraceGradient_eq_chart (hX:Patch M O X) (ha:a∈O) :
    intrinsicTraceGradient M f (X a)=chartGradAlong X (f∘X) a := by
  classical
  have h:∃ p,∃ V Y b,Patch M V Y ∧ b∈V ∧ Y b=X a ∧ p=chartGradAlong Y (f∘Y) b:=
    ⟨_,O,X,a,hX,ha,rfl,rfl⟩
  unfold intrinsicTraceGradient
  rw [dite_eq_left h]
  obtain ⟨V,Y,b,hY,hb,he,hP⟩:=h.choose_spec
  exact hP.trans (chartTrace_grad_eq hY hX hb ha he)

theorem chartGradAlong_pair (hX:Patch M O X) (ha:a∈O) (p q:E n→ℝ) :
    ⟪chartGradAlong X p a,chartGradAlong X q a⟫_ℝ=
      realMetricPair (metric X a)⁻¹ (coordD p a) (coordD q a) := by
  change ⟪chartGradAlong X p a,fderiv ℝ X a (chartGradCoeffs X q a)⟫_ℝ=_
  rw [chartGradAlong_inner_tangent hX ha p (chartGradCoeffs X q a)]
  unfold chartGradCoeffs realMetricPair coordD
  simp only [_root_.map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem intrinsicTraceGradient_sq_chart (hX:Patch M O X) (ha:a∈O) :
    ‖intrinsicTraceGradient M f (X a)‖^2=Contacts.contactGradientSq X a (f∘X) := by
  rw [intrinsicTraceGradient_eq_chart hX ha,←real_inner_self_eq_norm_sq,chartGradAlong_pair hX ha]
  rfl

theorem intrinsicTraceGradient_flux_chart (hX:Patch M O X) (ha:a∈O) :
    metricFlux (chartMetricDensity X) (f∘X) (g∘X) a =
      Area.jacobian X a*⟪intrinsicTraceGradient M g (X a),intrinsicTraceGradient M f (X a)⟫_ℝ := by
  rw [intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha,
    ←real_inner_comm (chartGradAlong X (g∘X) a) (chartGradAlong X (f∘X) a),
    chartGradAlong_pair hX ha,chartFlux_pair]
  unfold realMetricPair chartMetricDensity
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end YauGap.Rotation
