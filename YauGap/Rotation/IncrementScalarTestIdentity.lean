module
public import YauGap.Rotation.IncrementWeakExteriorStokes
public import YauGap.Rotation.IncrementScalarBochner
public import YauGap.Sampling.LocalConformalProduct

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1800000

theorem increment_roundGradient_add_mul {f g:V→ℝ}
    (hf:Differentiable ℝ f)(hg:Differentiable ℝ g)(k:ℝ):
    roundGradient (fun y=>f y+k*g y)=fun q=>roundGradient f q+k • roundGradient g q:=by
  funext q
  have hD:=((hf q).hasFDerivAt.add ((hg q).hasFDerivAt.const_mul k)).fderiv
  change fderiv ℝ (fun y=>f y+k*g y) q=fderiv ℝ f q+k • fderiv ℝ g q at hD
  let P:=sphereTangentProjection q
  have hP(z:V):roundProjection q z=P z:=by rw [sphereTangentProjection_apply,roundProjection,real_inner_comm q z]
  simp only [roundGradient,hP,gradient,hD,map_add,map_smul]

theorem increment_tangent_eq {q x y:V}(hx:⟪q,x⟫_ℝ=0)(hy:⟪q,y⟫_ℝ=0)
    (h:∀v:V,⟪q,v⟫_ℝ=0→⟪x,v⟫_ℝ=⟪y,v⟫_ℝ):x=y:=by
  have hT:⟪q,x-y⟫_ℝ=0:=by rw [inner_sub_right,hx,hy,sub_zero]
  have hh:=h (x-y) hT
  have h0:⟪x-y,x-y⟫_ℝ=0:=by rw [inner_sub_left,hh,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem increment_gradient_linear (e:V):gradient (fun q:V=>⟪e,q⟫_ℝ)=fun _=>e:=by
  funext q
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  exact DFunLike.congr_fun (innerSL ℝ e).hasFDerivAt.fderiv v

theorem increment_projected_linear (e:V)(q:V):
    roundGradient (fun y:V=>⟪e,y⟫_ℝ) q=roundProjection q e:=by
  rw [roundGradient,increment_gradient_linear]

theorem increment_radial_const (e:V){q:V}(hq:‖q‖=1):
    radialTangentField (fun _=>e) q=roundProjection q e:=by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq]

theorem increment_scalarTest_covariant_const (e:V){q v:V}(hq:‖q‖=1)(hv:⟪q,v⟫_ℝ=0):
    covariantDerivative (fun _=>e) q v= -⟪e,q⟫_ℝ • v:=by
  have hc:ContDiff ℝ ∞ (fun y:V=>⟪e,y⟫_ℝ):=(innerSL ℝ e).contDiff
  apply increment_tangent_eq (q:=q)
  · change ⟪q,sphereTangentProjection q (fderiv ℝ (radialTangentField (fun _=>e)) q v)⟫_ℝ=0
    exact (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hq _)
  · rw [real_inner_smul_right,hv,mul_zero]
  intro z hz
  have hh:=covariantGradient_eq_roundHessian (hc.contDiffAt.of_le (by simp)) hq hz hv
  rw [increment_gradient_linear] at hh
  rw [real_inner_comm z (covariantDerivative (fun _=>e) q v),hh]
  unfold roundHessian
  let L:V→L[ℝ]ℝ:=innerSL ℝ e
  have hD:(fderiv ℝ (fun y:V=>⟪e,y⟫_ℝ))=fun _=>L:=funext fun y=>L.hasFDerivAt.fderiv
  rw [hD,(hasFDerivAt_const (𝕜:=ℝ) L q).fderiv]
  change 0-⟪e,q⟫_ℝ*⟪v,z⟫_ℝ=⟪(-⟪e,q⟫_ℝ)•v,z⟫_ℝ
  rw [real_inner_smul_left]
  ring

theorem increment_div_const (e:V){q:V}(hq:‖q‖=1):
    sphereDivergence (radialTangentField (fun _=>e)) q= -((n:ℝ)+1)*⟪e,q⟫_ℝ:=by
  have hc:ContDiff ℝ ∞ (fun y:V=>⟪e,y⟫_ℝ):=(innerSL ℝ e).contDiff
  have h:=sphereDivergence_radialGradient hc hq
  rw [increment_gradient_linear] at h
  rw [h,roundLaplacian_zonal_one e hq]

theorem increment_gradient_component {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V){q:V}(hq:‖q‖=1):
    roundGradient (fun y=>⟪e,roundGradient b y⟫_ℝ) q=
      covariantDerivative (gradient b) q (roundProjection q e)-⟪e,q⟫_ℝ • roundGradient b q:=by
  let F(y:V):ℝ:=⟪e,roundGradient b y⟫_ℝ
  let Y:=radialTangentField (gradient b)
  let T:=covariantDerivative (gradient b) q
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hG:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun z=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  have hF:ContDiff ℝ ∞ F:=(innerSL ℝ e).contDiff.comp hG
  have hY:ContDiffAt ℝ ∞ Y q:=contDiffAt_radialTangentField hq0
    (smooth_gradient_contDiff hb).contDiffAt
  have hYeq:Y q=roundGradient b q:=by
    change radialTangentField (gradient b) q=roundGradient b q
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  have hTanT(v:V):⟪q,T v⟫_ℝ=0:=(real_inner_comm (sphereTangentProjection q (fderiv ℝ Y q v)) q).trans
    (inner_sphereTangentProjection_position hq _)
  have hTanB:⟪q,roundGradient b q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq
  apply increment_tangent_eq (q:=q)
  · exact inner_sphereProjectedGradient_position hq
  · rw [inner_sub_right,real_inner_smul_right,hTanT,hTanB,mul_zero,sub_zero]
  intro v hv
  have hret:fderiv ℝ radialRetraction q v=v:=by
    rw [fderiv_radialRetraction_eq_roundProjection hq,roundProjection,real_inner_comm q v,hv,zero_smul,sub_zero]
  have hD: fderiv ℝ (F ∘ radialRetraction) q v=fderiv ℝ F q v:=by
    rw [fderiv_comp q (hF.differentiable (by simp) _) ((contDiffAt_radialRetraction (k:=1) hq0).differentiableAt_one),
      ContinuousLinearMap.comp_apply,hret,radialRetraction_eq_self_of_norm_eq_one hq]
  have hEq:F ∘ radialRetraction=(innerSL ℝ e) ∘ Y:=rfl
  rw [hEq,fderiv_comp q (innerSL ℝ e).differentiableAt (hY.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,innerSL_apply_apply] at hD
  have hDy: fderiv ℝ Y q v=T v-⟪v,Y q⟫_ℝ • q:=by
    change _=sphereTangentProjection q (fderiv ℝ Y q v)-_
    rw [sphereTangentProjection_apply,inner_fderiv_radialTangentField _ (hY.differentiableAt (by simp))]
    simp only [neg_smul,sub_neg_eq_add]
    change fderiv ℝ Y q v = fderiv ℝ Y q v+⟪v,Y q⟫_ℝ • q-⟪v,Y q⟫_ℝ • q
    abel
  have hTe:T (roundProjection q e)=T e:=by
    have hTq:T q=0:=covariantDerivative_position _ _
    rw [roundProjection,map_sub,map_smul,hTq,smul_zero,sub_zero]
  change ⟪roundGradient F q,v⟫_ℝ=⟪T (roundProjection q e)-⟪e,q⟫_ℝ • roundGradient b q,v⟫_ℝ
  rw [inner_roundGradient_of_tangent F hv,←hD,hDy,inner_sub_right,real_inner_smul_right,hYeq,
    inner_sub_left,real_inner_smul_left,hTe]
  change ⟪e,T v⟫_ℝ-⟪v,roundGradient b q⟫_ℝ*⟪e,q⟫_ℝ=
    ⟪T e,v⟫_ℝ-⟪e,q⟫_ℝ*⟪roundGradient b q,v⟫_ℝ
  rw [covariantDerivative_gradient_symm (hb.contDiffAt.of_le (by simp)) hq e v]
  rw [real_inner_comm (T e) v,real_inner_comm (roundGradient b q) v]
  ring

/-- Scalar component test receiver for the genuine ambient tangent column.
This is an exact pointwise elliptic algebra identity: the scalar inverse
of the component load suffices, without a separately postulated tensor
elliptic regularity theorem. -/
def incrementScalarDivTest (b:V→ℝ)(e:V)(q:V):ℝ:=
  ⟪e,roundGradient b q⟫_ℝ-((n:ℝ)-1)*(⟪e,q⟫_ℝ*b q)

theorem increment_scalar_test_identity {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V){q:V}(hq:‖q‖=1):
    incrementExteriorTestDiv (fun _=>e) (gradient b) q=
      roundLaplacian b q • roundProjection q e-
      roundGradient (incrementScalarDivTest b e) q-
      (((n:ℝ)-1)*b q) • roundProjection q e:=by
  have hY:radialTangentField (gradient b) q=roundGradient b q:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  unfold incrementExteriorTestDiv
  have hTan:⟪q,roundGradient b q⟫_ℝ=0:=inner_sphereProjectedGradient_position hq
  rw [increment_radial_const e hq,hY,increment_scalarTest_covariant_const e hq hTan,
    sphereDivergence_radialGradient hb hq,increment_div_const e hq]
  have hB:ContDiff ℝ ∞ (fun y=>⟪e,roundGradient b y⟫_ℝ):=(innerSL ℝ e).contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun z=>contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt)
  have hE:ContDiff ℝ ∞ (fun y:V=>⟪e,y⟫_ℝ):=(innerSL ℝ e).contDiff
  unfold incrementScalarDivTest
  rw [show roundGradient (fun y=>⟪e,roundGradient b y⟫_ℝ-((n:ℝ)-1)*(⟪e,y⟫_ℝ*b y)) q=
      roundGradient (fun y=>⟪e,roundGradient b y⟫_ℝ) q-
      ((n:ℝ)-1) • roundGradient (fun y=>⟪e,y⟫_ℝ*b y) q from by
        simpa only [sub_eq_add_neg,neg_mul,neg_smul] using congrFun (increment_roundGradient_add_mul (hB.differentiable (by simp)) ((hE.mul hb).differentiable (by simp)) (-((n:ℝ)-1))) q]
  rw [increment_gradient_component hb e hq,local_roundGradient_mul (hE.differentiable (by simp)) (hb.differentiable (by simp))]
  simp only [increment_projected_linear]
  module

end YauGap.Rotation
