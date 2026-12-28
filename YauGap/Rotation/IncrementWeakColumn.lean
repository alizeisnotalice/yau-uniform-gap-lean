module
public import YauGap.Rotation.IncrementWeakBoundaryRows
public import YauGap.Hodge.PoissonFullTensorCovariance

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem increment_column_eq {f:V→ℝ}{q:V}(hq:‖q‖=1)(hf:ContDiffAt ℝ 2 f q)(e:V):
    covariantDerivative (gradient f) q e=
      roundGradient (fun y=>⟪e,radialTangentField (gradient f) y⟫_ℝ) q+
        ⟪q,e⟫_ℝ • radialTangentField (gradient f) q:=by
  let W:=radialTangentField (gradient f)
  let a:=fun y:V=>⟪e,W y⟫_ℝ
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hW:ContDiffAt ℝ 1 W q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    let T := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv
    exact T.contDiff.contDiffAt.comp q (hf.fderiv_right (by norm_num))
  have ha:HasFDerivAt a ((innerSL ℝ e).comp (fderiv ℝ W q)) q:=
    (innerSL ℝ e).hasFDerivAt.comp q (hW.differentiableAt (by simp)).hasFDerivAt
  have hRad:fderiv ℝ a q q=0:=by
    rw [ha.fderiv,ContinuousLinearMap.comp_apply]
    change ⟪e,fderiv ℝ W q q⟫_ℝ=0
    rw [fderiv_radialTangentField_self,inner_zero_right]
  have hGrad:roundGradient a q=gradient a q:=
    sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero hRad
  apply ext_inner_left ℝ
  intro v
  rw [covariantDerivative_gradient_symm (hf.of_le (by simp)) hq v e]
  change ⟪e,sphereTangentProjection q (fderiv ℝ W q v)⟫_ℝ=
    ⟪v,roundGradient a q+⟪q,e⟫_ℝ • W q⟫_ℝ
  have hgv : ⟪v,gradient a q⟫_ℝ=fderiv ℝ a q v:=(real_inner_comm (gradient a q) v).trans inner_gradient_left
  rw [sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    hGrad,hgv,
    ha.fderiv,ContinuousLinearMap.comp_apply,inner_fderiv_radialTangentField _ (hW.differentiableAt (by simp))]
  change ⟪e,fderiv ℝ W q v⟫_ℝ-(-⟪v,W q⟫_ℝ)*⟪e,q⟫_ℝ =
    ⟪e,fderiv ℝ W q v⟫_ℝ+⟪q,e⟫_ℝ*⟪v,W q⟫_ℝ
  rw [real_inner_comm e q]
  ring

end YauGap.Rotation
