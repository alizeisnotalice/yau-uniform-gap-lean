module
public import YauGap.Rotation.IncrementWeakCompensatedExterior
public import YauGap.Hodge.WeakHessianJump

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def incrementExteriorTestField (H X Y:V→V)(q:V):V :=
  ⟪radialTangentField H q,radialTangentField X q⟫_ℝ • radialTangentField Y q-
  ⟪radialTangentField H q,radialTangentField Y q⟫_ℝ • radialTangentField X q

def incrementExteriorTestDiv (X Y:V→V)(q:V):V :=
  covariantDerivative X q (radialTangentField Y q)-
  covariantDerivative Y q (radialTangentField X q)+
  sphereDivergence (radialTangentField Y) q • radialTangentField X q-
  sphereDivergence (radialTangentField X) q • radialTangentField Y q

theorem increment_exteriorTestField_div {H X Y:V→V}{q:V}(hq:‖q‖=1)
    (hH:ContDiffAt ℝ ∞ H q)(hX:ContDiffAt ℝ ∞ X q)(hY:ContDiffAt ℝ ∞ Y q):
    sphereDivergence (incrementExteriorTestField H X Y) q=
      exteriorComponent H (radialTangentField X q) (radialTangentField Y q) q+
      ⟪radialTangentField H q,incrementExteriorTestDiv X Y q⟫_ℝ:=by
  let A:=radialTangentField H
  let B:=radialTangentField X
  let C:=radialTangentField Y
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hA:ContDiffAt ℝ ∞ A q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hH
  have hB:ContDiffAt ℝ ∞ B q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hX
  have hC:ContDiffAt ℝ ∞ C q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hY
  have hda:=hA.differentiableAt (by simp)
  have hdb:=hB.differentiableAt (by simp)
  have hdc:=hC.differentiableAt (by simp)
  have hAt:⟪q,A q⟫_ℝ=0:=inner_radialTangentField_position H q
  have hBt:⟪q,B q⟫_ℝ=0:=inner_radialTangentField_position X q
  have hCt:⟪q,C q⟫_ℝ=0:=inner_radialTangentField_position Y q
  have hb:⟪B q,q⟫_ℝ=0:=(real_inner_comm q (B q)).trans hBt
  have hc:⟪C q,q⟫_ℝ=0:=(real_inner_comm q (C q)).trans hCt
  have hAB := hda.inner ℝ hdb
  have hAC := hda.inner ℝ hdc
  change sphereDivergence (fun y=>⟪A y,B y⟫_ℝ • C y-⟪A y,C y⟫_ℝ • B y) q=_
  have hdBC : DifferentiableAt ℝ (fun y=>⟪A y,B y⟫_ℝ • C y) q:=hAB.smul hdc
  have hdCB : DifferentiableAt ℝ (fun y=>⟪A y,C y⟫_ℝ • B y) q:=hAC.smul hdb
  rw [sphereDivergence_sub hdBC hdCB,
    sphereDivergence_smul hdc hAB hc,sphereDivergence_smul hdb hAC hb,
    fderiv_inner_apply ℝ hda hdb,fderiv_inner_apply ℝ hda hdc]
  unfold exteriorComponent incrementExteriorTestDiv
  change ⟪A q,B q⟫_ℝ*sphereDivergence C q+
    (⟪A q,fderiv ℝ B q (C q)⟫_ℝ+⟪fderiv ℝ A q (C q),B q⟫_ℝ)-
    (⟪A q,C q⟫_ℝ*sphereDivergence B q+
    (⟪A q,fderiv ℝ C q (B q)⟫_ℝ+⟪fderiv ℝ A q (B q),C q⟫_ℝ))=_
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  rw [covariantDerivative_tangent_component H hBt,covariantDerivative_tangent_component H hCt,
    covariantDerivative_tangent_component X hAt,covariantDerivative_tangent_component Y hAt,
    real_inner_comm (B q) (fderiv ℝ A q (C q)),real_inner_comm (C q) (fderiv ℝ A q (B q))]
  ring

end YauGap.Rotation
