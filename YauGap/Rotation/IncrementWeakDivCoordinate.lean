module
public import YauGap.Rotation.IncrementWeakCompensatedExterior
public import YauGap.Hodge.PoissonLoadTrace
public import YauGap.Rotation.ExponentialPhysicalDivergence

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem increment_covariant_const {q:V}(hq:‖q‖=1)(e:V):
    covariantDerivative (fun _=>e) q= -⟪q,e⟫_ℝ • sphereTangentProjection q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hR: DifferentiableAt ℝ (radialRetraction:V→V) q:=
    (contDiffAt_radialRetraction (k:=1) hq0).differentiableAt_one
  have hD:= (hasFDerivAt_roundProjection (radialRetraction q) e).comp q hR.hasFDerivAt
  have hD': HasFDerivAt (radialTangentField (fun _ : V=>e))
      ((roundProjectionDerivative (radialRetraction q) e).comp (fderiv ℝ radialRetraction q)) q := hD
  apply ContinuousLinearMap.ext
  intro v
  rw [covariantDerivative,hD'.fderiv,radialRetraction_eq_self_of_norm_eq_one hq]
  change sphereTangentProjection q (roundProjectionDerivative q e (fderiv ℝ radialRetraction q v))=
    (-⟪q,e⟫_ℝ) • sphereTangentProjection q v
  rw [fderiv_radialRetraction_eq_roundProjection hq,roundProjectionDerivative_apply]
  have hPq:sphereTangentProjection q q=0:=by
    rw [sphereTangentProjection_apply,real_inner_self_eq_norm_sq,hq,one_pow,one_smul,sub_self]
  have hP:sphereTangentProjection q (roundProjection q v)=sphereTangentProjection q v:=by
    rw [roundProjection,map_sub,map_smul,hPq,smul_zero,sub_zero]
  rw [map_neg,map_add,map_smul,map_smul,hPq,smul_zero,add_zero,hP]
  rw [real_inner_comm e q,neg_smul]

end YauGap.Rotation
