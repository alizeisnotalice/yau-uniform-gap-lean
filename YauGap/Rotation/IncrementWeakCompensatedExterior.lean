module
public import YauGap.Rotation.IncrementWeakColumnExterior

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem increment_column_smooth {f:V→ℝ}{q:V}(hq:‖q‖=1)(hf:ContDiffAt ℝ ∞ f q)(e:V):
    ContDiffAt ℝ ∞ (fun y=>covariantDerivative (gradient f) y e) q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hW:ContDiffAt ℝ ∞ (radialTangentField (gradient f)) q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact contDiffAt_sphereGradient_of_contDiffAt hf
  have hD:ContDiffAt ℝ ∞ (fun y=>fderiv ℝ (radialTangentField (gradient f)) y e) q:=
    (hW.fderiv_right (by simp)).clm_apply contDiffAt_const
  change ContDiffAt ℝ ∞ (fun y=> fderiv ℝ (radialTangentField (gradient f)) y e-
    ⟪y,fderiv ℝ (radialTangentField (gradient f)) y e⟫_ℝ • y) q
  exact hD.sub ((contDiffAt_id.inner ℝ hD).smul contDiffAt_id)

theorem increment_covariant_sub_local {V₁ V₂:V→V}{q:V}(hq:‖q‖=1)
    (h₁:ContDiffAt ℝ 1 V₁ q)(h₂:ContDiffAt ℝ 1 V₂ q):
    covariantDerivative (fun y=>V₁ y-V₂ y) q=covariantDerivative V₁ q-covariantDerivative V₂ q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hW₁ := (contDiffAt_radialTangentField hq0 (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact h₁)).differentiableAt_one
  have hW₂ := (contDiffAt_radialTangentField hq0 (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact h₂)).differentiableAt_one
  have h := (hW₁.hasFDerivAt.sub hW₂.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>radialTangentField V₁ y-radialTangentField V₂ y) q=_ at h
  rw [covariantDerivative,radialTangentField_sub,h]
  apply ContinuousLinearMap.ext
  intro z
  exact map_sub (sphereTangentProjection q) _ _

def incrementCompensatedColumn (g f:V→ℝ)(ξ:V→ℝ)(e q:V):V:=
  covariantDerivative (gradient g) q e-ξ q • covariantDerivative (gradient f) q e

theorem increment_compensated_exterior {g f ξ:V→ℝ}{q:V}(hq:‖q‖=1)
    (hg:ContDiffAt ℝ ∞ g q)(hf:ContDiffAt ℝ ∞ f q)(hξ:ContDiffAt ℝ ∞ ξ q)(e u v:V):
    exteriorComponent (incrementCompensatedColumn g f ξ e) u v q=
      tangentialJumpWedge (fun y=>⟪y,e⟫_ℝ) (gradient g) u v q-
      ξ q*tangentialJumpWedge (fun y=>⟪y,e⟫_ℝ) (gradient f) u v q-
      tangentialJumpWedge ξ (fun y=>covariantDerivative (gradient f) y e) u v q:=by
  let A:=fun y=>covariantDerivative (gradient g) y e
  let B:=fun y=>covariantDerivative (gradient f) y e
  have hA:ContDiffAt ℝ 1 A q:=(increment_column_smooth hq hg e).of_le (by simp)
  have hB:ContDiffAt ℝ 1 B q:=(increment_column_smooth hq hf e).of_le (by simp)
  have h := increment_covariant_sub_local hq hA ((hξ.of_le (by simp)).smul hB)
  change covariantDerivative (incrementCompensatedColumn g f ξ e) q=
    covariantDerivative A q-covariantDerivative (fun y=>ξ y • B y) q at h
  have h₁:=increment_column_exterior hq hg e u v
  have h₂:=increment_column_exterior hq hf e u v
  have h₃:=exteriorComponent_smul hq (hξ.differentiableAt (by simp)) hB u v
  unfold exteriorComponent at *
  rw [h]
  change ⟪u,covariantDerivative A q v-covariantDerivative (fun y=>ξ y • B y) q v⟫_ℝ-
    ⟪v,covariantDerivative A q u-covariantDerivative (fun y=>ξ y • B y) q u⟫_ℝ=_
  simp only [inner_sub_right]
  change ⟪u,covariantDerivative A q v⟫_ℝ-⟪v,covariantDerivative A q u⟫_ℝ=_ at h₁
  change ⟪u,covariantDerivative B q v⟫_ℝ-⟪v,covariantDerivative B q u⟫_ℝ=_ at h₂
  linarith [h₁,h₂,h₃, congrArg (fun z:ℝ=>ξ q*z) h₂]

end YauGap.Rotation
