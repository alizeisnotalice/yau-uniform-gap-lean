module
public import YauGap.Rotation.IncrementWeakColumn
public import YauGap.Hodge.GlobalTangentialApproxBlend

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem increment_covariant_add_local {V₁ V₂:V→V}{q:V}(hq:‖q‖=1)
    (h₁:ContDiffAt ℝ 1 V₁ q)(h₂:ContDiffAt ℝ 1 V₂ q):
    covariantDerivative (fun y=>V₁ y+V₂ y) q=covariantDerivative V₁ q+covariantDerivative V₂ q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hW₁ := (contDiffAt_radialTangentField hq0 (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact h₁)).differentiableAt_one
  have hW₂ := (contDiffAt_radialTangentField hq0 (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact h₂)).differentiableAt_one
  have h := (hW₁.hasFDerivAt.add hW₂.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>radialTangentField V₁ y+radialTangentField V₂ y) q=_ at h
  rw [covariantDerivative,radialTangentField_add,h]
  apply ContinuousLinearMap.ext
  intro z
  exact map_add (sphereTangentProjection q) _ _

theorem increment_covariant_congr_sphere {V₁ V₂:V→V}{q:V}(hq:‖q‖=1)
    (h:∀ᶠ y in 𝓝 q,‖y‖=1→ roundProjection y (V₁ y)=roundProjection y (V₂ y)):
    covariantDerivative V₁ q=covariantDerivative V₂ q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hR:ContinuousAt (radialRetraction:V→V) q:=(contDiffAt_radialRetraction (k:=1) hq0).continuousAt
  have ht: Tendsto (radialRetraction:V→V) (𝓝 q) (𝓝 q):=by
    have ht := hR.tendsto
    rwa [radialRetraction_eq_self_of_norm_eq_one hq] at ht
  have hE:radialTangentField V₁ =ᶠ[𝓝 q] radialTangentField V₂:=by
    filter_upwards [ht.eventually h,isOpen_ne.mem_nhds hq0] with y hy hn
    exact hy (norm_radialRetraction hn)
  unfold covariantDerivative
  rw [hE.fderiv_eq (𝕜:=ℝ)]

/-- The regular exterior derivative of an actual Hessian column is exactly
the spherical curvature term, with no third derivative remainder. -/
theorem increment_column_exterior {f:V→ℝ}{q:V}(hq:‖q‖=1)(hf:ContDiffAt ℝ ∞ f q)(e u v:V):
    exteriorComponent (fun y=>covariantDerivative (gradient f) y e) u v q =
      tangentialJumpWedge (fun y=>⟪y,e⟫_ℝ) (gradient f) u v q:=by
  let W:=radialTangentField (gradient f)
  let a:=fun y:V=>⟪e,W y⟫_ℝ
  let s:=fun y:V=>⟪y,e⟫_ℝ
  let A:=gradient a
  let B:=fun y:V=>s y • gradient f y
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hW:ContDiffAt ℝ ∞ W q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact contDiffAt_sphereGradient_of_contDiffAt hf
  have ha:ContDiffAt ℝ ∞ a q:=contDiffAt_const.inner ℝ hW
  have hs:ContDiff ℝ ∞ s:=by
    exact contDiff_id.inner ℝ contDiff_const
  have hA:ContDiffAt ℝ 1 A q:=(contDiffAt_sphereGradient_of_contDiffAt ha).of_le (by simp)
  have hF:ContDiffAt ℝ 1 (gradient f) q:=(contDiffAt_sphereGradient_of_contDiffAt hf).of_le (by simp)
  have hB:ContDiffAt ℝ 1 B q:=(hs.contDiffAt.of_le (by simp)).smul hF
  have he:∀ᶠ y in 𝓝 q,‖y‖=1→ roundProjection y (covariantDerivative (gradient f) y e)=roundProjection y (A y+B y):=by
    filter_upwards [(hf.of_le (show (2:ℕ∞ω)≤∞ by simp)).eventually (by simp)] with y hy
    intro hy1
    rw [increment_column_eq hy1 hy e]
    have hW:W y=roundProjection y (gradient f y):=by
      unfold W radialTangentField
      rw [radialRetraction_eq_self_of_norm_eq_one hy1]
    change roundProjection y (roundGradient a y+s y • W y)=roundProjection y (gradient a y+s y • gradient f y)
    rw [roundProjection_of_tangent (by
      rw [inner_add_left,real_inner_smul_left,real_inner_comm y (roundGradient a y),
        show roundGradient a y=roundProjection y (gradient a y) from rfl,inner_roundProjection_eq_zero hy1,
        real_inner_comm y (W y),inner_radialTangentField_position, mul_zero,add_zero])]
    rw [hW]
    change roundProjection y (gradient a y)+s y • roundProjection y (gradient f y)=_
    unfold roundProjection
    simp only [inner_add_left,real_inner_smul_left,add_smul,smul_sub,smul_smul]
    abel
  unfold exteriorComponent
  rw [increment_covariant_congr_sphere hq he,increment_covariant_add_local hq hA hB]
  change ⟪u,covariantDerivative A q v+covariantDerivative B q v⟫_ℝ-
    ⟪v,covariantDerivative A q u+covariantDerivative B q u⟫_ℝ=_
  simp only [inner_add_right]
  have hSym:=covariantDerivative_gradient_symm (ha.of_le (by simp)) hq u v
  change ⟪u,covariantDerivative A q v⟫_ℝ=⟪v,covariantDerivative A q u⟫_ℝ at hSym
  rw [hSym]
  have hP:=exteriorComponent_smul hq (hs.differentiable (by simp) q) hF u v
  unfold exteriorComponent at hP
  rw [covariantDerivative_gradient_symm (hf.of_le (by simp)) hq u v,sub_self,mul_zero,zero_add] at hP
  change ⟪u,covariantDerivative B q v⟫_ℝ-⟪v,covariantDerivative B q u⟫_ℝ=_ at hP
  linarith

end YauGap.Rotation
