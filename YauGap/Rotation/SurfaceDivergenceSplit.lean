module
public import YauGap.Rotation.SurfaceDivergencePotential

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_transport_add (x y u v:V):
    directSphereTransport y x (u+v)=directSphereTransport y x u+directSphereTransport y x v:=by
  unfold directSphereTransport
  rw [inner_add_right,add_div,add_smul]
  abel

theorem surfaceDivergence_transport_smul (x y u:V)(a:ℝ):
    directSphereTransport y x (a•u)=a•directSphereTransport y x u:=by
  unfold directSphereTransport
  rw [real_inner_smul_right,smul_sub,smul_smul]
  congr 1; ring

theorem surfaceDivergence_transport_chord {x y:V}(hx:‖x‖=1)(hy:‖y‖=1)
    (hs:0≤⟪x,y⟫_ℝ):
    directSphereTransport y x (x-⟪x,y⟫_ℝ • y)= -(y-⟪x,y⟫_ℝ • x):=by
  let s:=⟪x,y⟫_ℝ
  have hne:1+s≠0:=by dsimp[s];linarith
  have hI:⟪x,x-s•y⟫_ℝ=1-s^2:=by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,one_pow]
    dsimp[s];ring
  unfold directSphereTransport
  change x-s•y-(⟪x,x-s•y⟫_ℝ/(1+s))•(x+y)=_
  rw [hI,show (1-s^2)/(1+s)=1-s by field_simp [hne];ring]
  change x-s•y-(1-s)•(x+y)= -(y-s•x)
  module

theorem surfaceDivergence_tangent_position {M:Set V}(hM:Hypersurface M){q:V}(hq:q∈M):
    surfaceTangent M q q=0:=by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 q hq
  rw [surfaceTangent_eq_chart hX hu]
  exact tangentProjection_position_eq_zero
    ((hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp))
    (Filter.Eventually.mono (hX.1.mem_nhds hu) fun w hw=>
      hM.2.2.1 _ (Area.patch_image_subset hX Subset.rfl ⟨w,hw,rfl⟩))

theorem surfaceKernelRegularized_source_gradient {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (x:V){y:V}(hy:y∈M)(j:ℕ):
    surfaceGradient M (surfaceKernelRegularized weight t k x j) y=
      deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ • surfaceTangent M y x:=by
  have hU:y∈ball (0:V) (3/2):=by
    rw [mem_ball,dist_zero_right,hM.2.2.1 y hy];norm_num
  have he:surfaceKernelRegularized weight t k x j=ᶠ[𝓝 y]
      (surfaceRegularizedAngle n weight t k j) ∘ (innerSL ℝ x):=by
    filter_upwards [isOpen_ball.mem_nhds hU] with z hz
    have hb:= (surfaceKernelBump n).one_of_mem_closedBall
      (show z∈closedBall (0:V) (3/2) from ball_subset_closedBall hz)
    simp [surfaceKernelRegularized,surfaceRegularizedAngle,wedgeAngleScalar,wedgeActualGreen,hb]
  have hd:=((surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j).differentiable_one _).hasDerivAt.comp_hasFDerivAt
    y (innerSL ℝ x).hasFDerivAt
  unfold surfaceGradient gradient
  rw [he.fderiv_eq,hd.fderiv]
  rw [map_smul,map_smul]
  congr 2
  exact (InnerProductSpace.toDual ℝ V).symm_apply_apply x

/-- Pointwise signed tangent/normal split of the regularized derivative,
valid also on the physical diagonal (where the cutoff derivative is zero). -/
theorem surfaceKernelRegularized_gradient_split {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(hx:x∈M)(hy:y∈M)(j:ℕ):
    let a:=deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ
    let N:=outwardSphereNormal M c y
    a • surfaceTangent M x y =
      -surfaceTangent M x (directSphereTransport y x (surfaceGradient M (surfaceKernelRegularized weight t k x j) y))-
      (a*⟪N,x⟫_ℝ) • surfaceTangent M x (directSphereTransport y x N):=by
  dsimp only
  let a:=deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ
  let N:=outwardSphereNormal M c y
  let T:=surfaceTangent M x
  have hν:=outwardSphereNormal_spec hM hc hy
  have hνt:⟪N,y⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_left.mp hν.2.2.1
  have hp:=surfaceDivergence_tangent_position hM hx
  rw [surfaceKernelRegularized_source_gradient hM hw ht htπ hI x hy j]
  change a • T y= -T (directSphereTransport y x (a•surfaceTangent M y x))-
      (a*⟪N,x⟫_ℝ) • T (directSphereTransport y x N)
  by_cases hs:0≤⟪x,y⟫_ℝ
  · have hD:=surfaceDivergence_projection_decompose hM hy hν.1 hν.2.1 hν.2.2.1 x
    have hD':x-⟪x,y⟫_ℝ • y=surfaceTangent M y x+⟪N,x⟫_ℝ • N:=by
      rw [real_inner_comm x y] at hD
      have hh:=congrArg (fun u=>u-⟪x,y⟫_ℝ • y) hD
      change x-⟪x,y⟫_ℝ•y=_ at hh
      simpa only [add_sub_cancel_right] using hh
    have hTR:=congrArg (fun z=>T (directSphereTransport y x z)) hD'
    rw [surfaceDivergence_transport_chord (hM.2.2.1 x hx) (hM.2.2.1 y hy) hs,map_neg,
      map_sub,map_smul,show T x=0 from hp,smul_zero,sub_zero,
      surfaceDivergence_transport_add,surfaceDivergence_transport_smul,map_add,map_smul] at hTR
    rw [surfaceDivergence_transport_smul,map_smul,←smul_smul,←smul_neg,←smul_sub]
    congr 1
    have hh:=congrArg Neg.neg hTR
    simpa only [neg_neg,neg_add_rev,sub_eq_add_neg,add_comm] using hh
  · have ha:a=0:=surfaceRegularizedAngle_deriv_zero htπ j (lt_of_not_ge hs)
    simp [ha,directSphereTransport]

end YauGap.Rotation
