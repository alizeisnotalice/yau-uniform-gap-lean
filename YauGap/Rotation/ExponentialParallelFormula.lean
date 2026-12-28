module
public import YauGap.Rotation.ExponentialMeridianDisintegration

@[expose] public noncomputable section
open Set Metric Real NormedSpace
open scoped InnerProductSpace
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "S" => sphere (0:F) 1

/-- The globally measurable rational parallel transport expression. It is
used only off the antipode (where the exact short-angle weight is zero). -/
def directSphereTransport (y x z:F):F:=
  z-(⟪x,z⟫_ℝ/(1+⟪x,y⟫_ℝ)) • (x+y)

/-- The rational expression exactly agrees with the actual central-geodesic
parallel transport, including the diagonal. -/
theorem directSphereTransport_eq_planar (y x:S) {v:F} (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {z:F} (hyz:⟪(y:F),z⟫_ℝ=0) (h:sphericalRotationDistance y x<π):
    directSphereTransport (y:F) (x:F) z=
      planarTransport (y:F) (sphericalPlaneDirection y v x) z (sphericalRotationDistance y x):=by
  let l:=sphericalRotationDistance y x
  let w:=sphericalPlaneDirection y v x
  let B:=⟪w,z⟫_ℝ
  have hy:‖(y:F)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  obtain ⟨hw,hyw⟩:=sphericalPlaneDirection_unit_tangent y hv hyv x
  have hx : (x:F)=planarArc (y:F) w l:=by
    have H:=congrArg Subtype.val (rotationEvaluation_sphericalRotationRepresentative y hv hyv x)
    rw [sphericalRotationRepresentative_eq_planeRotation] at H
    change exp (l • planarGenerator (y:F) w) (y:F)=x at H
    rw [exp_planarGenerator_apply_base hy hw hyw] at H
    exact H.symm
  have hc:⟪(x:F),(y:F)⟫_ℝ=Real.cos l:=by
    calc
      _ = ⟪(y:F),(x:F)⟫_ℝ := real_inner_comm _ _
      _ = Real.cos l := by rw [hx,inner_pole_planarArc hy hyw]
  have hd:⟪(x:F),z⟫_ℝ=Real.sin l*B:=by
    rw [hx,planarArc,inner_add_left,real_inner_smul_left,real_inner_smul_left,hyz,mul_zero,zero_add]
  have hn:1+Real.cos l≠0:=by
    have h1:(-1:ℝ)<⟪(y:F),(x:F)⟫_ℝ:=Real.arccos_lt_pi.mp h
    have hcomm : ⟪(y:F),(x:F)⟫_ℝ = ⟪(x:F),(y:F)⟫_ℝ := real_inner_comm _ _
    rw [hcomm,hc] at h1
    linarith
  let c:=Real.sin l*B/(1+Real.cos l)
  have h1:c*(1+Real.cos l)=Real.sin l*B:=by dsimp [c];field_simp [hn]
  have h2:c*Real.sin l=B*(1-Real.cos l):=by
    calc
      _=(Real.sin l^2*B)/(1+Real.cos l):=by dsimp [c];ring
      _=((1-Real.cos l^2)*B)/(1+Real.cos l):=by rw [show Real.sin l^2=1-Real.cos l^2 by linarith [Real.sin_sq_add_cos_sq l]]
      _=_:=by field_simp [hn] <;> ring
  have hxsum:(x:F)+(y:F)=(1+Real.cos l) • (y:F)+Real.sin l • w:=by
    rw [hx,planarArc]
    module
  change directSphereTransport (y:F) (x:F) z=planarTransport (y:F) w z l
  rw [directSphereTransport,hc,hd,hxsum]
  change z-c • ((1+Real.cos l) • (y:F)+Real.sin l • w)=_
  rw [smul_add,smul_smul,smul_smul,h1,h2,planarTransport,planarArcTangent]
  change _=(z-B • w)+B • ((-Real.sin l) • (y:F)+Real.cos l • w)
  module

/-- The rational transport preserves the norm of a tangent vector; the
totalized antipodal fallback is identity and is never used with nonzero kernel. -/
theorem directSphereTransport_norm (y x:S) {z:F} (hyz:⟪(y:F),z⟫_ℝ=0):
    ‖directSphereTransport (y:F) (x:F) z‖=‖z‖:=by
  let c:=1+⟪(x:F),(y:F)⟫_ℝ
  let d:=⟪(x:F),z⟫_ℝ
  have hzy:⟪z,(y:F)⟫_ℝ=0:=(real_inner_comm _ _).trans hyz
  have hd:⟪z,(x:F)+(y:F)⟫_ℝ=d:=by
    rw [inner_add_right,hzy,add_zero,real_inner_comm]
  have hS:‖(x:F)+(y:F)‖^2=2*c:=by
    rw [norm_add_sq_real,mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property]
    dsimp [c]
    ring
  by_cases hc:c=0
  · change ‖z-(d/c)•((x:F)+(y:F))‖=‖z‖
    rw [hc,div_zero,zero_smul,sub_zero]
  · have he:‖directSphereTransport (y:F) (x:F) z‖^2=‖z‖^2:=by
      change ‖z-(d/c)•((x:F)+(y:F))‖^2=‖z‖^2
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,hd,hS]
      field_simp [hc] <;> ring
    apply le_antisymm
    · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.le
    · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.ge

end YauGap.Rotation
