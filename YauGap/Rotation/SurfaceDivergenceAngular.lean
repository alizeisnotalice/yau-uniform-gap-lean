module
public import YauGap.Rotation.SurfaceDivergenceContinuity

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_transport_tangent {x y z:V}(hx:‖x‖=1)
    (hs:0≤⟪x,y⟫_ℝ):
    ⟪x,directSphereTransport y x z⟫_ℝ=0:=by
  unfold directSphereTransport
  rw [inner_sub_right,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hx,one_pow]
  field_simp [show 1+⟪x,y⟫_ℝ≠0 by linarith] <;> ring

/-- Exact equality with the paper's angular defect after the target surface
projection, on the effective support of the short spherical kernel. -/
theorem surfaceDivergence_projected_normal_angle {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {x y:V}(hx:x∈M)(hy:y∈M)(hs:0≤⟪x,y⟫_ℝ):
    ‖surfaceTangent M x (directSphereTransport y x (outwardSphereNormal M c y))‖=
      projectedRegular_angle M c x y:=by
  let ν:=outwardSphereNormal M c x
  let z:=directSphereTransport y x (outwardSphereNormal M c y)
  have hν:=outwardSphereNormal_spec hM hc hx
  have hz:⟪x,z⟫_ℝ=0:=surfaceDivergence_transport_tangent (hM.2.2.1 x hx) hs
  have hD:=surfaceDivergence_projection_decompose hM hx hν.1 hν.2.1 hν.2.2.1 z
  change z=surfaceTangent M x z+⟪ν,z⟫_ℝ•ν+⟪x,z⟫_ℝ•x at hD
  rw [hz,zero_smul,add_zero] at hD
  unfold projectedRegular_angle rootWedgeTangential
  change ‖surfaceTangent M x z‖=‖z-⟪ν,z⟫_ℝ•ν‖
  have he:z-⟪ν,z⟫_ℝ•ν=surfaceTangent M x z:=by
    exact sub_eq_of_eq_add hD
  rw [he]

/-- The differentiated error is bounded by the actual angular kernel,
with no surface-dependent curvature constant. -/
theorem surfaceKernelNormalLimit_angle_bound {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(hx:x∈M)(hy:y∈M):
    ‖surfaceKernelNormalLimit M c weight t k x y‖≤
      |deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ)| * 
        projectedRegular_angle M c x y:=by
  by_cases hs:0≤⟪x,y⟫_ℝ
  · unfold surfaceKernelNormalLimit
    rw [norm_smul,Real.norm_eq_abs,surfaceDivergence_projected_normal_angle hM hc hx hy hs]
    exact mul_le_mul_of_nonneg_right
      (wedgeNormalCoefficient_abs_bound (hM.2.2.1 x hx) (hM.2.2.1 y hy)
        (outwardSphereNormal_spec hM hc hy).1)
      (projectedRegular_angle_nonneg x y)
  · have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by
      rw [←arccos_zero];exact arccos_le_arccos (le_of_not_ge hs)
    have hD:=wedge_radialGreen_derivative_outer n hw ht htπ hI (htπ.trans hA)
    simp [surfaceKernelNormalLimit,wedgeNormalCoefficient,hD]

end YauGap.Rotation
