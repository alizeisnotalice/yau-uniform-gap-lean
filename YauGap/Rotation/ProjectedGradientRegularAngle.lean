module
public import YauGap.Rotation.ProjectedGradientRegularFrozen
public import YauGap.Rotation.RootWedgeTransport
public import YauGap.Rotation.ProjectedGradientDistanceMeasurable

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

/-- True short spherical parallel transport differs from the ambient
identity by a first-order error, for actual unit endpoints and tangent input. -/
theorem projectedRegular_transport_error {x y v:E (n+2)} (hx:‖x‖=1) (hy:‖y‖=1)
    (hv:⟪x,v⟫_ℝ=0) (hd:dist x y≤1) :
    ‖directSphereTransport x y v-v‖≤2*dist x y*‖v‖ := by
  have hDot:1≤1+⟪y,x⟫_ℝ:=by
    have hN:=norm_sub_sq_real x y
    rw [←dist_eq_norm,hx,hy] at hN
    rw [show ⟪y,x⟫_ℝ=⟪x,y⟫_ℝ from real_inner_comm _ _]
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have hV:|⟪y,v⟫_ℝ|≤dist x y*‖v‖:=by
    rw [←show ⟪y-x,v⟫_ℝ=⟪y,v⟫_ℝ by rw [inner_sub_left,hv,sub_zero]]
    rw [dist_eq_norm, norm_sub_rev x y]
    exact abs_real_inner_le_norm (y-x) v
  have hS:‖y+x‖≤2:=by
    simpa only [hx,hy,one_add_one_eq_two] using norm_add_le y x
  have hF:‖directSphereTransport x y v-v‖=
      (|⟪y,v⟫_ℝ|/(1+⟪y,x⟫_ℝ))*‖y+x‖:=by
    unfold directSphereTransport
    have he:v-(⟪y,v⟫_ℝ/(1+⟪y,x⟫_ℝ))•(y+x)-v=
      -(⟪y,v⟫_ℝ/(1+⟪y,x⟫_ℝ))•(y+x):=by module
    rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_div,abs_of_nonneg (show 0≤1+⟪y,x⟫_ℝ by linarith)]
  rw [hF]
  calc
    _≤|⟪y,v⟫_ℝ| *2:=by
      exact mul_le_mul ((div_le_self (abs_nonneg _) hDot)) hS (norm_nonneg _) (abs_nonneg _)
    _≤_:=by nlinarith

theorem projectedRegular_surfaceTangent_self_adjoint (hM:Hypersurface M) {y:E (n+2)}
    (hy:y∈M) (u v:E (n+2)) :
    ⟪surfaceTangent M y u,v⟫_ℝ=⟪u,surfaceTangent M y v⟫_ℝ := by
  obtain ⟨U,X,hP,w,hw,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hP hw]
  exact Submodule.inner_starProjection_left_eq_right _ _ _

theorem projectedRegular_surfaceTangent_normal_orthogonal (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {y:E (n+2)} (hy:y∈M) (v:E (n+2)) :
    ⟪surfaceTangent M y v,outwardSphereNormal M c y⟫_ℝ=0 := by
  rw [projectedRegular_surfaceTangent_self_adjoint hM hy,
    (outwardSphereNormal_spec hM hc hy).2.1,inner_zero_right]

/-- The exact angular defect: the norm of the back-transported actual
unit normal projected perpendicular to the center normal. -/
def projectedRegular_angle (M:Set (E (n+2))) (c:Round n→Bool) (y z:E (n+2)) : ℝ :=
  ‖rootWedgeTangential (outwardSphereNormal M c y)
      (directSphereTransport z y (outwardSphereNormal M c z))‖

theorem projectedRegular_angle_nonneg (y z:E (n+2)) : 0≤projectedRegular_angle M c y z := norm_nonneg _

theorem projectedRegular_angle_sq (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {y z:E (n+2)} (hy:y∈M) (hz:z∈M) :
    projectedRegular_angle M c y z^2 =
      1-⟪outwardSphereNormal M c y,directSphereTransport z y (outwardSphereNormal M c z)⟫_ℝ^2 := by
  have hsY:‖y‖=1:=hM.2.2.1 y hy
  have hsZ:‖z‖=1:=hM.2.2.1 z hz
  have hνY:=outwardSphereNormal_spec hM hc hy
  have hνZ:=outwardSphereNormal_spec hM hc hz
  have hOrth:⟪z,outwardSphereNormal M c z⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνZ.2.2.1
  have ht:=directSphereTransport_norm
    (⟨z,mem_sphere_zero_iff_norm.mpr hsZ⟩:sphere (0:E (n+2)) 1)
    (⟨y,mem_sphere_zero_iff_norm.mpr hsY⟩:sphere (0:E (n+2)) 1) hOrth
  unfold projectedRegular_angle
  rw [←root_wedge_unit_projection hνY.1,rootWedgeSquared,hνY.1,ht,hνZ.1,one_pow,mul_one]

/-- Exact angular jump bound for the frozen tangent component. The error
is a small geometric O(distance) term, not a bound on curvature. -/
theorem projectedRegular_angle_frozen_le (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {y z v:E (n+2)} (hy:y∈M) (hz:z∈M) (hv:‖v‖≤1)
    (hOrth:⟪v,outwardSphereNormal M c y⟫_ℝ=0) (hd:dist z y≤1) :
    |⟪v,outwardSphereNormal M c z⟫_ℝ| ≤ projectedRegular_angle M c y z+2*dist z y := by
  let N:=outwardSphereNormal M c y
  let W:=outwardSphereNormal M c z
  let T:=directSphereTransport z y W
  have hνZ:=outwardSphereNormal_spec hM hc hz
  have hWNorm:‖W‖=1:=hνZ.1
  have hWTan:⟪z,W⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνZ.2.2.1
  have hErr:‖W-T‖≤2*dist z y:=by
    rw [norm_sub_rev W T]
    simpa only [hWNorm,mul_one] using projectedRegular_transport_error (hM.2.2.1 z hz) (hM.2.2.1 y hy) hWTan hd
  have he:⟪v,T⟫_ℝ=⟪v,rootWedgeTangential N T⟫_ℝ:=by
    unfold rootWedgeTangential
    rw [inner_sub_right,real_inner_smul_right,show ⟪v,N⟫_ℝ=0 from hOrth,mul_zero,sub_zero]
  have h1:|⟪v,T⟫_ℝ|≤projectedRegular_angle M c y z:=by
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans (by
      change ‖v‖*‖rootWedgeTangential N T‖≤‖rootWedgeTangential N T‖
      exact mul_le_of_le_one_left (norm_nonneg _) hv)
  have h2:|⟪v,W-T⟫_ℝ|≤2*dist z y:=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans hErr)
  change |⟪v,W⟫_ℝ|≤_
  rw [show ⟪v,W⟫_ℝ=⟪v,T⟫_ℝ+⟪v,W-T⟫_ℝ by rw [inner_sub_right];ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end YauGap.Rotation
