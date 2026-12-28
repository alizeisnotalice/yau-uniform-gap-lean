module
public import YauGap.Rotation.RootWedgePhysicalMeasures

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

/-- A Borel extension of the actual outward normal, set to zero off M. -/
def rootWedgeNormalExt (M:Set V)(c:Round n→Bool)(y:V):V:=by
  classical
  exact M.piecewise (outwardSphereNormal M c) 0 y

theorem root_wedge_normalExt_measurable {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c):
    Measurable (rootWedgeNormalExt M c):=by
  classical
  exact (continuousOn_outwardSphereNormal hM hc).measurable_piecewise continuousOn_const hM.1.measurableSet

theorem root_wedge_normalExt_eq {M:Set V}{c:Round n→Bool}{y:V}(hy:y∈M):
    rootWedgeNormalExt M c y=outwardSphereNormal M c y:=by
  classical
  simp[rootWedgeNormalExt,hy]

theorem root_wedge_normalExt_ae {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P){c:Round n→Bool}(hc:GlobalSides (wall M) c):
    ∀ᵐ y:S∂rootWedgePhysicalSource M P,‖rootWedgeNormalExt M c y‖=1∧⟪(y:V),rootWedgeNormalExt M c y⟫_ℝ=0:=by
  filter_upwards[root_wedge_source_ae hM hP] with y hy
  rw [root_wedge_normalExt_eq hy]
  have h:=outwardSphereNormal_spec hM hc hy
  have hOrth : ⟪(y:V),outwardSphereNormal M c y⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp h.2.2.1
  exact ⟨h.1,hOrth⟩

/-- The measurable actual normal angle, clipped only off the physical
source; equality holds on the genuine source carrier. -/
def rootWedgePhysicalAngle (M:Set V)(c:Round n→Bool)(x y:V):ℝ:=
  max (-1) (min 1 (wedgeNormalAngle x y (rootWedgeNormalExt M c y)))

theorem root_wedge_angle_measurable {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c):
    Measurable (Function.uncurry (rootWedgePhysicalAngle M c)):=by
  have hm:=root_wedge_normalExt_measurable hM hc
  unfold rootWedgePhysicalAngle wedgeNormalAngle wedgeAngularDirection roundProjection Function.uncurry
  fun_prop

theorem root_wedge_angle_bound (M:Set V)(c:Round n→Bool)(x y:V): |rootWedgePhysicalAngle M c x y|≤1:=by
  unfold rootWedgePhysicalAngle
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem root_wedge_angle_eq {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {x y:V}(hx:‖x‖=1)(hy:y∈M):
    rootWedgePhysicalAngle M c x y = wedgeNormalAngle x y (outwardSphereNormal M c y):=by
  unfold rootWedgePhysicalAngle
  rw [root_wedge_normalExt_eq hy]
  have h:=abs_le.mp (wedgeNormalAngle_abs_le_one hx (hM.2.2.1 y hy) (outwardSphereNormal_spec hM hc hy).1)
  rw [min_eq_right h.2,max_eq_right h.1]

theorem root_wedge_actual_normal_coefficient_eq {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (x y:S)(hx:(x:V)∉M)(hy:(y:V)∈M):
    rootWedgeRadialFull (radialCompactGreen n weight t k) t x y*rootWedgePhysicalAngle M c x y=
      wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y):=by
  have hX:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hY:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hne:(x:V)≠(y:V):=fun he=>hx (he.symm ▸hy)
  have hhi:=wedge_inner_lt_one_of_off hX hY hne
  have hL:0<Real.arccos ⟪(x:V),(y:V)⟫_ℝ:=Real.arccos_pos.mpr hhi
  rw [root_wedge_angle_eq hM hc hX hy]
  unfold rootWedgeRadialFull sphericalRotationDistance wedgeNormalCoefficient
  have hcoss : Real.arccos ⟪(y:V),(x:V)⟫_ℝ = Real.arccos ⟪(x:V),(y:V)⟫_ℝ := congrArg Real.arccos (real_inner_comm _ _)
  rw [hcoss]
  by_cases H:Real.arccos ⟪(x:V),(y:V)⟫_ℝ<t
  · rw [if_pos ⟨hL,H⟩]
  · rw [if_neg (fun h=>H h.2),wedge_radialGreen_derivative_outer n hw ht htπ hI (le_of_not_gt H),zero_mul]

end YauGap.Rotation
