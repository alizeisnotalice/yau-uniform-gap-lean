module
public import YauGap.Rotation.ProfileTangentialDualTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- On the unit sphere, the topological support of the actual C¹
ambient dual lies in the doubled-radius enlargement of the real
surface output patch. This is ambient tsupport, not merely support
relative to a surface. -/
theorem profileFarDualTest_tsupport {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ:ℝ}{k:ℝ→ℝ}(ht:0<t)(htπ:t≤π/2)(Z:V→V){y:V}(hy:‖y‖=1)
    (hOut:∀ x∈M,∀ hxP:x∈P,2*t≤dist x y):
    y∉tsupport (profileFarDualTest M P weight t δ k Z):=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  have hMems:∀ᵐ x∂μ,x∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hPems:∀ᵐ x∂μ,x∈P:=ae_restrict_mem hP
  have hE:profileFarDualTest M P weight t δ k Z=ᶠ[𝓝 y] fun _=>0:=by
    filter_upwards [ball_mem_nhds y (sq_pos_of_pos ht)] with z hz
    unfold profileFarDualTest
    apply integral_eq_zero_of_ae
    filter_upwards [hMems,hPems] with x hx hxP
    have hx1:=hM.2.2.1 x hx
    have hDist:=hOut x hx hxP
    have hInner:=profileFar_chord_sq hx1 hy
    have hsq: (2*t)^2≤dist x y^2:=pow_le_pow_left₀ (by positivity) hDist 2
    have hxy:⟪x,y⟫_ℝ≤1-2*t^2:=by nlinarith only [hsq,hInner]
    have hzy:‖z-y‖<t^2:=by rwa [mem_ball,dist_eq_norm] at hz
    have hI:=real_inner_le_norm x (z-y)
    rw [inner_sub_right,hx1,one_mul] at hI
    have hcos:⟪x,z⟫_ℝ≤Real.cos t:=by nlinarith only [hI,hxy,hzy,Real.one_sub_sq_div_two_le_cos (x:=t),sq_nonneg t]
    have hA:t≤Real.arccos ⟪x,z⟫_ℝ:=by
      rw [←Real.arccos_cos ht.le (by linarith [htπ,Real.pi_pos])]
      exact Real.arccos_le_arccos hcos
    exact profileFarDualKernel_zero htπ hA (Z x)
  exact notMem_tsupport_iff_eventuallyEq.mpr hE

end YauGap.Rotation
