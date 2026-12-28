module
public import YauGap.Rotation.RootWedgePhysicalAngle

@[expose] public noncomputable section
set_option maxHeartbeats 1200000

open MeasureTheory MeasureTheory.Measure Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

/-- The full normal family uses the actual ambient normal integral. The
Borel extension and clipping are only to define values away from the true
source, while the source support restriction is exact. -/
theorem root_wedge_physical_normal_integral_eq {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (G:V→ℝ)(hG:Measurable G)(hSupport:∀y∈M,y∉P→G y=0)
    (x:S)(hx:(x:V)∉M):
    (∫ y:S,(rootWedgeRadialFull (radialCompactGreen n weight t k) t x y*rootWedgePhysicalAngle M c x y*G y) •
      directSphereTransport (y:V) (x:V) (rootWedgeNormalExt M c y)∂rootWedgePhysicalSource M P)=
      wedgeActualNormal M c weight t k G x:=by
  classical
  let K:=radialCompactGreen n weight t k
  let f:V→V:=fun y=>(G y*deriv K (Real.arccos ⟪(x:V),y⟫_ℝ)*rootWedgePhysicalAngle M c x y) •
    directSphereTransport y x (rootWedgeNormalExt M c y)
  have hN:=root_wedge_normalExt_measurable hM hc
  have hA:Measurable (fun y:V=>rootWedgePhysicalAngle M c x y):=by
    unfold rootWedgePhysicalAngle wedgeNormalAngle wedgeAngularDirection roundProjection
    fun_prop
  have hD:Measurable (fun y:V=>deriv K (Real.arccos ⟪(x:V),y⟫_ℝ)):=
    (measurable_deriv K).comp (Real.continuous_arccos.measurable.comp ((innerSL ℝ (x:V)).continuous.measurable))
  have hT:Measurable (fun y:V=>directSphereTransport y x (rootWedgeNormalExt M c y)):=by unfold directSphereTransport;fun_prop
  have hf:Measurable f:=((hG.mul hD).mul hA).smul hT
  calc
    _=∫ y:S,f y∂rootWedgePhysicalSource M P:=by
      apply integral_congr_ae
      filter_upwards[root_wedge_source_ae hM hP] with y hy
      have he:=root_wedge_actual_normal_coefficient_eq hM hc hw ht htπ hI x y hx hy
      rw [he]

      unfold f wedgeNormalCoefficient
      rw [root_wedge_angle_eq hM hc (mem_sphere_zero_iff_norm.mp x.property) hy,root_wedge_normalExt_eq hy]
      congr 1
      ring
    _=∫ y,f y∂(surfaceMeasure M).restrict P:=by
      have hm:=integral_map (μ:=rootWedgePhysicalSource M P) measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable
      rw [root_wedge_source_map hM hP] at hm
      exact hm.symm
    _=_:=by
      unfold wedgeActualNormal
      rw [←integral_indicator hP]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
      by_cases hp:y∈P
      · rw [indicator_of_mem hp]
        unfold f wedgeNormalCoefficient
        rw [root_wedge_angle_eq hM hc (mem_sphere_zero_iff_norm.mp x.property) hy,root_wedge_normalExt_eq hy,mul_assoc]
      · have hz:=hSupport y hy hp
        simp [indicator_of_notMem hp,hz]

end YauGap.Rotation
