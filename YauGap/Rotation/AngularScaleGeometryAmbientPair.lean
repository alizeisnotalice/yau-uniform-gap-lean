module
public import YauGap.Rotation.AngularScaleGeometryPhysicalPair
public import YauGap.Rotation.RootWedgePhysicalMeasures

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- The actual normalized and unnormalized restricted surface laws on
the sphere differ by the one true sphere-volume normalizer. -/
theorem angularScale_surface_restrict_scale {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P):
    rootWedgePhysicalSource M P=(roundVolume n univ) •
      ((sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)) :=by
  let v:=roundVolume n univ
  have hv:v≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<v.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hFin:v≠⊤:=measure_ne_top _ _
  apply (MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).map_injective
  rw [root_wedge_source_map hM hP,Measure.map_smul,←restrict_map measurable_subtypeVal hP,sphericalSurfaceMeasure_map hM,
    Measure.restrict_smul,smul_smul,ENNReal.mul_inv_cancel hv hFin,one_smul]
  exact measurable_subtypeVal.aemeasurable

theorem angularScale_pairMass_map (η:Measure S) (Q:V→V→ℝ≥0∞) (s:ℝ):
    projectedRegular_pairMass (η.map Subtype.val) (η.map Subtype.val) Q s=
      projectedRegular_pairMass η η (fun y x=>Q y.val x.val) s:=by
  unfold projectedRegular_pairMass
  let e:MeasurableEmbedding (Subtype.val:S→V):=MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  rw [e.lintegral_map]
  apply lintegral_congr
  intro y
  rw [e.lintegral_map]
  apply lintegral_congr
  intro x
  rfl


theorem angularScale_pairMass_scale {X:Type*}[MeasurableSpace X][PseudoMetricSpace X]
    (η:Measure X)(v:ℝ≥0∞)(hv:v≠⊤)(Q:X→X→ℝ≥0∞)(s:ℝ):
    projectedRegular_pairMass (v•η) (v•η) Q s=v^2*projectedRegular_pairMass η η Q s:=by
  unfold projectedRegular_pairMass
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ hv,pow_two,mul_assoc]

end YauGap.Rotation
