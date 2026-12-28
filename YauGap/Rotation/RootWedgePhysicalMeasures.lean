module
public import YauGap.Rotation.RootWedgePotentialPhysical
public import YauGap.Limit.RescaledJumpPullback
public import YauGap.Rotation.ExponentialPhysicalMeasure

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

def rootWedgePhysicalSource (M P:Set V):Measure S:=((surfaceMeasure M).restrict P).comap Subtype.val

def rootWedgePhysicalOutput (Q:Set V):Measure S:=((sphereVolume n).restrict Q).comap Subtype.val

theorem root_wedge_source_map {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P):
    (rootWedgePhysicalSource M P).map Subtype.val=(surfaceMeasure M).restrict P:=by
  unfold rootWedgePhysicalSource
  rw [map_comap_subtypeVal isClosed_sphere.measurableSet,surfaceMeasure,
      Measure.restrict_restrict hP,Measure.restrict_restrict isClosed_sphere.measurableSet]
  congr 1
  apply inter_eq_right.mpr
  intro x hx
  exact mem_sphere_zero_iff_norm.mpr (hM.2.2.1 x hx.2)

theorem root_wedge_output_map (Q:Set V)(hQ:MeasurableSet Q):
    (rootWedgePhysicalOutput Q).map Subtype.val=(sphereVolume n).restrict Q:=by
  unfold rootWedgePhysicalOutput
  rw [map_comap_subtypeVal isClosed_sphere.measurableSet]
  change (((μHE[n+1]:Measure V).restrict (unitSphere n)).restrict Q).restrict (sphere (0:V) 1)=((μHE[n+1]:Measure V).restrict (unitSphere n)).restrict Q
  rw [Measure.restrict_restrict hQ,Measure.restrict_restrict isClosed_sphere.measurableSet]
  congr 1
  apply inter_eq_right.mpr
  intro x hx
  exact mem_sphere_zero_iff_norm.mpr hx.2

theorem root_wedge_source_finite {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P):
    IsFiniteMeasure (rootWedgePhysicalSource M P):=by
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  constructor
  have he:((rootWedgePhysicalSource M P).map Subtype.val) univ=(rootWedgePhysicalSource M P) univ:=by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  rw [←he,root_wedge_source_map hM hP]
  exact measure_lt_top _ _

theorem root_wedge_output_finite (Q:Set V)(hQ:MeasurableSet Q):
    IsFiniteMeasure (rootWedgePhysicalOutput (n:=n) Q):=by
  haveI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  constructor
  have he:((rootWedgePhysicalOutput (n:=n) Q).map Subtype.val) univ=(rootWedgePhysicalOutput (n:=n) Q) univ:=by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  rw [←he,root_wedge_output_map Q hQ]
  exact measure_lt_top _ _

theorem root_wedge_source_ae {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P):
    ∀ᵐ y:S∂rootWedgePhysicalSource M P,(y:V)∈M:=by
  have h:∀ᵐ y∂(surfaceMeasure M).restrict P,y∈M:=ae_restrict_of_ae (ae_restrict_mem hM.1.measurableSet)
  rw [←root_wedge_source_map hM hP] at h
  exact (ae_map_iff measurable_subtypeVal.aemeasurable hM.1.measurableSet).mp h

theorem root_wedge_output_off_ae {M Q:Set V}(hM:Hypersurface M)(hQ:MeasurableSet Q):
    ∀ᵐ x:S∂rootWedgePhysicalOutput (n:=n) Q,(x:V)∉M:=by
  have h:∀ᵐ x∂(sphereVolume n).restrict Q,x∉M:=ae_restrict_of_ae (ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using Limit.sphereVolume_interface_null hM))
  rw [←root_wedge_output_map Q hQ] at h
  exact (ae_map_iff measurable_subtypeVal.aemeasurable hM.1.measurableSet.compl).mp h

theorem root_wedge_source_ball {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)(x:S)(r:ℝ):
    rootWedgePhysicalSource M P (ball x r)=((surfaceMeasure M).restrict P) (ball (x:V) r):=by
  rw [←root_wedge_source_map hM hP,Measure.map_apply measurable_subtypeVal measurableSet_ball]
  rfl

theorem root_wedge_output_ball (Q:Set V)(hQ:MeasurableSet Q)(x:S)(r:ℝ):
    rootWedgePhysicalOutput (n:=n) Q (ball x r)=((sphereVolume n).restrict Q) (ball (x:V) r):=by
  rw [←root_wedge_output_map Q hQ,Measure.map_apply measurable_subtypeVal measurableSet_ball]
  rfl

end YauGap.Rotation
