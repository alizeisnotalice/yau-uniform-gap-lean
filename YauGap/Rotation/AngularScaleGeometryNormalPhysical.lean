module
public import YauGap.Rotation.AngularScaleGeometryNormalIntegral
public import YauGap.Rotation.AngularScaleGeometryAmbientPair

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def angularScaleNormalPhysical (M:Set V)(c:YauGap.Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(A:V→ℝ)(y:V):V:=
  ∫ x,A x•surfaceKernelNormalLimit M c weight t k y x∂surfaceMeasure M

theorem angularScale_normalIntegral_eq_physical {M:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)
    (A:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x)(y:S):
    angularScaleNormalIntegral M c weight t k
      (angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)) y=
      ((roundVolume n).real univ)⁻¹•angularScaleNormalPhysical M c weight t k A y.val :=by
  unfold angularScaleNormalIntegral angularScaleWeightedMeasure angularScaleNormalPhysical
  let b:S→ℝ≥0∞:=fun x=>ENNReal.ofReal (A x.val)
  let m:=sphericalSurfaceMeasure M
  let L:S→V:=fun x=>surfaceKernelNormalLimit M c weight t k y.val x.val
  have hb:Measurable b:=(hA.comp measurable_subtypeVal).ennreal_ofReal
  change (∫x:S,L x∂m.withDensity b)=_
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=m) hb (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) L]
  dsimp only [b,L,m]
  simp_rw [ENNReal.toReal_ofReal (hA0 _)]
  let f(x:V):V:=A x•surfaceKernelNormalLimit M c weight t k y.val x
  change (∫x:S,f x.val∂sphericalSurfaceMeasure M)=_
  have h:= (MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).integral_map
    (μ:=sphericalSurfaceMeasure M) f
  rw [sphericalSurfaceMeasure_map hM,integral_smul_measure,ENNReal.toReal_inv] at h
  exact h.symm

theorem angularScale_normalIntegral_physical_scale {M:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)
    (A:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x)(y:S):
    angularScaleNormalPhysical M c weight t k A y.val=
      ((roundVolume n).real univ)•angularScaleNormalIntegral M c weight t k
      (angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)) y:=by
  rw [angularScale_normalIntegral_eq_physical hM c weight t k A hA hA0 y,smul_smul,
    mul_inv_cancel₀ (roundVolume_mass_pos n).ne',one_smul]

/-- Exact weighted integration across the original normalized surface
support, for any nonnegative integrand (even if it was defined only
pointwise before choosing its measurable representative). -/
theorem angularScale_weighted_surface_lintegral {M:Set V}(hM:Hypersurface M)
    (A:V→ℝ)(hA:Measurable A)(g:V→ℝ≥0∞):
    (∫⁻ y:S,g y.val∂angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val))=
      (roundVolume n univ)⁻¹*(∫⁻ y,g y∂(surfaceMeasure M).withDensity (fun x=>ENNReal.ofReal (A x))) :=by
  unfold angularScaleWeightedMeasure
  have he:((sphericalSurfaceMeasure M).withDensity (fun x:S=>ENNReal.ofReal (A x.val))).map Subtype.val =
      (roundVolume n univ)⁻¹ • (surfaceMeasure M).withDensity (fun x=>ENNReal.ofReal (A x)):=by
    rw [←withDensity_smul_measure,←sphericalSurfaceMeasure_map hM]
    ext U hU
    rw [Measure.map_apply measurable_subtypeVal hU,withDensity_apply _ (hU.preimage measurable_subtypeVal),
      withDensity_apply _ hU,restrict_map measurable_subtypeVal hU]
    exact ((MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).lintegral_map
      (μ:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' U)) (fun x:V=>ENNReal.ofReal (A x))).symm
  rw [←(MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).lintegral_map,he,
    lintegral_smul_measure,smul_eq_mul]

end YauGap.Rotation
