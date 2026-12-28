module
public import YauGap.Rotation.AngularScaleGeometryNormalDual

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Exact pointwise-to-physical normalization for the full cross pairing
using the same normal integral as the actual compact derivative
decomposition. The two copies of m normalize by the same W, not the
surface's own total mass. -/
theorem angularScale_normalPair_physical {M:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)
    (A:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x)(F:V→V):
    (∫ y:S,⟪F y.val,angularScaleNormalIntegral M c weight t k
      (angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)) y⟫_ℝ∂sphericalSurfaceMeasure M)=
      ((roundVolume n).real univ)⁻¹^2*(∫ y,⟪F y,angularScaleNormalPhysical M c weight t k A y⟫_ℝ∂surfaceMeasure M):=by
  let W:ℝ:=(roundVolume n).real univ
  have h1(y:S):angularScaleNormalIntegral M c weight t k
      (angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)) y=
      W⁻¹•angularScaleNormalPhysical M c weight t k A y.val:=
    angularScale_normalIntegral_eq_physical hM c weight t k A hA hA0 y
  simp_rw [h1,real_inner_smul_right,integral_const_mul]
  let f(y:V):ℝ:=⟪F y,angularScaleNormalPhysical M c weight t k A y⟫_ℝ
  change W⁻¹*(∫ y:S,f y.val∂sphericalSurfaceMeasure M)=_
  have h:= (MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).integral_map
    (μ:=sphericalSurfaceMeasure M) f
  rw [sphericalSurfaceMeasure_map hM,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at h
  change W⁻¹*(∫ y:S,f y.val∂sphericalSurfaceMeasure M)=W⁻¹^2*(∫ y,f y∂surfaceMeasure M)
  rw [←h]
  dsimp [W,Measure.real]
  ring

/-- Original physical projected-normal L² energy: restoring the input
and output normalizers costs exactly W³. -/
theorem angularScale_normalNorm_physical {M:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)
    (A:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x):
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
    (∫⁻ y,(ENNReal.ofReal ‖angularScaleNormalPhysical M c weight t k A y‖)^2
       ∂(surfaceMeasure M).withDensity (fun x=>ENNReal.ofReal (A x)))=
      (roundVolume n univ)^3*(∫⁻ y,(ENNReal.ofReal ‖angularScaleNormalIntegral M c weight t k η y‖)^2∂η):=by
  dsimp only
  let W:=roundVolume n univ
  have hW:W≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<W.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hWfin:W≠⊤:=measure_ne_top _ _
  have h:=angularScale_weighted_surface_lintegral hM A hA
    (fun y=>(ENNReal.ofReal ‖angularScaleNormalPhysical M c weight t k A y‖)^2)
  have h' := congrArg (fun z:ℝ≥0∞=>W*z) h
  rw [←mul_assoc,ENNReal.mul_inv_cancel hW hWfin,one_mul] at h'
  rw [←h']
  simp_rw [angularScale_normalIntegral_physical_scale hM c weight t k A hA hA0,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (roundVolume_mass_pos n).le,ENNReal.ofReal_mul (roundVolume_mass_pos n).le,mul_pow]
  rw [lintegral_const_mul' _ _ (by simp),←mul_assoc]
  have he:ENNReal.ofReal ((roundVolume n).real univ)=W:=ENNReal.ofReal_toReal hWfin
  rw [he]
  ring

end YauGap.Rotation
