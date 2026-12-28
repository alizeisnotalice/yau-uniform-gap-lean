module
public import YauGap.Rotation.AngularGlobalNormalization
public import YauGap.Rotation.AngularScaleGeometryProjector
public import YauGap.Rotation.AngularScaleGeometryAmbientPair
public import YauGap.Rotation.ProjectorVariableActualVariance
public import YauGap.Rotation.ProjectorVariableActualGeodesic

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 3000000

theorem angularGlobal_restrict_map_scale {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)(d:ℝ):
    ((ENNReal.ofReal d*roundVolume n univ) •
      (sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)).map Subtype.val =
        (ENNReal.ofReal d•surfaceMeasure M).restrict P :=by
  rw [←smul_smul,←angularScale_surface_restrict_scale hM hP,Measure.map_smul,
    root_wedge_source_map hM hP,Measure.restrict_smul]
  exact measurable_subtypeVal.aemeasurable

/-- Literal real double integral of the projector discrepancy, with both
actual physical area factors restored. -/
theorem angularGlobal_projector_pair_lintegral {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)(d s:ℝ):
    let η:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)
    let μ:=(ENNReal.ofReal d•surfaceMeasure M).restrict P
    let N:=physicalSurfaceNormal M c
    ENNReal.ofReal (∫y,∫x,({x:V|projectorVariableAngle y x<s}).indicator
      (fun x=>‖projectorVariableMatrix M c y-projectorVariableMatrix M c x‖^2) x∂μ∂μ) =
    (ENNReal.ofReal d*roundVolume n univ)^2*
      (∫⁻y,∫⁻x,({x:S|sphericalRotationDistance y x<s}).indicator
        (fun x=>ENNReal.ofReal (‖normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (N x) -
          normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (N y)‖^2)) x∂η∂η) :=by
  dsimp only
  let η:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)
  let μ:Measure V:=(ENNReal.ofReal d•surfaceMeasure M).restrict P
  let ν:Measure S:=(ENNReal.ofReal d*roundVolume n univ)•η
  let f(y x:V):ℝ:=({z:V|projectorVariableAngle y z<s}).indicator
    (fun z=>‖projectorVariableMatrix M c y-projectorVariableMatrix M c z‖^2) x
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  haveI:IsFiniteMeasure (ENNReal.ofReal d•surfaceMeasure M):=Measure.smul_finite _ ENNReal.ofReal_ne_top
  haveI:IsFiniteMeasure μ:=inferInstance
  have hPM:=projectorVariableMatrix_measurable hM hc
  have hfm:Measurable (Function.uncurry f):=by
    exact (((hPM.comp measurable_fst).sub (hPM.comp measurable_snd)).norm.pow_const 2).indicator
      (measurableSet_lt (Real.continuous_arccos.measurable.comp
        (continuous_fst.inner continuous_snd).measurable) measurable_const)
  have hfn(y x:V):0≤f y x:=by
    by_cases hx:projectorVariableAngle y x<s
    · change 0≤({z:V|projectorVariableAngle y z<s}).indicator
        (fun z=>‖projectorVariableMatrix M c y-projectorVariableMatrix M c z‖^2) x
      rw [indicator_of_mem hx]
      exact sq_nonneg _
    · simp [f,hx]
  have hfb(y x:V):f y x≤4:=by
    by_cases hx:projectorVariableAngle y x<s
    · change ({z:V|projectorVariableAngle y z<s}).indicator
        (fun z=>‖projectorVariableMatrix M c y-projectorVariableMatrix M c z‖^2) x≤4
      rw [indicator_of_mem hx]
      have h:=norm_sub_le (projectorVariableMatrix M c y) (projectorVariableMatrix M c x)
      have h':‖projectorVariableMatrix M c y-projectorVariableMatrix M c x‖≤2:=by
        linarith [projectorVariableMatrix_bound hM hc y,projectorVariableMatrix_bound hM hc x]
      exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans (by norm_num)
    · simp [f,hx]
  have hfI(y:V):Integrable (f y) μ:=(integrable_const (4:ℝ)).mono'
    (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (hfn y x)];exact hfb y x)
  have hInner(y:V):0≤∫x,f y x∂μ:=integral_nonneg (hfn y)
  have hfII:Integrable (fun y=>∫x,f y x∂μ) μ:=(integrable_const (4*μ.real univ)).mono'
    (hfm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable (ae_of_all _ fun y=>by
      rw [Real.norm_of_nonneg (hInner y)]
      calc
        _≤∫x,(4:ℝ)∂μ:=integral_mono (hfI y) (integrable_const _) (hfb y)
        _=_:=by rw [integral_const,smul_eq_mul,mul_comm])
  rw [ofReal_integral_eq_lintegral_ofReal hfII (ae_of_all _ hInner)]
  have hInt(y:V):ENNReal.ofReal (∫x,f y x∂μ)=∫⁻x,ENNReal.ofReal (f y x)∂μ:=
    ofReal_integral_eq_lintegral_ofReal (hfI y) (ae_of_all _ (hfn y))
  simp_rw [hInt]
  have hMap:ν.map Subtype.val=μ:=angularGlobal_restrict_map_scale hM hP d
  rw [←hMap]
  let emb:MeasurableEmbedding (Subtype.val:S→V):=MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  rw [emb.lintegral_map]
  have hN:∀ᵐ y:S ∂ν,(y:V)∈M:=Measure.ae_smul_measure
    (ae_restrict_of_ae (sphericalSurfaceMeasure_ae hM)) _
  have hF(y:S): (∫⁻ x,ENNReal.ofReal (f y.val x)∂ν.map Subtype.val)=
      ∫⁻x:S,ENNReal.ofReal (f y.val x.val)∂ν:=emb.lintegral_map _
  simp_rw [hF]
  have he:(∫⁻y:S,∫⁻x:S,ENNReal.ofReal (f y.val x.val)∂ν∂ν)=
      ∫⁻y:S,∫⁻x:S,({x:S|sphericalRotationDistance y x<s}).indicator
       (fun x=>ENNReal.ofReal (‖normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (physicalSurfaceNormal M c x) -
        normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (physicalSurfaceNormal M c y)‖^2)) x∂ν∂ν:=by
    apply lintegral_congr_ae
    filter_upwards [hN] with y hy
    apply lintegral_congr_ae
    filter_upwards [hN] with x hx
    by_cases hxy:sphericalRotationDistance y x<s
    · have hxy':projectorVariableAngle y.val x.val<s:=hxy
      dsimp only [f]
      rw [indicator_of_mem hxy',indicator_of_mem hxy]
      unfold projectorVariableMatrix physicalSurfaceNormal
      rw [root_wedge_normalExt_eq hy,root_wedge_normalExt_eq hx,if_pos hy,if_pos hx,norm_sub_rev]
    · have hxy':¬projectorVariableAngle y.val x.val<s:=hxy
      dsimp only [f]
      rw [indicator_of_notMem hxy',indicator_of_notMem hxy,ENNReal.ofReal_zero]
  rw [he]
  dsimp only [ν]
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),pow_two,mul_assoc]
  dsimp only [η]
  ac_rfl

end YauGap.Rotation
