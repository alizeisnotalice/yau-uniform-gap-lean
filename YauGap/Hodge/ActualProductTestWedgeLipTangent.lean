module
public import YauGap.Hodge.ActualProductTestWedgeContinuous

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual smooth tangential integration-by-parts estimate
extends to the true Lipschitz charge using its independent wall
derivative. Support need not be preserved in approximants: the
limit involves precisely the original charge and intrinsic derivative. -/
theorem actualProduct_wedge_lip_tangential_bound {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G){x:V}(hx:‖x‖=1)(hxM:x∉M):
    Integrable (fun y=>|wedgeActualGreen weight t k x y| *(|G y|+‖intrinsicTraceGradient M G y‖)) (surfaceMeasure M)∧
    ‖wedgeActualTangential M weight t k G x‖≤
      (3*(n:ℝ)+7)*∫y,|wedgeActualGreen weight t k x y| *(|G y|+‖intrinsicTraceGradient M G y‖)∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  let K:=wedgeActualGreen weight t k x
  let V₀(y:V):V:=directSphereTransport y x (surfaceGradient M K y)
  have hVI:Integrable V₀ μ:=by
    have h:=actualProduct_wedge_continuous_tangential_integrable hM hw ht htπ hI
      (G:=fun _=>(1:ℝ)) continuous_const hx hxM
    simpa only[one_smul] using h
  have hT:Tendsto (fun l=>wedgeActualTangential M weight t k (P.u l) x) atTop
    (𝓝 (wedgeActualTangential M weight t k G x)):=actualCompactLip_value_smul_limit hM P hVI
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hw ht htπ hI x hx hxM
  have hKI:Integrable K μ:=(surface_integrable_of_continuousOn hM hJ.continuous.continuousOn).congr
    (by filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy;exact (hEq y hy).self_of_nhds)
  have hGS:∀ᵐ y∂μ,Tendsto (fun l=>P.u l y) atTop (𝓝 (G y)):=by
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    exact P.value_limit y (hM.2.2.1 y hy)
  have hDS:∀ᵐ y∂μ,Tendsto (fun l=>surfaceGradient M (P.u l) y) atTop (𝓝 (intrinsicTraceGradient M G y)):=by
    filter_upwards[P.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hd hy
    exact hd.congr (fun l=>actualSpatial_intrinsic_smooth_eq hM (P.smooth l) hy)
  have hGb(y:V)(hy:y∈M):‖G y‖≤P.B:=le_of_tendsto (P.value_limit y (hM.2.2.1 y hy)).norm
    (Eventually.of_forall (fun l=>P.value_bound l y (hM.2.2.1 y hy)))
  have hDb:∀ᵐ y∂μ,‖intrinsicTraceGradient M G y‖≤P.B:=by
    filter_upwards[P.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hM'
    exact le_of_tendsto hy.norm (Eventually.of_forall (fun l=>P.trace_bound l y hM'))
  have hRLim:Tendsto (fun l=>∫y,|K y| *(|P.u l y|+‖surfaceGradient M (P.u l) y‖)∂μ) atTop
      (𝓝 (∫y,|K y| *(|G y|+‖intrinsicTraceGradient M G y‖)∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun y=>2*P.B*|K y|)
    · intro l
      exact hKI.abs.aestronglyMeasurable.mul ((P.smooth l).continuous.abs.continuousOn.add
        (continuousOn_surfaceGradient hM.2.2.2.1 ((P.smooth l).of_le (by simp))).norm |>.aestronglyMeasurable hM.1.measurableSet)
    · exact hKI.abs.const_mul _
    · intro l
      filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
      rw[Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hB:=add_le_add (P.value_bound l y (hM.2.2.1 y hy)) (P.trace_bound l y hy)
      rw[actualSpatial_intrinsic_smooth_eq hM (P.smooth l) hy,Real.norm_eq_abs] at hB
      exact (mul_le_mul_of_nonneg_left hB (abs_nonneg _)).trans_eq (by ring)
    · filter_upwards[hGS,hDS] with y hv hd
      exact ((hv.abs).add hd.norm).const_mul _
  have hRI:Integrable (fun y=>|K y| *(|G y|+‖intrinsicTraceGradient M G y‖)) μ:=by
    apply (hKI.abs.const_mul (2*P.B)).mono'
      (hKI.abs.aestronglyMeasurable.mul (hG.abs.aestronglyMeasurable.add (intrinsicTraceGradient_measurable hM G).norm.aestronglyMeasurable))
    filter_upwards[hDb,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hd hy
    change ‖|K y| *(|G y|+‖intrinsicTraceGradient M G y‖)‖≤2*P.B*|K y|
    rw[Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hB:=add_le_add (hGb y hy) hd
    rw[Real.norm_eq_abs] at hB
    exact (mul_le_mul_of_nonneg_left hB (abs_nonneg _)).trans_eq (by ring)
  refine ⟨hRI,?_⟩
  exact le_of_tendsto_of_tendsto hT.norm (hRLim.const_mul (3*(n:ℝ)+7))
    (Eventually.of_forall fun l=>wedge_actual_tangential_bound hM hw ht htπ hI ((P.smooth l).of_le (by simp)) hx hxM)

theorem actualProduct_wedge_lip_tangential_order {M:Set V}(hM:Hypersurface M)
    {weight t D:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G){x:V}(hx:‖x‖=1)(hxM:x∉M):
    ENNReal.ofReal ‖wedgeActualTangential M weight t k G x‖≤
      ENNReal.ofReal ((3*(n:ℝ)+7)*D)*(∫⁻y,wedgeOrderOneKernel n t (Real.arccos ⟪x,y⟫_ℝ)*
        ENNReal.ofReal (|G y|+‖intrinsicTraceGradient M G y‖)∂surfaceMeasure M):=by
  have hh:=actualProduct_wedge_lip_tangential_bound hM hw ht htπ hI hG P hx hxM
  refine (ENNReal.ofReal_le_ofReal hh.2).trans ?_
  rw[ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hh.1
    (ae_of_all _ fun y=>by positivity),ENNReal.ofReal_mul (by positivity : 0≤3*(n:ℝ)+7),mul_assoc]
  apply mul_le_mul_right
  rw[←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  let l:=Real.arccos ⟪x,y⟫_ℝ
  by_cases hl:0<l∧l<t
  · rw[wedgeOrderOneKernel,if_pos hl,←mul_assoc,←ENNReal.ofReal_mul hD,←ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hl.1.le _))]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (hK l hl) (by positivity)
  · have hz:radialCompactGreen n weight t k l=0:=by simp[radialCompactGreen,hl]
    simp[wedgeOrderOneKernel,hl,wedgeActualGreen,l,hz]

end YauGap.Hodge
