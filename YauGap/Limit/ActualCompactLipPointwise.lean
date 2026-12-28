module
public import YauGap.Limit.ActualCompactLipKernel

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem actualCompactLip_value_smul_limit {H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][CompleteSpace H]
    (hM:Hypersurface M){f:V→ℝ}(P:ActualProductScalarData M f)
    {K:V→H}(hK:Integrable K (surfaceMeasure M)):
    Tendsto (fun j=>∫ y,P.u j y • K y∂surfaceMeasure M) atTop
      (𝓝 (∫ y,f y • K y∂surfaceMeasure M)):=by
  apply tendsto_integral_of_dominated_convergence (fun y=>P.B*‖K y‖)
  · intro j
    exact (P.smooth j).continuous.aestronglyMeasurable.smul hK.aestronglyMeasurable
  · exact hK.norm.const_mul _
  · intro j
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (P.value_bound j y (hM.2.2.1 y hy)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    exact (P.value_limit y (hM.2.2.1 y hy)).smul tendsto_const_nhds

theorem actualCompactLipRemainder_integral_limit
    (hM:Hypersurface M){f:V→ℝ}(P:ActualProductScalarData M f)
    (x v:V){K:V→ℝ}(hK:Integrable K (surfaceMeasure M)):
    Tendsto (fun j=>∫ y,K y*surfaceKernelRemainder M x v (P.u j) y∂surfaceMeasure M) atTop
      (𝓝 (∫ y,K y*actualCompactLipRemainder M x v f (intrinsicTraceGradient M f) y∂surfaceMeasure M)):=by
  let μ:=surfaceMeasure M
  let a:=wedgeTransportCoeff x v
  let A(y:V):ℝ:=(n:ℝ)*⟪v,y⟫_ℝ-(n:ℝ)*a y*⟪x,y⟫_ℝ+⟪surfaceGradient M a y,x⟫_ℝ
  let B(y:V):V:=a y • x-v
  have ha:ContDiff ℝ ∞ a:=wedgeTransportCoeff_smooth x v
  have hA:ContinuousOn A M:=by
    have h1:Continuous (fun y:V=>(n:ℝ)*⟪v,y⟫_ℝ):=continuous_const.mul (innerSL ℝ v).continuous
    have h2:Continuous (fun y:V=>(n:ℝ)*a y*⟪x,y⟫_ℝ):=(continuous_const.mul ha.continuous).mul (innerSL ℝ x).continuous
    exact (h1.sub h2).continuousOn.add ((continuousOn_surfaceGradient hM.2.2.2.1 (ha.of_le (by simp))).inner continuousOn_const)
  have hB:Continuous B:=(ha.continuous.smul continuous_const).sub continuous_const
  obtain ⟨C,hC⟩:=hM.1.exists_bound_of_continuousOn hA
  obtain ⟨D,hD⟩:=hM.1.exists_bound_of_continuousOn hB.continuousOn
  let R(j:ℕ)(y:V):ℝ:=P.u j y*A y+⟪surfaceGradient M (P.u j) y,B y⟫_ℝ
  let R₀(y:V):ℝ:=f y*A y+⟪intrinsicTraceGradient M f y,B y⟫_ℝ
  have hR(j:ℕ):R j=surfaceKernelRemainder M x v (P.u j):=by
    funext y
    exact actualCompactLipRemainder_smooth M x v ((P.smooth j).of_le (by simp)) y
  have hR₀:R₀=actualCompactLipRemainder M x v f (intrinsicTraceGradient M f):=rfl
  simp_rw [←hR,←hR₀]
  apply tendsto_integral_of_dominated_convergence (fun y=>P.B*(max C 0+max D 0)*‖K y‖)
  · intro j
    have hJ:=continuousOn_surfaceGradient hM.2.2.2.1 ((P.smooth j).of_le (by simp))
    exact hK.aestronglyMeasurable.mul
      ((((P.smooth j).continuous.continuousOn.mul hA).add (hJ.inner hB.continuousOn)).aestronglyMeasurable hM.1.measurableSet)
  · exact hK.norm.const_mul _
  · intro j
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have h1:‖P.u j y*A y‖≤P.B*max C 0:=by
      rw [norm_mul]
      exact mul_le_mul (P.value_bound j y (hM.2.2.1 y hy)) ((hC y hy).trans (le_max_left _ _))
        (norm_nonneg _) P.nonneg
    have h2:‖⟪surfaceGradient M (P.u j) y,B y⟫_ℝ‖≤P.B*max D 0:=by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [←actualSpatial_intrinsic_smooth_eq hM (P.smooth j) hy]
      exact mul_le_mul (P.trace_bound j y hy) ((hD y hy).trans (le_max_left _ _)) (norm_nonneg _) P.nonneg
    have hRbd:‖R j y‖≤P.B*(max C 0+max D 0):=
      (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    rw [norm_mul,mul_comm ‖K y‖]
    exact mul_le_mul_of_nonneg_right hRbd (norm_nonneg _)
  · filter_upwards [P.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hd hy
    have hJ:Tendsto (fun j=>surfaceGradient M (P.u j) y) atTop (𝓝 (intrinsicTraceGradient M f y)):=
      hd.congr fun j=>actualSpatial_intrinsic_smooth_eq hM (P.smooth j) hy
    have hV:=(P.value_limit y (hM.2.2.1 y hy)).mul_const (A y)
    have hD':=hJ.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=B y))
    exact (hV.add hD').const_mul _

/-- Actual pointwise scalar and weak trace-kernel convergence of the same
smooth approximants at every point of the true interface. -/
theorem actualCompactLip_pointwise (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {f:V→ℝ}(P:ActualProductScalarData M f){x:V}(hx:x∈M):
    Tendsto (fun j=>wedgeActualPotential M weight t k (P.u j) x) atTop
      (𝓝 (wedgeActualPotential M weight t k f x)) ∧
    Tendsto (fun j=>surfaceKernelTraceGradient M c weight t k (P.u j) x) atTop
      (𝓝 (actualCompactLipTrace M c weight t k f (intrinsicTraceGradient M f) x)):=by
  let μ:=surfaceMeasure M
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hKI:Integrable (wedgeActualGreen weight t k x) μ:=by
    have h:=surface_divergence_kernel_integrable (P:=univ) hM hn hw ht htπ hD hκ hI hK x (hM.2.2.1 x hx)
      (fun s hs _=>by rw [Measure.restrict_univ];exact hGrowth x s hs)
    simpa only [Measure.restrict_univ] using h
  have hNI:=actualCompactLipNormal_integrable hM hc hn hw ht htπ hD hE hI hK hKd hx
  have hU := actualCompactLip_value_smul_limit hM P hKI
  have hN := actualCompactLip_value_smul_limit hM P hNI
  have hUeq(g:V→ℝ):wedgeActualPotential M weight t k g x=∫ y,g y • wedgeActualGreen weight t k x y∂μ:=by
    unfold wedgeActualPotential
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by simp [wedgeActualGreen,real_inner_comm x y,smul_eq_mul]
  constructor
  · simp_rw [hUeq];exact hU
  · have hT:Tendsto (fun j=>surfaceKernelTangentLimit M weight t k (P.u j) x) atTop
        (𝓝 (actualCompactLipTangent M weight t k f (intrinsicTraceGradient M f) x)):=by
      unfold surfaceKernelTangentLimit actualCompactLipTangent
      exact tendsto_finsetSum _ (fun i _=>(actualCompactLipRemainder_integral_limit hM P x (coordinateVector i) hKI).smul_const _)
    unfold surfaceKernelTraceGradient actualCompactLipTrace
    exact (((surfaceTangent M x).continuous.tendsto _).comp hT).neg.add hN

end YauGap.Limit
