module
public import YauGap.Hodge.ActualProductTestLipRegularized

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Projected-normal convergence only needs continuity of the input;
the actual fixed-surface normal singularity has order n−1. -/
theorem actualProduct_lip_normal_limit {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {x:V}(hx:x∈M){G:V→ℝ}(hG:Continuous G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Tendsto (fun j=>∫ y,G y•surfaceKernelNormalError M c weight t k j x y∂surfaceMeasure M) atTop
      (𝓝 (∫ y,G y•surfaceKernelNormalLimit M c weight t k x y∂surfaceMeasure M)):=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let J:=fun j=>surfaceKernelNormalError M c weight t k j x
  let L:=surfaceKernelNormalLimit M c weight t k x
  have hRes (F:V→V):(∫ y,G y•F y∂μ)=∫ y,G y•F y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [hSupport y hy hyP]
  change Tendsto (fun j=>∫ y,G y•J j y∂μ) atTop (𝓝 (∫ y,G y•L y∂μ))
  simp_rw [hRes]
  obtain ⟨C,hC⟩:=surfaceDivergence_normal_lipschitz hM hc
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  obtain ⟨A,hA⟩:=(hM.1.image hG.norm).bddAbove
  have hA' (y:V)(hy:y∈M):‖G y‖≤max 0 A:=(hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  let C₁:ℝ:=((C:ℝ)+2)*(4*B*D+E)
  have hI' := surfaceDivergence_order_row_integrable ν (n-1) ht hκ x (fun s hs hst=>by
    simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow s hs hst)
  have hMems:∀ᵐ y∂ν,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hne:∀ᵐ y∂ν,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
    rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
  apply tendsto_integral_of_dominated_convergence (fun y=>((max 0 A)*C₁)*(rootWedgeMetricTruncated (n-1) t x y).toReal)
  · intro j
    exact hG.aestronglyMeasurable.smul
      ((surfaceKernelNormalError_aestronglyMeasurable hM hc hw ht htπ hI x j).mono_measure Measure.restrict_le_self)
  · exact hI'.const_mul _
  · intro j
    filter_upwards [hMems,hne] with y hy hxy
    rw [norm_smul,←mul_assoc]
    exact mul_le_mul (hA' y hy)
      (surfaceKernelNormalError_bound hM hn hc hC hw ht htπ hD hE hB hI hK hKd hDer hx hy hxy.symm j)
      (norm_nonneg _) (le_max_left _ _) |>.trans_eq (by ring)
  · filter_upwards [hMems,hne] with y hy hxy
    apply tendsto_const_nhds.congr'
    filter_upwards [surfaceKernelNormalError_eventually_eq hM hc hw ht htπ hI hx hy hxy.symm] with j hj
    change _=G y•surfaceKernelNormalError M c weight t k j x y
    rw [hj]


/-- The true co-normal integrated remainder is measurable and bounded
at a fixed pole using only the actual separate intrinsic derivative
bound in the fixed-surface Lip data. -/
theorem actualProduct_lip_remainder_bounded {M:Set V}(hM:Hypersurface M)
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G)(x v:V):
    let R:=actualCompactLipRemainder M x v G (intrinsicTraceGradient M G)
    AEStronglyMeasurable R (surfaceMeasure M)∧
      ∃B:ℝ,0≤B∧∀ᵐ y∂surfaceMeasure M,‖R y‖≤B:=by
  dsimp only
  let μ:=surfaceMeasure M
  let a:=wedgeTransportCoeff x v
  let A(y:V):ℝ:=(n:ℝ)*⟪v,y⟫_ℝ-(n:ℝ)*a y*⟪x,y⟫_ℝ+⟪surfaceGradient M a y,x⟫_ℝ
  let B(y:V):V:=a y•x-v
  have ha:ContDiff ℝ ∞ a:=wedgeTransportCoeff_smooth x v
  have hA:ContinuousOn A M:=by
    have h1:Continuous (fun y:V=>(n:ℝ)*⟪v,y⟫_ℝ):=continuous_const.mul (innerSL ℝ v).continuous
    have h2:Continuous (fun y:V=>(n:ℝ)*a y*⟪x,y⟫_ℝ):=(continuous_const.mul ha.continuous).mul (innerSL ℝ x).continuous
    exact (h1.sub h2).continuousOn.add ((continuousOn_surfaceGradient hM.2.2.2.1 (ha.of_le (by simp))).inner continuousOn_const)
  have hB:Continuous B:=(ha.continuous.smul continuous_const).sub continuous_const
  obtain ⟨C,hC⟩:=hM.1.exists_bound_of_continuousOn hA
  obtain ⟨D,hD⟩:=hM.1.exists_bound_of_continuousOn hB.continuousOn
  have hAM:AEStronglyMeasurable A μ:=hA.aestronglyMeasurable hM.1.measurableSet
  have hdM:Measurable (intrinsicTraceGradient M G):=intrinsicTraceGradient_measurable hM G
  refine ⟨(hG.aestronglyMeasurable.mul hAM).add (hdM.aestronglyMeasurable.inner hB.aestronglyMeasurable),P.B*(max C 0+max D 0),mul_nonneg P.nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)),?_⟩
  filter_upwards[P.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hd hy
  have hGbd:‖G y‖≤P.B:=le_of_tendsto (P.value_limit y (hM.2.2.1 y hy)).norm
    (Eventually.of_forall (fun l=>P.value_bound l y (hM.2.2.1 y hy)))
  have hdb:‖intrinsicTraceGradient M G y‖≤P.B:=le_of_tendsto hd.norm
    (Eventually.of_forall (fun l=>P.trace_bound l y hy))
  have h1:‖G y*A y‖≤P.B*max C 0:=by
    rw[norm_mul]
    exact mul_le_mul hGbd ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _) P.nonneg
  have h2:‖⟪intrinsicTraceGradient M G y,B y⟫_ℝ‖≤P.B*max D 0:=by
    rw[Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hdb ((hD y hy).trans (le_max_left _ _)) (norm_nonneg _) P.nonneg)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- True removal of the kernel truncation at a fixed wall pole for
a Lipschitz density, with the same actual derivative as in Limit. -/
theorem actualProduct_lip_trace_pointwise {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G){x:V}(hx:x∈M):
    Tendsto (fun j=>surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x) atTop
      (𝓝 (actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x)):=by
  let μ:=surfaceMeasure M
  let J:=surfaceKernelRegularized weight t k x
  let K:=wedgeActualGreen weight t k x
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hRow:∀s,0<s→s≤t→(μ.restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=
    fun s hs _=>by rw[Measure.restrict_univ];exact hGrowth x s hs
  have hKI:Integrable K μ:=by
    have h:=surface_divergence_kernel_integrable (P:=univ) hM hn hw ht htπ hD hκ hI hK x (hM.2.2.1 x hx) hRow
    simpa only[Measure.restrict_univ] using h
  have hR(v:V):Tendsto (fun j=>∫y,J j y*actualCompactLipRemainder M x v G (intrinsicTraceGradient M G) y∂μ) atTop
      (𝓝 (∫y,K y*actualCompactLipRemainder M x v G (intrinsicTraceGradient M G) y∂μ)):=by
    let R:=actualCompactLipRemainder M x v G (intrinsicTraceGradient M G)
    obtain ⟨hRm,B,hB,hBd⟩:=actualProduct_lip_remainder_bounded hM hG P x v
    apply tendsto_integral_of_dominated_convergence (fun y=>B*‖K y‖)
    · intro j
      exact (surfaceKernelRegularized_C1 hw ht htπ hI x j).continuous.aestronglyMeasurable.mul hRm
    · exact hKI.norm.const_mul _
    · intro j
      filter_upwards[hBd] with y hy
      rw[norm_mul,mul_comm]
      exact mul_le_mul hy (surfaceKernelRegularized_abs_le weight t k x y j) (norm_nonneg _) hB
    · filter_upwards[surfaceKernelRegularized_ae_tendsto hM (by omega:0<n) weight t k x (hM.2.2.1 x hx)] with y hy
      exact hy.mul_const _
  have hT:=tendsto_finsetSum (univ:Finset (Fin (n+2))) (fun i _=>(hR (coordinateVector i)).smul_const (coordinateVector i))
  have hN:=actualProduct_lip_normal_limit hM hn hc hw ht htπ hD hE hκ hI hK hKd hx hG MeasurableSet.univ (by simp) hRow
  simp_rw[actualProduct_regularized_lip_identity hM hc hw ht htπ hI hG P _ hx]
  unfold actualCompactLipTrace actualCompactLipTangent
  exact (((surfaceTangent M x).continuous.tendsto _).comp hT).neg.add hN

end YauGap.Hodge
