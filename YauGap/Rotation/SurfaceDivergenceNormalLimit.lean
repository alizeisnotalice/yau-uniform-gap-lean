module
public import YauGap.Rotation.SurfaceDivergenceNormalBound
public import YauGap.Rotation.RootWedgePhysicalAngle

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_order_row_integrable {F:Type*}[PseudoMetricSpace F]
    [SecondCountableTopology F][MeasurableSpace F][BorelSpace F]
    (μ:Measure F)(d:ℕ){t κ:ℝ}(ht:0<t)(hκ:0≤κ)(x:F)
    (hRow:∀ s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1))) :
    Integrable (fun y=>(rootWedgeMetricTruncated d t x y).toReal) μ:=by
  have hKm:Measurable (rootWedgeMetricTruncated d t x):=by
    have hm:Measurable (fun y:F=>dist x y):=measurable_const.dist measurable_id
    unfold rootWedgeMetricTruncated
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  refine ⟨hKm.ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have hfin (y:F):rootWedgeMetricTruncated d t x y≠⊤:=by
    unfold rootWedgeMetricTruncated
    split_ifs <;> simp
  simp_rw [ENNReal.ofReal_toReal (hfin _)]
  exact (surface_divergence_order_row μ d ht hκ x hRow).trans_lt ENNReal.ofReal_lt_top

theorem surfaceKernelNormalError_aestronglyMeasurable {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (x:V)(j:ℕ):AEStronglyMeasurable (surfaceKernelNormalError M c weight t k j x) (surfaceMeasure M):=by
  let N:=rootWedgeNormalExt M c
  have hN:=root_wedge_normalExt_measurable hM hc
  let a:=deriv (surfaceRegularizedAngle n weight t k j)
  have ha:Measurable a:=(surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j).continuous_deriv (by simp) |>.measurable
  let E (y:V):V:=-(a ⟪x,y⟫_ℝ * ⟪N y,x⟫_ℝ) • surfaceTangent M x (directSphereTransport y x (N y))
  have hE:Measurable E:=by
    unfold E directSphereTransport
    exact (((ha.comp (innerSL ℝ x).continuous.measurable).mul (hN.inner measurable_const)).neg).smul
      ((surfaceTangent M x).continuous.measurable.comp
        (hN.sub (((measurable_const.inner hN).div (measurable_const.add (innerSL ℝ x).continuous.measurable)).smul
          (measurable_const.add measurable_id))))
  apply hE.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  simp [E,a,N,root_wedge_normalExt_eq hy,surfaceKernelNormalError]

/-- Genuine projected-normal differentiated kernel converges in the physical
surface integral at every fixed output point on M. The domination is
proved from the fixed-surface smooth normal and the actual kernel sizes. -/
theorem surfaceKernelNormalError_integral_limit {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {x:V}(hx:x∈M){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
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
  obtain ⟨A,hA⟩:=(hM.1.image hG.continuous.norm).bddAbove
  have hA' (y:V)(hy:y∈M):‖G y‖≤max 0 A:=(hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  let C₁:ℝ:=((C:ℝ)+2)*(4*B*D+E)
  have hI' := surfaceDivergence_order_row_integrable ν (n-1) ht hκ x (fun s hs hst=>by
    simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow s hs hst)
  have hMems:∀ᵐ y∂ν,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hne:∀ᵐ y∂ν,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
    rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
  apply tendsto_integral_of_dominated_convergence (fun y=>((max 0 A)*C₁)*(rootWedgeMetricTruncated (n-1) t x y).toReal)
  · intro j
    exact hG.continuous.aestronglyMeasurable.smul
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

end YauGap.Rotation
