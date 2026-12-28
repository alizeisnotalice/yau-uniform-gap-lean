module
public import YauGap.Rotation.SurfaceDivergenceNormalLimit

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The intrinsic gradient of the actual regularized scalar integral is
exactly the projected tangential part and projected normal term. -/
theorem surfaceRegularizedPotential_gradient_split {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(j:ℕ){x:V}(hx:x∈M):
    surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x=
      -surfaceTangent M x (∫ y,G y • directSphereTransport y x
        (surfaceGradient M (surfaceKernelRegularized weight t k x j) y)∂surfaceMeasure M)+
      ∫ y,G y•surfaceKernelNormalError M c weight t k j x y∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  let a (y:V):ℝ:=deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ
  let T:=surfaceTangent M x
  let U (y:V):V:=(G y*a y)•T y
  let J:=surfaceKernelRegularized weight t k x j
  let V₀(y:V):V:=G y•directSphereTransport y x (surfaceGradient M J y)
  let N(y:V):V:=G y•surfaceKernelNormalError M c weight t k j x y
  have hU:Integrable U μ:=(surfaceRegularizedPotential_gradient hM hw ht htπ hI hG j x).1
  have hV:Integrable V₀ μ:=surfaceKernelRegularized_vector_integrable hM x (hM.2.2.1 x hx)
    (surfaceKernelRegularized_C1 hw ht htπ hI x j) hG (fun y _=>surfaceKernelRegularized_support htπ x y j)
  have hS:∀ᵐ y∂μ,U y= -T (V₀ y)+N y:=by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have h:=surfaceKernelRegularized_gradient_split hM hc hw ht htπ hI hx hy j
    change a y•T y= -T (directSphereTransport y x (surfaceGradient M J y))-
      (a y*⟪outwardSphereNormal M c y,x⟫_ℝ)•T (directSphereTransport y x (outwardSphereNormal M c y)) at h
    have h':a y•T y= -T (directSphereTransport y x (surfaceGradient M J y))+
      surfaceKernelNormalError M c weight t k j x y:=by
      rw [h]
      simp [surfaceKernelNormalError,sub_eq_add_neg,a,T]
    change (G y*a y)•T y= -T (G y•directSphereTransport y x (surfaceGradient M J y))+
      G y•surfaceKernelNormalError M c weight t k j x y
    rw [←smul_smul,h',smul_add,smul_neg,map_smul]
  have hT:Integrable (fun y=>T (V₀ y)) μ:=T.integrable_comp hV
  have hN:Integrable N μ:=(hU.add hT).congr (hS.mono fun y hy=>by
    change U y+T (V₀ y)=N y
    rw [hy];abel)
  rw [(surfaceRegularizedPotential_gradient hM hw ht htπ hI hG j x).2]
  change (∫ y,U y∂μ)= -T (∫ y,V₀ y∂μ)+∫ y,N y∂μ
  rw [←T.integral_comp_comm hV,←integral_neg]
  have hi:Integrable (fun y=> -T (V₀ y)) μ:=hT.neg
  rw [←integral_add hi hN]
  exact integral_congr_ae hS

/-- The actual pointwise limit of the regularized intrinsic gradients on M,
with the genuine compact Green and transported normal coefficient. -/
def surfaceKernelTraceGradient (M:Set V)(c:Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(x:V):V:=
  -surfaceTangent M x (surfaceKernelTangentLimit M weight t k G x)+
    ∫ y,G y•surfaceKernelNormalLimit M c weight t k x y∂surfaceMeasure M

theorem surfaceKernelTraceGradient_pointwise {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {x:V}(hx:x∈M){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Tendsto (fun j=>surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x) atTop
      (𝓝 (surfaceKernelTraceGradient M c weight t k G x)):=by
  simp_rw [surfaceRegularizedPotential_gradient_split hM hc hw ht htπ hI hG _ hx]
  unfold surfaceKernelTraceGradient
  exact (((surfaceTangent M x).continuous.tendsto _).comp
    (surfaceKernelRegularized_vector_limit hM hn hw ht htπ hD hκ hI hK x (hM.2.2.1 x hx) hG hP hSupport hRow)).neg.add
    (surfaceKernelNormalError_integral_limit hM hn hc hw ht htπ hD hE hκ hI hK hKd hx hG hP
      (fun y hy hP'=>(hSupport y hy hP').1) hRow)

/-- The actual scalar trace is the limit of the same kernel
regularizations used for the derivative (not an independently chosen
representative). -/
theorem surfaceRegularizedPotential_pointwise {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {x:V}(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Tendsto (fun j=>surfaceRegularizedPotential M weight t k G j x) atTop
      (𝓝 (wedgeActualPotential M weight t k G x)):=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let K:=wedgeActualGreen weight t k x
  let J:=surfaceKernelRegularized weight t k x
  have hRes(F:V→ℝ):(∫ y,G y*F y∂μ)=∫ y,G y*F y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [hSupport y hy hyP]
  have hEq(j:ℕ):surfaceRegularizedPotential M weight t k G j x=∫ y,G y*J j y∂μ:=by
    unfold surfaceRegularizedPotential
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have hb:surfaceKernelBump n y=1:=by
      apply (surfaceKernelBump n).one_of_mem_closedBall
      change dist y 0≤3/2
      rw [dist_zero_right,hM.2.2.1 y hy];norm_num
    simp [J,surfaceKernelRegularized,surfaceRegularizedAngle,wedgeActualGreen,wedgeAngleScalar,hb]
  have hEq':wedgeActualPotential M weight t k G x=∫ y,G y*K y∂μ:=by
    unfold wedgeActualPotential
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by simp [K,wedgeActualGreen,real_inner_comm x y]
  simp_rw [hEq,hEq',hRes]
  have hKI:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  obtain ⟨A,hA⟩:=(hM.1.image hG.continuous.norm).bddAbove
  have hA' (y:V)(hy:y∈M):‖G y‖≤max 0 A:=(hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  apply tendsto_integral_of_dominated_convergence (fun y=>max 0 A*‖K y‖)
  · intro j
    exact hG.continuous.aestronglyMeasurable.mul (surfaceKernelRegularized_C1 hw ht htπ hI x j).continuous.aestronglyMeasurable
  · exact hKI.norm.const_mul _
  · intro j
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    rw [norm_mul]
    exact mul_le_mul (hA' y hy) (surfaceKernelRegularized_abs_le weight t k x y j) (norm_nonneg _) (le_max_left _ _)
  · filter_upwards [ae_restrict_of_ae (s:=P) (surfaceKernelRegularized_ae_tendsto hM (by omega:0<n) weight t k x hx)] with y hy
    exact hy.const_mul _

end YauGap.Rotation
