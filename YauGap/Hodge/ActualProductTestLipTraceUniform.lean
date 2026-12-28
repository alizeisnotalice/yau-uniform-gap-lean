module
public import YauGap.Hodge.ActualProductTestLipTraceLimit

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The true regularized wall bounds are uniform simultaneously in
the smooth source approximation index and the kernel truncation.
The pair of value and intrinsic derivative bounds is the actual
fixed-surface Lipschitz approximation bound. -/
theorem actualProduct_smooth_source_uniform_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {f:V→ℝ}(P:ActualProductScalarData M f)
    (hRow:∀ x∈M,∀ s,0<s→s≤t→(surfaceMeasure M) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ∃ B:ℝ,0≤B ∧ ∀ l j,∀ x∈M,
      ‖surfaceRegularizedPotential M weight t k (P.u l) j x‖≤B ∧
      ‖surfaceGradient M (surfaceRegularizedPotential M weight t k (P.u l) j) x‖≤B:=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict univ
  let b:=2*P.B
  have hb:0≤b:=mul_nonneg (by norm_num) P.nonneg
  obtain ⟨C,hC⟩:=surfaceDivergence_normal_lipschitz hM hc
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  let R:=2*(2:ℝ)^(n-1)*κ*t
  let X:ℝ:=(3*(n:ℝ)+7)*D*b*R+((C:ℝ)+2)*(4*B*D+E)*b*R
  refine ⟨D*b*R+X,by dsimp [X,R];positivity,?_⟩
  intro l j x hx
  let G:=P.u l
  have hG:ContDiff ℝ 1 G:=(P.smooth l).of_le (by simp)
  have hSupport:∀y∈M,y∉(univ:Set V)→G y=0∧surfaceGradient M G y=0:=by simp
  let A(y:V):ℝ:=|G y|+‖surfaceGradient M G y‖
  have hA:ContinuousOn A M:=hG.continuous.abs.continuousOn.add
    (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm
  have hAb(y:V)(hy:y∈M):A y≤b:=by
    dsimp[A,b,G]
    rw[←actualSpatial_intrinsic_smooth_eq hM (P.smooth l) hy,←Real.norm_eq_abs]
    linarith only[P.value_bound l y (hM.2.2.1 y hy),P.trace_bound l y hy]
  have hGb(y:V)(hy:y∈M):‖G y‖≤b:=(le_add_of_nonneg_right (norm_nonneg (surfaceGradient M G y))).trans (hAb y hy)
  let K:=wedgeActualGreen weight t k x
  let J:=surfaceKernelRegularized weight t k x j
  let Z (y:V):ℝ:=(rootWedgeMetricTruncated (n-1) t x y).toReal
  have hR:Integrable Z ν:=surfaceDivergence_order_row_integrable ν (n-1) ht hκ x
    (fun s hs hst=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using (show ν (ball x s)≤ENNReal.ofReal (κ*s^n) from by rw[show ν=μ by simp[ν]];exact hRow x hx s hs hst))
  have hRI:(∫ y,Z y∂ν)≤R:=surfaceDivergence_order_row_real ν (n-1) ht hκ x
    (fun s hs hst=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using (show ν (ball x s)≤ENNReal.ofReal (κ*s^n) from by rw[show ν=μ by simp[ν]];exact hRow x hx s hs hst))
  have hMems:∀ᵐ y∂ν,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hne:∀ᵐ y∂ν,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
    rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
  have hJb:∀ᵐ y∂ν,|J y|≤D*Z y:=by
    filter_upwards [hMems,hne] with y hy hxy
    exact (surfaceKernelRegularized_abs_le weight t k x y j).trans
      (surfaceDivergence_kernel_metric_bound hM hn hD hK (hM.2.2.1 x hx) hy hxy.symm)
  have hJ:ContDiff ℝ 1 J:=surfaceKernelRegularized_C1 hw ht htπ hI x j
  have hRes (F:V→ℝ):(∫ y,G y*F y∂μ)=∫ y,G y*F y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [(hSupport y hy hyP).1]
  have hEq:surfaceRegularizedPotential M weight t k G j x=∫ y,G y*J y∂μ:=by
    unfold surfaceRegularizedPotential
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have h1:surfaceKernelBump n y=1:=by
      apply (surfaceKernelBump n).one_of_mem_closedBall
      change dist y 0≤3/2
      rw [dist_zero_right,hM.2.2.1 y hy];norm_num
    simp [J,surfaceKernelRegularized,surfaceRegularizedAngle,wedgeActualGreen,wedgeAngleScalar,h1]
  have hJI:Integrable (fun y=>G y*J y) ν:=
    (surface_integrable_of_continuousOn hM (hG.continuous.mul hJ.continuous).continuousOn).restrict
  have hV:‖surfaceRegularizedPotential M weight t k G j x‖≤D*b*R:=by
    rw [hEq,hRes]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ y,(D*b)*Z y∂ν:=by
        apply integral_mono_ae hJI.norm (hR.const_mul _)
        filter_upwards [hMems,hJb] with y hy hJy
        rw [norm_mul,Real.norm_eq_abs (J y)]
        exact (mul_le_mul (hGb y hy) hJy (abs_nonneg _) hb).trans_eq (by ring)
      _≤_:=by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hRI (by positivity)
  have hAi:Integrable (fun y=>|J y| * A y) ν:=
    (surface_integrable_of_continuousOn hM (hJ.continuous.abs.continuousOn.mul hA)).restrict
  have hResA:(∫ y,|J y| * A y∂μ)=∫ y,|J y| * A y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [A,(hSupport y hy hyP).1,(hSupport y hy hyP).2]
  have hIAB:(∫ y,|J y| * A y∂μ)≤D*b*R:=by
    rw [hResA]
    calc
      _≤∫ y,(D*b)*Z y∂ν:=by
        apply integral_mono_ae hAi (hR.const_mul _)
        filter_upwards [hMems,hJb] with y hy hJy
        exact (mul_le_mul hJy (hAb y hy) (by dsimp[A];positivity) (by positivity)).trans_eq (by ring)
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hRI (by positivity)
  let U(y:V):V:=G y•directSphereTransport y x (surfaceGradient M J y)
  let N(y:V):V:=G y•surfaceKernelNormalError M c weight t k j x y
  have hT:‖∫ y,U y∂μ‖≤(3*(n:ℝ)+7)*D*b*R:=by
    refine (wedge_tangential_integral_bound hM x (hM.2.2.1 x hx) hJ
      (surfaceKernelRegularized_compact weight t k x j) hG
      (fun y _=>surfaceKernelRegularized_support htπ x y j)).trans ?_
    exact (mul_le_mul_of_nonneg_left hIAB (by positivity)).trans_eq (by ring)
  let C₁:ℝ:=((C:ℝ)+2)*(4*B*D+E)
  have hNM:AEStronglyMeasurable N ν:=hG.continuous.aestronglyMeasurable.smul
    ((surfaceKernelNormalError_aestronglyMeasurable hM hc hw ht htπ hI x j).mono_measure Measure.restrict_le_self)
  have hNb:∀ᵐ y∂ν,‖N y‖≤(C₁*b)*Z y:=by
    filter_upwards [hMems,hne] with y hy hxy
    change ‖G y•surfaceKernelNormalError M c weight t k j x y‖≤_
    rw [norm_smul]
    exact (mul_le_mul (hGb y hy) (surfaceKernelNormalError_bound hM hn hc hC hw ht htπ hD hE hB hI hK hKd hDer hx hy hxy.symm j)
      (norm_nonneg _) hb).trans_eq (by dsimp[C₁,Z];ring)
  have hNi:Integrable N ν:=(hR.const_mul (C₁*b)).mono' hNM hNb
  have hResN:(∫ y,N y∂μ)=∫ y,N y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [N,(hSupport y hy hyP).1]
  have hNI:‖∫ y,N y∂μ‖≤C₁*b*R:=by
    rw [hResN]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ y,(C₁*b)*Z y∂ν:=integral_mono_ae hNi.norm (hR.const_mul _) hNb
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hRI (by dsimp[C₁]; positivity)
  have hGrad:‖surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x‖≤X:=by
    rw [surfaceRegularizedPotential_gradient_split hM hc hw ht htπ hI hG j hx]
    change ‖-surfaceTangent M x (∫ y,U y∂μ)+∫ y,N y∂μ‖≤X
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add ((wedge_surfaceTangent_norm_le hM hx _).trans hT) hNI
  exact ⟨hV.trans (le_add_of_nonneg_right (by dsimp[X,R];positivity)),
    hGrad.trans (le_add_of_nonneg_left (by dsimp[R];positivity))⟩


/-- Uniform bound passes to every actual regularized Lip potential
by the fixed-regularization gradient identity and the true smooth
source approximation. -/
theorem actualProduct_lip_trace_uniform {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G):
    ∃B:ℝ,0≤B∧∀j x,x∈M→‖surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x‖≤B:=by
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  obtain ⟨B,hB,hBd⟩:=actualProduct_smooth_source_uniform_bound hM hn hc hw ht htπ hD hE hκ hI hK hKd P
    (fun x _ s hs _=>hGrowth x s hs)
  refine ⟨B,hB,?_⟩
  intro j x hx
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let V₀(y:V):V:=deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ•surfaceTangent M x y
  have hV₀c:Continuous V₀:=(((surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j).continuous_deriv (by simp)).comp
      (innerSL ℝ x).continuous).smul (surfaceTangent M x).continuous
  have hV₀:Integrable V₀ μ:=by
    have h:=hV₀c.continuousOn.integrableOn_compact (μ:=μ) hM.1
    simpa only[μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,Set.inter_self] using h
  have hT:Tendsto (fun l=>surfaceGradient M (surfaceRegularizedPotential M weight t k (P.u l) j) x) atTop
      (𝓝 (surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x)):=by
    simp_rw[actualProduct_regularized_trace_gradient hM hw ht htπ hI (P.smooth _).continuous j hx]
    rw[actualProduct_regularized_trace_gradient hM hw ht htπ hI hG j hx]
    exact actualCompactLip_value_smul_limit hM P hV₀
  exact le_of_tendsto hT.norm (Eventually.of_forall fun l=>(hBd l j x hx).2)

end YauGap.Hodge
