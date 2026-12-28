module
public import YauGap.Hodge.ActualProductTestContinuousPotential
public import YauGap.Hodge.ActualProductTestPotentialLimit

@[expose] public noncomputable section
open Filter Function Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_regularized_uniform_continuous {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G):
    TendstoUniformlyOn (surfaceRegularizedPotential M weight t k G)
      (wedgeActualPotential M weight t k G) atTop (unitSphere n):=by
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  let μ:=surfaceMeasure M
  obtain ⟨a,ha⟩:=(hM.1.image hG.norm).bddAbove
  let b:=max 0 a
  have hb:0≤b:=le_max_left _ _
  have hGb(y:V)(hy:y∈M):‖G y‖≤b:=(ha ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  let C:ℝ:=D*b*(2*(2:ℝ)^(n-1)*κ)
  have hC:0≤C:=by dsimp[C];positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ:=min t (ε/(2*(C+1)))
  have hδ:0<δ:=lt_min ht (by positivity)
  have hδt:δ≤t:=min_le_left _ _
  have hδe:δ≤ε/(2*(C+1)):=min_le_right _ _
  filter_upwards [surfaceKernelCutoff_uniform_chord (n:=n) hδ] with j hj x hx
  have hx1:‖x‖=1:=hx
  let K:=wedgeActualGreen weight t k x
  let J:=surfaceKernelRegularized weight t k x j
  let Z(y:V):ℝ:=(rootWedgeMetricTruncated (n-1) δ x y).toReal
  have hR:Integrable Z μ:=surfaceDivergence_order_row_integrable μ (n-1) hδ hκ x
    (fun s hs _=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hGrowth x s hs)
  have hRI:(∫ y,Z y∂μ)≤2*(2:ℝ)^(n-1)*κ*δ:=surfaceDivergence_order_row_real μ (n-1) hδ hκ x
    (fun s hs _=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hGrowth x s hs)
  have hKI:Integrable K μ:=by
    have h:=surface_divergence_kernel_integrable (P:=univ) hM hn hw ht htπ hD hκ hI hK x hx1
      (fun s hs _=>by rw [Measure.restrict_univ];exact hGrowth x s hs)
    simpa [μ,Measure.restrict_univ] using h
  have hJ:ContDiff ℝ 1 J:=surfaceKernelRegularized_C1 hw ht htπ hI x j
  have hGJ:Integrable (fun y=>G y*J y) μ:=
    surface_integrable_of_continuousOn hM (hG.mul hJ.continuous).continuousOn
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hGK:Integrable (fun y=>G y*K y) μ:=by
    apply Integrable.mono' (hKI.norm.const_mul b)
      (hG.aestronglyMeasurable.mul hKI.aestronglyMeasurable)
    filter_upwards [hMems] with y hy
    change ‖G y*K y‖≤b*‖K y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hGb y hy) (norm_nonneg _)
  have hEq:surfaceRegularizedPotential M weight t k G j x=∫ y,G y*J y∂μ:=by
    unfold surfaceRegularizedPotential
    apply integral_congr_ae
    filter_upwards [hMems] with y hy
    have h1:surfaceKernelBump n y=1:=by
      apply (surfaceKernelBump n).one_of_mem_closedBall
      change dist y 0≤3/2
      rw [dist_zero_right,hM.2.2.1 y hy];norm_num
    simp [J,surfaceKernelRegularized,surfaceRegularizedAngle,wedgeActualGreen,wedgeAngleScalar,h1]
  have hEq':wedgeActualPotential M weight t k G x=∫ y,G y*K y∂μ:=by
    unfold wedgeActualPotential
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by simp [K,wedgeActualGreen,real_inner_comm x y]
  have hne:∀ᵐ y∂μ,y≠x:=by rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x
  have hErr:∀ᵐ y∂μ,‖G y*J y-G y*K y‖≤(D*b)*Z y:=by
    filter_upwards [hMems,hne] with y hy hxy
    have hy1:=hM.2.2.1 y hy
    have h1:surfaceKernelBump n y=1:=by
      apply (surfaceKernelBump n).one_of_mem_closedBall
      change dist y 0≤3/2
      rw [dist_zero_right,hy1];norm_num
    let s:=⟪x,y⟫_ℝ
    have he:J y=surfaceKernelCutoff j s*K y:=by simp [J,K,surfaceKernelRegularized,s,h1]
    by_cases hd:δ≤dist x y
    · rw [he,hj x y hx1 hy1 hd,one_mul,sub_self,norm_zero]; positivity
    · have hd':0<dist x y:=dist_pos.mpr hxy.symm
      have hlt:dist x y<δ:=lt_of_not_ge hd
      have hZ:rootWedgeMetricTruncated (n-1) t x y=rootWedgeMetricTruncated (n-1) δ x y:=by
        unfold rootWedgeMetricTruncated
        rw [if_pos ⟨hd',hlt.trans_le hδt⟩,if_pos ⟨hd',hlt⟩]
      have hKb:‖K y‖≤D*Z y:=by
        have hh:=surfaceDivergence_kernel_metric_bound hM hn hD hK hx1 hy hxy.symm
        rw [hZ] at hh
        exact hh
      have hCut:=surfaceKernelCutoff_bounds j s
      have hCut':|surfaceKernelCutoff j s-1|≤1:=by
        rw [abs_of_nonpos (sub_nonpos.mpr hCut.2)]
        linarith[hCut.1]
      rw [he,show G y*(surfaceKernelCutoff j s*K y)-G y*K y=
        (G y)*((surfaceKernelCutoff j s-1)*K y) by ring,norm_mul,norm_mul]
      have hA:‖(surfaceKernelCutoff j s-1)‖*‖K y‖≤D*Z y:=
        (mul_le_of_le_one_left (norm_nonneg _) hCut').trans hKb
      exact (mul_le_mul (hGb y hy) hA (by positivity) hb).trans_eq (by ring)
  rw [dist_comm,Real.dist_eq,hEq,hEq',←integral_sub hGJ hGK]
  change ‖∫ y,G y*J y-G y*K y∂μ‖<ε
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hh:(∫ y,‖G y*J y-G y*K y‖∂μ)≤C*δ:=by
    calc
      _≤∫ y,(D*b)*Z y∂μ:=integral_mono_ae (hGJ.sub hGK).norm (hR.const_mul _) hErr
      _≤(D*b)*(2*(2:ℝ)^(n-1)*κ*δ):=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hRI (by positivity)
      _=_:=by dsimp[C];ring
  refine hh.trans_lt ?_
  have hh':δ*(2*(C+1))≤ε:=(le_div_iff₀ (by positivity)).mp hδe
  nlinarith only [hh',hδ,hC,hε]

theorem actualProduct_potential_continuous {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G):
    ContinuousOn (wedgeActualPotential M weight t k G) (unitSphere n):=
  (actualProduct_regularized_uniform_continuous hM hn hw ht htπ hD hI hK hG).continuousOn
    (Eventually.of_forall fun j=>(actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).1.continuous.continuousOn).frequently

/-- The singular compact potential has its genuine radial derivative
almost everywhere in volume, by eventual exact local regularization. -/
theorem actualProduct_potential_radial_diff {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G):
    ∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (wedgeActualPotential M weight t k G)) x:=by
  have hS:∀ᵐ x∂sphereVolume n,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂sphereVolume n,x∉M:=ae_iff.2 (by simpa only[not_not,ofPred_mem_eq] using sphereVolume_interface_null hM)
  filter_upwards[hS,hOff] with x hx hxM
  have hx0:x≠0:=by intro h;rw[h] at hx;norm_num at hx
  obtain ⟨j,hj⟩:=(actualProduct_regularized_eventuallyEq hM (weight:=weight) (t:=t) (k:=k) G hx hxM).exists
  have hr:ContinuousAt (radialRetraction:V→V) x:=(contDiffAt_radialRetraction (k:=1) hx0).continuousAt
  have hr':Tendsto (radialRetraction:V→V) (𝓝 x) (𝓝 x):=by
    simpa only[radialRetraction_eq_self_of_norm_eq_one hx] using hr.tendsto
  have hEq:radialExtension (surfaceRegularizedPotential M weight t k G j)=ᶠ[𝓝 x]
      radialExtension (wedgeActualPotential M weight t k G):=hr'.eventually hj
  have hF:ContDiff ℝ 1 (surfaceRegularizedPotential M weight t k G j):=
    (actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).1
  exact ((hF.differentiable_one _).comp x ((contDiffAt_radialRetraction (k:=1) hx0).differentiableAt (by simp))).congr_of_eventuallyEq hEq.symm

end YauGap.Hodge
