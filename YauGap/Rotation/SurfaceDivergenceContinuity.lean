module
public import YauGap.Rotation.SurfaceDivergenceTraceWeak
public import YauGap.Sampling.LocalPositiveCapGrowth

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceKernelCutoff_uniform_chord {δ:ℝ}(hδ:0<δ):
    ∀ᶠ j:ℕ in atTop,∀ x y:V,‖x‖=1→‖y‖=1→δ≤dist x y→surfaceKernelCutoff j ⟪x,y⟫_ℝ=1:=by
  obtain ⟨N,hN⟩:=exists_nat_ge (4/δ^2)
  filter_upwards [eventually_ge_atTop N] with j hj x y hx hy hd
  have hJ:4/δ^2≤(j:ℝ)+1:=hN.trans (by exact_mod_cast Nat.le_succ_of_le hj)
  have hJ':4≤((j:ℝ)+1)*δ^2:=(div_le_iff₀ (sq_pos_of_pos hδ)).mp hJ
  have hD:dist x y^2=2*(1-⟪x,y⟫_ℝ):=by
    rw [dist_eq_norm,norm_sub_sq_real,hx,hy];ring
  have hh:δ^2≤2*(1-⟪x,y⟫_ℝ):=hD ▸ pow_le_pow_left₀ hδ.le hd 2
  have hP:=mul_le_mul_of_nonneg_left hh (show 0≤(j:ℝ)+1 by positivity)
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [hJ',hP]

/-- Uniform fixed-surface upper growth, including all larger ball radii.
The actual small-ball bound is the geometric minimal-surface estimate. -/
theorem surfaceDivergence_global_growth {M:Set V}(hM:Hypersurface M):
    ∃ κ:ℝ,0≤κ ∧ ∀ x:V,∀ s:ℝ,0<s→surfaceMeasure M (ball x s)≤ENNReal.ofReal (κ*s^n):=by
  let μ:=surfaceMeasure M
  let κ:ℝ:=Real.exp ((n:ℝ)/4)*2^n*μ.real univ
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  refine ⟨κ,by dsimp[κ];positivity,?_⟩
  intro x s hs
  by_cases h:s≤1/2
  · simpa [one_smul,κ,μ,mul_assoc] using actualSurface_global_ball_growth hM 1 (by simp) x s hs h
  · have hM1:μ.real univ≤κ*s^n:=by
      have hP:1≤(2*s)^n:=one_le_pow₀ (by linarith [lt_of_not_ge h])
      have hExp:1≤Real.exp ((n:ℝ)/4):=Real.one_le_exp (by positivity)
      calc
        _≤Real.exp ((n:ℝ)/4)*μ.real univ:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hExp) (show 0≤μ.real univ by positivity)]
        _≤(Real.exp ((n:ℝ)/4)*μ.real univ)*(2*s)^n:=le_mul_of_one_le_right (by positivity) hP
        _=κ*s^n:=by dsimp[κ];rw [mul_pow];ring
    exact (measure_mono (subset_univ _)).trans (by
      rw [←ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact ENNReal.ofReal_le_ofReal hM1)

/-- Uniform convergence of the actual compact scalar Green integral on
the entire unit sphere, using the physical order-one row bound on small
chord balls. No continuity of the singular integral is assumed. -/
theorem surfaceRegularizedPotential_uniform_sphere {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G):
    TendstoUniformlyOn (surfaceRegularizedPotential M weight t k G)
      (wedgeActualPotential M weight t k G) atTop (unitSphere n):=by
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  let μ:=surfaceMeasure M
  obtain ⟨a,ha⟩:=(hM.1.image hG.continuous.norm).bddAbove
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
    surface_integrable_of_continuousOn hM (hG.continuous.mul hJ.continuous).continuousOn
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hGK:Integrable (fun y=>G y*K y) μ:=by
    apply Integrable.mono' (hKI.norm.const_mul b)
      (hG.continuous.aestronglyMeasurable.mul hKI.aestronglyMeasurable)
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

theorem wedgeActualPotential_continuousOn_sphere {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G):
    ContinuousOn (wedgeActualPotential M weight t k G) (unitSphere n):=
  (surfaceRegularizedPotential_uniform_sphere hM hn hw ht htπ hD hI hK hG).continuousOn
    (Eventually.of_forall fun j=>(surfaceRegularizedPotential_contDiff hM hw ht htπ hI hG j).continuous.continuousOn).frequently

end YauGap.Rotation
