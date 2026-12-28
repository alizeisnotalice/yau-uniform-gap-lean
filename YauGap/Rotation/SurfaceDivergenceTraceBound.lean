module
public import YauGap.Rotation.SurfaceDivergenceTrace

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_order_row_real {F:Type*}[PseudoMetricSpace F]
    [SecondCountableTopology F][MeasurableSpace F][BorelSpace F]
    (μ:Measure F)(d:ℕ){t κ:ℝ}(ht:0<t)(hκ:0≤κ)(x:F)
    (hRow:∀ s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1))) :
    (∫ y,(rootWedgeMetricTruncated d t x y).toReal∂μ)≤2*(2:ℝ)^d*κ*t:=by
  have hi:=surfaceDivergence_order_row_integrable μ d ht hκ x hRow
  have hfin (y:F):rootWedgeMetricTruncated d t x y≠⊤:=by unfold rootWedgeMetricTruncated;split_ifs <;> simp
  have hL:=surface_divergence_order_row μ d ht hκ x hRow
  rw [←show (∫⁻ y,ENNReal.ofReal (rootWedgeMetricTruncated d t x y).toReal∂μ)
    =∫⁻ y,rootWedgeMetricTruncated d t x y∂μ by simp_rw [ENNReal.ofReal_toReal (hfin _)],
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>ENNReal.toReal_nonneg)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL

theorem surfaceDivergence_kernel_metric_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(hD:0≤D)
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {x y:V}(hx:‖x‖=1)(hy:y∈M)(hne:x≠y):
    |wedgeActualGreen weight t k x y|≤D*(rootWedgeMetricTruncated (n-1) t x y).toReal:=by
  let l:=Real.arccos ⟪x,y⟫_ℝ
  have hl:0<l:=arccos_pos.mpr (wedge_inner_lt_one_of_off hx (hM.2.2.1 y hy) hne)
  by_cases hlt:l<t
  · have hdist:dist x y≤l:=by
      let X:sphere (0:V) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      let Y:sphere (0:V) 1:=⟨y,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 y hy)⟩
      have hh:=root_wedge_chord_le_angle Y X
      change dist y x≤l at hh
      rwa [dist_comm] at hh
    have hd:0<dist x y:=dist_pos.mpr hne
    rw [rootWedgeMetricTruncated,if_pos ⟨hd,hdist.trans_lt hlt⟩,ENNReal.toReal_ofReal (by positivity)]
    refine (hK l ⟨hl,hlt⟩).trans ?_
    rw [root_wedge_value_rpow_to_nat (n:=n) (by omega) hl]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos hd _) (pow_le_pow_left₀ hd.le hdist _)) hD
  · have hK0:radialCompactGreen n weight t k l=0:=radialCompactGreen_outer n weight t k (le_of_not_gt hlt)
    change |radialCompactGreen n weight t k l|≤_
    rw [hK0,abs_zero]; positivity

theorem surfaceRegularizedPotential_contDiff {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(j:ℕ):
    ContDiff ℝ 1 (surfaceRegularizedPotential M weight t k G j):=by
  let F (z y:V):ℝ:=G y*surfaceRegularizedAngle n weight t k j ⟪z,y⟫_ℝ
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j
  have hF:ContDiff ℝ 1 F.uncurry:=
    (hG.comp contDiff_snd).mul (hφ.comp (contDiff_fst.inner ℝ contDiff_snd))
  have hFin:(μHE[n]:Measure V) M≠⊤:=by
    simpa [surfaceMeasure] using measure_ne_top (surfaceMeasure M) univ
  exact hF.parametric_integral hM.1 Subset.rfl hFin

/-- Fixed-surface uniform bounds used ONLY for passage to the intrinsic
weak derivative, not for the dimension-uniform estimate. -/
theorem surfaceRegularizedPotential_uniform_bound {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ x∈M,∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ∃ B:ℝ,0≤B ∧ ∀ j,∀ x∈M, ‖surfaceRegularizedPotential M weight t k G j x‖≤B ∧
      ‖surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x‖≤B:=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let A(y:V):ℝ:=|G y|+‖surfaceGradient M G y‖
  have hA:ContinuousOn A M:=hG.continuous.abs.continuousOn.add
    (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm
  obtain ⟨a,ha⟩:=(hM.1.image_of_continuousOn hA).bddAbove
  let b:=max 0 a
  have hb:0≤b:=le_max_left _ _
  have hAb(y:V)(hy:y∈M):A y≤b:=(ha ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hGb(y:V)(hy:y∈M):‖G y‖≤b:=by
    exact (le_add_of_nonneg_right (norm_nonneg (surfaceGradient M G y))).trans (hAb y hy)
  obtain ⟨C,hC⟩:=surfaceDivergence_normal_lipschitz hM hc
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  let R:=2*(2:ℝ)^(n-1)*κ*t
  let X:ℝ:=(3*(n:ℝ)+7)*D*b*R+((C:ℝ)+2)*(4*B*D+E)*b*R
  refine ⟨D*b*R+X,by dsimp [X,R];positivity,?_⟩
  intro j x hx
  let K:=wedgeActualGreen weight t k x
  let J:=surfaceKernelRegularized weight t k x j
  let Z (y:V):ℝ:=(rootWedgeMetricTruncated (n-1) t x y).toReal
  have hR:Integrable Z ν:=surfaceDivergence_order_row_integrable ν (n-1) ht hκ x
    (fun s hs hst=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow x hx s hs hst)
  have hRI:(∫ y,Z y∂ν)≤R:=surfaceDivergence_order_row_real ν (n-1) ht hκ x
    (fun s hs hst=>by simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hRow x hx s hs hst)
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

end YauGap.Rotation
