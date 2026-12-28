module
public import YauGap.Rotation.ExponentialShortDifferenceDistribution
public import YauGap.Rotation.ExponentialPoissonScalarContinuous
public import YauGap.Rotation.SurfaceDivergenceContinuity

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ

theorem shortScalarDifference_continuous (I:Measure G)[IsProbabilityMeasure I]
    {u:S→ℝ}(hu:Continuous u):Continuous (shortScalarDifference I u):=by
  obtain ⟨C,_,hB⟩:=continuous_sphere_bounded hu
  have hC:Continuous (fun x:S=>∫U:G,u (rotationEvaluation x U)∂I):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto (fun x:S=>∫U:G,u (rotationEvaluation x U)∂I) (𝓝 x) (𝓝 (∫U:G,u (rotationEvaluation x U)∂I))
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
    · exact Eventually.of_forall fun x=>(hu.measurable.comp (measurable_rotationEvaluation x)).aestronglyMeasurable
    · exact Eventually.of_forall fun x=>ae_of_all _ fun U=>hB _
    · exact integrable_const _
    · exact ae_of_all _ fun U=>(hu.comp (continuous_rotation_eval_joint.comp (continuous_const.prodMk continuous_id))).continuousAt.tendsto
  exact hC.sub hu

theorem compactChargePotential_eq_physical {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hK:Measurable (radialCompactGreen n weight t k)){b:V→ℝ}(hb:Continuous b)(x:S):
    compactChargePotential (sphericalSurfaceMeasure M) (radialCompactGreen n weight t k) (fun y:S=>b y) x=
      W⁻¹*wedgeActualPotential M weight t k b x:=by
  let F(q:V):ℝ:=b q*radialCompactGreen n weight t k (Real.arccos ⟪q,(x:V)⟫_ℝ)
  have hF:Measurable F:=hb.measurable.mul (hK.comp (Real.continuous_arccos.comp (continuous_id.inner continuous_const)).measurable)
  change (∫y:S,F y∂sphericalSurfaceMeasure M)=W⁻¹*(∫y,F y∂surfaceMeasure M)
  exact integral_sphericalSurfaceMeasure_ae hM F hF.aestronglyMeasurable

theorem compactChargePotential_mean_bound (m:Measure S)[IsFiniteMeasure m]
    {K:ℝ→ℝ}(hK:Measurable K)(hK0:∀l,0≤K l)
    {C:ℝ}(hKi:∀y:S,Integrable (fun x:S=>K (sphericalRotationDistance y x)) ρ)
    (hKb:∀y:S,(∫x:S,K (sphericalRotationDistance y x)∂ρ)≤C)
    {b:S→ℝ}(hb:Measurable b){D:ℝ}(hbB:∀x,‖b x‖≤D):
    |∫x:S,compactChargePotential m K b x∂ρ|≤C*(∫y:S,|b y|∂m):=by
  have hFi:=compactChargePotential_product_integrable m hK hK0 (C:=C) hKi hKb
  have hI:Integrable (fun z:S×S=>b z.1*K (sphericalRotationDistance z.1 z.2)) (m.prod ρ):=
    hFi.bdd_mul (hb.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z=>hbB z.1)
  unfold compactChargePotential
  rw [←integral_integral_swap hI]
  have he:(∫y:S,∫x:S,b y*K (sphericalRotationDistance y x)∂ρ∂m)=
      ∫y:S,b y*(∫x:S,K (sphericalRotationDistance y x)∂ρ)∂m:=integral_congr_ae (ae_of_all _ fun y=>integral_const_mul _ _)
  rw [he]
  have hInt:Integrable (fun y:S=>b y*(∫x:S,K (sphericalRotationDistance y x)∂ρ)) m:=hI.integral_prod_left.congr
    (ae_of_all _ fun y=>by change (∫x:S,b y*K (sphericalRotationDistance y x)∂ρ)=b y*(∫x:S,K (sphericalRotationDistance y x)∂ρ);exact integral_const_mul _ _)
  have hbi:Integrable (fun y:S=>|b y|) m:=Integrable.of_bound hb.norm.aestronglyMeasurable D (ae_of_all _ fun y=>by simpa only [Real.norm_eq_abs,abs_abs] using hbB y)
  calc
    _≤∫y:S,‖b y*(∫x:S,K (sphericalRotationDistance y x)∂ρ)‖∂m:=by rw [←Real.norm_eq_abs];exact norm_integral_le_integral_norm _
    _≤∫y:S,C*|b y|∂m:=integral_mono hInt.norm (hbi.const_mul C) fun y=>by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (integral_nonneg fun x=>hK0 _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hKb y) (abs_nonneg _)
    _=_:=integral_const_mul _ _

set_option maxHeartbeats 1200000 in
/-- Exact physical compact source identification on the *entire* sphere,
including the actual hypersurface. A single normalizing constant remains;
its mass is bounded by the real O(t²) row times the true charge mass. -/
theorem poissonShortDifference_eq_compact {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)(hn:2≤n)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(hb:ContDiff ℝ ∞ b)(hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    (I:Measure G)[IsProbabilityMeasure I][IsInvInvariant I]
    {weight t C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    (hI:IntegrableOn (fun l=>k l*(weight*Real.sin l^n)) (Icc 0 t))
    (hK:Measurable (radialCompactGreen n weight t k))
    (hK0:∀l,0≤radialCompactGreen n weight t k l)
    (hKsize:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤C*l^(1-(n:ℝ)))
    (hKi:∀y:S,Integrable (fun x:S=>radialCompactGreen n weight t k (sphericalRotationDistance y x)) ρ)
    (hKb:∀y:S,(∫x:S,radialCompactGreen n weight t k (sphericalRotationDistance y x)∂ρ)≤C*t^2)
    (hKD:∀y:S,∀ {φ:V→ℝ},ContDiff ℝ ∞ φ→
      (∫x:S,radialCompactGreen n weight t k (sphericalRotationDistance y x)*(-roundLaplacian φ x)∂ρ)=
        φ y-∫U:G,φ (rotationEvaluation y U)∂I):
    ∃ e:ℝ,|e|≤C*t^2*(∫y:S,|b y|∂sphericalSurfaceMeasure M)∧∀x:S,
      shortScalarDifference I (poissonScalarField M c f) x=
        -(W⁻¹*wedgeActualPotential M weight t k b x)+e:=by
  let m:=sphericalSurfaceMeasure M
  let K:=radialCompactGreen n weight t k
  let u:=poissonScalarField M c f
  let D:=shortScalarDifference I u
  let P:=compactChargePotential m K (fun y:S=>b y)
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  have hEq(x:S):P x=W⁻¹*wedgeActualPotential M weight t k b x:=compactChargePotential_eq_physical hM hK hb.continuous x
  have hPc:Continuous P:=by
    have hW:=wedgeActualPotential_continuousOn_sphere hM hn hw ht htπ hC hI hKsize (hb.of_le (by simp))
    have hC':Continuous (fun x:S=>wedgeActualPotential M weight t k b x):=
      continuousOn_univ.mp (hW.comp continuous_subtypeVal.continuousOn (fun x _=>mem_sphere_zero_iff_norm.mp x.property))
    exact (hC'.const_mul W⁻¹).congr (fun x=>(hEq x).symm)
  have hu:Continuous u:=poissonScalar_continuous hM hc hf hTrace
  have hDc:Continuous D:=shortScalarDifference_continuous I hu
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hInt:Integrable (fun x:S=>D x+P x) ρ:=(hDc.add hPc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨E,_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  have hLap(φ:YauGap.Limit.SmoothSphereTests n):(∫x:S,(D x+P x)*roundLaplacian φ.val x∂ρ)=0:=by
    have hD:=poissonShortDifference_distribution hM hc hf hE hL hb hTrace hCharge I φ.property
    have hP:=compactChargePotential_distribution m hK hK0 hKi hKb I hKD
      (hb.continuous.comp continuous_subtypeVal).measurable hbB φ.property
    change (∫x:S,D x*(-roundLaplacian φ.val x)∂ρ)=(∫U:G,∫y:S,b y*φ.val (rotationEvaluation y U)∂m∂I)-∫y:S,b y*φ.val y∂m at hD
    change (∫x:S,P x*(-roundLaplacian φ.val x)∂ρ)=(∫y:S,b y*φ.val y∂m)-∫U:G,∫y:S,b y*φ.val (rotationEvaluation y U)∂m∂I at hP
    have hLapC:Continuous (fun x:S=>roundLaplacian φ.val x):=(continuous_roundLaplacian φ.property).comp continuous_subtypeVal
    have hDI:Integrable (fun x:S=>D x*roundLaplacian φ.val x) ρ:=
      (hDc.mul hLapC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPI:Integrable (fun x:S=>P x*roundLaplacian φ.val x) ρ:=
      (hPc.mul hLapC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [add_mul]
    rw [integral_add hDI hPI]
    simp_rw [mul_neg,integral_neg] at hD hP
    linarith only [hD,hP]
  have hAe:=sphere_L1_distributional_constant hInt hLap
  let e:=∫x:S,D x+P x∂ρ
  haveI:=sphereProbability_openPos n
  have hOn:EqOn (fun x:S=>D x+P x) (fun _=>e) univ:=
    eqOn_open_of_ae_eq (ae_restrict_of_ae hAe) isOpen_univ (hDc.add hPc).continuousOn continuousOn_const
  obtain ⟨A,_,huB⟩:=continuous_sphere_bounded hu
  have hD0:∫x:S,D x∂ρ=0:=shortScalarDifference_mean_zero I hu.measurable huB
  have hEeq:e=∫x:S,P x∂ρ:=by
    unfold e
    rw [integral_add (hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hPc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hD0,zero_add]
  refine ⟨e,?_,?_⟩
  · rw [hEeq]
    exact compactChargePotential_mean_bound m hK hK0 hKi hKb
      (hb.continuous.comp continuous_subtypeVal).measurable hbB
  · intro x
    have hh:=hOn (mem_univ x)
    change D x+P x=e at hh
    rw [hEq] at hh
    change D x=_
    linarith

end YauGap.Rotation
