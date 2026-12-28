module
public import YauGap.Rotation.ExponentialScalarGroupSharp
public import YauGap.Rotation.ExponentialMixedSharp
public import YauGap.Rotation.ExponentialPoissonSelfNormalized

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

def shortScalarDifference (I:Measure G)(u:S→ℝ)(x:S):ℝ:= (∫U:G,u (rotationEvaluation x U)∂I)-u x

theorem groupScalarDiff_pair (I:Measure G)[IsProbabilityMeasure I]
    (m:Measure S)[IsFiniteMeasure m]{u b:S→ℝ}(hu:Measurable u)(hb:Measurable b)
    {C:ℝ}(huB:∀x,‖u x‖≤C)(hbB:∀x,‖b x‖≤C):
    (∫U:G,∫x:S,b x*u (rotationEvaluation x U)∂m∂I)-(∫x:S,b x*u x∂m)=
      ∫x:S,b x*shortScalarDifference I u x∂m:=by
  have h:=groupSource_integrable_swap I m hb hu hbB huB
    (K:=fun z:B×(ℝ×ℝ)=>z.2.1*z.2.2) ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
  have hSwap:(∫U:G,∫x:S,b x*u (rotationEvaluation x U)∂m∂I)=
      ∫x:S,∫U:G,b x*u (rotationEvaluation x U)∂I∂m:=h.2.symm
  let F(z:G×S):ℝ:=b z.2*u (rotationEvaluation z.2 z.1)
  have hFm:Measurable F:=(hb.comp measurable_snd).mul (hu.comp continuous_rotation_eval_joint.measurable)
  have hFi:Integrable F (I.prod m):=Integrable.of_bound hFm.aestronglyMeasurable (C*C) (ae_of_all _ fun z=>by
    change ‖b z.2*u (rotationEvaluation z.2 z.1)‖≤_
    rw [norm_mul]
    exact mul_le_mul (hbB _) (huB _) (norm_nonneg _) ((norm_nonneg (b z.2)).trans (hbB z.2)))
  have hFi':Integrable (fun x:S=>∫U:G,b x*u (rotationEvaluation x U)∂I) m:=hFi.integral_prod_right
  have hbu:Integrable (fun x:S=>b x*u x) m:=Integrable.of_bound (hb.mul hu).aestronglyMeasurable (C*C)
    (ae_of_all _ fun x=>by rw [norm_mul];exact mul_le_mul (hbB _) (huB _) (norm_nonneg _) ((norm_nonneg (b x)).trans (hbB x)))
  rw [hSwap,←integral_sub hFi' hbu]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫U:G,b x*u (rotationEvaluation x U)∂I)-b x*u x=b x*shortScalarDifference I u x
  rw [integral_const_mul,shortScalarDifference,mul_sub]

theorem poisson_trace_scalar_pair {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b L:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)(hL:ContDiff ℝ ∞ L)
    (hΔ:YauGap.Green.IsLaplacian M b L)(hTrace:∀s,EqOn (f s) a M):
    (∫x:S,⟪physicalSurfaceGradient M b x,poissonVectorField M c f x⟫_ℝ∂sphericalSurfaceMeasure M)=
      -(∫x:S,L x*poissonScalarField M c f x∂sphericalSurfaceMeasure M):=by
  classical
  let F(q:V):ℝ:=⟪surfaceGradient M a q,surfaceGradient M b q⟫_ℝ
  have hF:Integrable F (surfaceMeasure M):=integrable_surfaceGradient_inner hM (ha.of_le (by simp)) (hb.of_le (by simp))
  have hLa:Integrable (fun q=>L q*a q) (surfaceMeasure M):=surface_integrable_of_continuousOn hM (hL.continuous.mul ha.continuous).continuousOn
  have hJ:(∫x:S,⟪physicalSurfaceGradient M b x,poissonVectorField M c f x⟫_ℝ∂sphericalSurfaceMeasure M)=∫x:S,F x∂sphericalSurfaceMeasure M:=
    integral_congr_ae ((sphericalSurfaceMeasure_ae hM).mono fun x hx=>true_chamber_surface_pair hM hc hf ha hb hTrace hx)
  have hA:(∫x:S,L x*poissonScalarField M c f x∂sphericalSurfaceMeasure M)=∫x:S,L x*a x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    have hNot:(x:V)∉YauGap.Separation.region M c false:=fun h=>((YauGap.Separation.region_subset M c false) h).2 hx
    rw [poissonScalarField,glueSphereRegions,piecewise_eq_of_notMem _ _ _ hNot,hTrace true hx]
  have hW:=YauGap.Green.green_first hM hb hL.continuous.continuousOn hΔ ha
  have hW':(∫q,F q∂surfaceMeasure M)=-(∫q,L q*a q∂surfaceMeasure M):=by
    unfold F
    rw [dirichletForm] at hW
    simpa only [real_inner_comm,mul_comm] using hW
  rw [hJ,hA,integral_sphericalSurfaceMeasure_ae hM F hF.aestronglyMeasurable,
    integral_sphericalSurfaceMeasure_ae hM _ hLa.aestronglyMeasurable,hW']
  ring

set_option maxHeartbeats 1600000 in
/-- Exact angular identity with D_t=(R_t−1)u and intrinsic integration by
parts on the scalar test charge: 2∫dG·dD_t is written as −2∫Δ_M G·D_t.
The compensated p-energy term is the actual scalar charge pairing. -/
theorem poisson_angular_scalar_difference {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b Lb:V→ℝ}(ha₀:ContDiff ℝ ∞ a₀)(hb:ContDiff ℝ ∞ b)(hLb:ContDiff ℝ ∞ Lb)(hΔ:YauGap.Green.IsLaplacian M b Lb)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t:ℝ}(Q:SharpShortHaarApprox μ t):
    let m:=sphericalSurfaceMeasure M
    let u:=poissonScalarField M c f
    let T:=poissonTensorField M c f
    let N:=physicalSurfaceNormal M c
    let I:=shortHaarProbability μ t
    (∫z:AngularPairDomain a,sharpShortHaarDensity μ t (gaugeRotation a w z.1.1 z.1.2 z.2)*
      angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=
      (1/2:ℝ)*(∫U:G,∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor U⁻¹ T x‖^2∂ρ∂I)-
      2*(∫x:S,Lb x*shortScalarDifference I u x∂m)-(n:ℝ)*(∫x:S,b x*shortScalarDifference I u x∂m):=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let u:=poissonScalarField M c f
  let T:=poissonTensorField M c f
  let p:=poissonVectorField M c f
  let J:=physicalSurfaceGradient M b
  let N:=physicalSurfaceNormal M c
  let I:=shortHaarProbability μ t
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  letI:IsProbabilityMeasure I:=shortHaarProbability_isProbability μ Q.ball_measurable (fun h=>by
    have H:=Q.ball_mass_pos
    rw [h,ENNReal.toReal_zero] at H
    exact (lt_irrefl _ H))
  haveI:IsProbabilityMeasure (I.map Inv.inv):=(Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have hMix:=poisson_angular_mixed_sharp hM hc hf hE hL ha₀ hb hTrace hCharge hw haw (ν:=ν) Q
  dsimp only at hMix
  have hSelf:=normalized_poisson_self_energy hM hc hf hE hL ha₀ hb hTrace hCharge
  have hSE:=normalized_poisson_scalar_energy hM hc hf hE hL ha₀ hb hTrace hCharge
  have hTracePair:=poisson_trace_scalar_pair hM hc hf ha₀ hb hLb hΔ hTrace
  obtain ⟨hG₁,hG₂⟩:=poisson_group_scalar_sharp hM hc hf hE hL hb hLb hΔ hTrace hCharge hw haw (ν:=ν) Q
  obtain ⟨hp,hT,C,hC,hCB⟩:=physical_poisson_chamber_bounds hM hc hf
  obtain ⟨hu,E,hE0,hUB⟩:=poissonScalar_measurable_bounded hM hc hf
  obtain ⟨F,_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  obtain ⟨F',_,hLbB⟩:=continuous_sphere_bounded (hLb.continuous.comp continuous_subtypeVal)
  have hBd:(∫U:G,∫x:S,b x*u (rotationEvaluation x U)∂m∂I)-(∫x:S,b x*u x∂m)=
      ∫x:S,b x*shortScalarDifference I u x∂m:=
    groupScalarDiff_pair I m hu (hb.continuous.comp continuous_subtypeVal).measurable (C:=max E F)
      (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hbB x).trans (le_max_right _ _))
  have hLd:(∫U:G,∫x:S,Lb x*u (rotationEvaluation x U)∂m∂I)-(∫x:S,Lb x*u x∂m)=
      ∫x:S,Lb x*shortScalarDifference I u x∂m:=
    groupScalarDiff_pair I m hu (hLb.continuous.comp continuous_subtypeVal).measurable (C:=max E F')
      (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hLbB x).trans (le_max_right _ _))
  have hTC(x:S):‖covariantCoordinates (T x)‖≤‖covariantCoordinatesCLM (n:=n)‖*C:=
    ((covariantCoordinatesCLM (n:=n)).le_opNorm (T x)).trans (mul_le_mul_of_nonneg_left (hCB x).2 (norm_nonneg _))
  have hC0:0≤‖covariantCoordinatesCLM (n:=n)‖*C:=mul_nonneg (norm_nonneg (covariantCoordinatesCLM (n:=n))) hC
  have hTE:=rotationTensorEnergy (I.map Inv.inv) hT hC0 hTC
  have hE₂:Measurable (fun U:G=>∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor U T x‖^2∂ρ):=by
    have hM:Measurable (fun z:G×S=>‖covariantCoordinates (T z.2)-rotateSphereTensor z.1 T z.2‖^2):=
      ((covariantCoordinates_continuous.measurable.comp (hT.comp measurable_snd)).sub (rotateSphereTensor_measurable hT)).norm.pow_const 2
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  have hT₁:Measurable (fun U:G=>∫x:S,⟪covariantCoordinates (T x),rotateSphereTensor U T x⟫_ℝ∂ρ):=by
    have hM:Measurable (fun z:G×S=>⟪covariantCoordinates (T z.2),rotateSphereTensor z.1 T z.2⟫_ℝ):=
      (show Continuous (fun q:CovariantTensor n×CovariantTensor n=>⟪q.1,q.2⟫_ℝ) from continuous_fst.inner continuous_snd).measurable.comp
        ((covariantCoordinates_continuous.measurable.comp (hT.comp measurable_snd)).prodMk (rotateSphereTensor_measurable hT))
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_map measurable_inv.aemeasurable hE₂.aestronglyMeasurable,
    integral_map measurable_inv.aemeasurable hT₁.aestronglyMeasurable] at hTE
  dsimp only [m,u,T,p,J,I] at hBd hLd hTE
  have hSEscaled:=congrArg (fun z:ℝ=>(n:ℝ)*z) hSE
  have hG₁scaled:=congrArg (fun z:ℝ=>(n:ℝ)*z) hG₁
  have hBdscaled:=congrArg (fun z:ℝ=>(n:ℝ)*z) hBd
  nlinarith only [hMix,hSelf,hSEscaled,hG₁scaled,hG₂,hTracePair,hBdscaled,hLd,hTE]

end YauGap.Rotation
