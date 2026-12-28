module
public import YauGap.Rotation.ExponentialCompactSourceDistribution

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- Actual compact difference distribution of a true common-value Poisson
field. Averaging on the same actual inverse-invariant short-ball law
preserves the compensation, so it cancels in (R_t−1)u. -/
theorem poissonShortDifference_distribution {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(hb:ContDiff ℝ ∞ b)(hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    (I:Measure G)[IsProbabilityMeasure I][IsInvInvariant I]
    {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ):
    let u:=poissonScalarField M c f
    let m:=sphericalSurfaceMeasure M
    (∫x:S,shortScalarDifference I u x*(-roundLaplacian φ x)∂ρ)=
      (∫U:G,∫y:S,b y*φ (rotationEvaluation y U)∂m∂I)-
      ∫y:S,b y*φ y∂m:=by
  dsimp only
  let u:=poissonScalarField M c f
  let m:=sphericalSurfaceMeasure M
  let K(x:S):ℝ:= -roundLaplacian φ x
  obtain ⟨hu,C,hC,huB⟩:=poissonScalar_measurable_bounded hM hc hf
  have hK:Continuous K:=((continuous_roundLaplacian hφ).comp continuous_subtypeVal).neg
  obtain ⟨D,_,hKB⟩:=continuous_sphere_bounded hK
  have hDiff:=groupScalarDiff_pair I ρ hu hK.measurable (C:=max C D)
    (fun x=>(huB x).trans (le_max_left _ _)) (fun x=>(hKB x).trans (le_max_right _ _))
  have hEq:(∫x:S,shortScalarDifference I u x*K x∂ρ)=∫x:S,K x*shortScalarDifference I u x∂ρ:=
    integral_congr_ae (ae_of_all _ fun x=>mul_comm _ _)
  rw [hEq,←hDiff]
  have hSelf:=normalized_poisson_scalar_distribution hM hc hf hE hL hb hTrace hCharge hφ
  have hSelf':(∫x:S,K x*u x∂ρ)=(∫y:S,b y*φ y∂m)-d*(∫x:S,φ x∂ρ):=by
    calc
      _=∫x:S,u x*(-roundLaplacian φ x)∂ρ:=integral_congr_ae (ae_of_all _ fun x=>mul_comm _ _)
      _=_:=hSelf
  have hRotate(U:G):(∫x:S,K x*u (rotationEvaluation x U)∂ρ)=
      (∫y:S,b y*φ (rotationEvaluation y U⁻¹)∂m)-d*(∫x:S,φ x∂ρ):=by
    let e:=Unitary.linearIsometryEquiv U.1
    let g:V→ℝ:=φ∘e.symm
    have hg:ContDiff ℝ ∞ g:=hφ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    let F(y:S):ℝ:=u y*(-roundLaplacian g y)
    have hFm:Measurable F:=hu.mul (((continuous_roundLaplacian hg).comp continuous_subtypeVal).neg.measurable)
    have hMap:=measurePreserving_rotationProbability U
    have hCh:∀x:S,F (rotationEvaluation x U)=K x*u (rotationEvaluation x U):=by
      intro x
      have hNorm:‖e (x:V)‖=1:=(e.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property)
      have h:=roundLaplacian_comp_isometry e.symm hφ hNorm
      change roundLaplacian g (e (x:V))=roundLaplacian φ (e.symm (e (x:V))) at h
      rw [e.symm_apply_apply] at h
      change u (rotationEvaluation x U)*(-roundLaplacian g (e (x:V)))=_
      rw [h]
      exact mul_comm _ _
    have hT:(∫x:S,F (rotationEvaluation x U)∂ρ)=∫y:S,F y∂ρ:=by
      have h:=integral_map (μ:=ρ) hMap.measurable.aemeasurable hFm.aestronglyMeasurable
      rw [hMap.map_eq] at h
      exact h.symm
    have hScalar:=normalized_poisson_scalar_distribution hM hc hf hE hL hb hTrace hCharge hg
    have hMean:(∫x:S,g x∂ρ)=∫x:S,φ x∂ρ:=by
      have hP:=measurePreserving_rotationProbability U⁻¹
      have h:=integral_map (μ:=ρ) hP.measurable.aemeasurable
        (hφ.continuous.comp continuous_subtypeVal).aestronglyMeasurable
      rw [hP.map_eq] at h
      exact h.symm
    calc
      _=∫x:S,F (rotationEvaluation x U)∂ρ:=integral_congr_ae (ae_of_all _ fun x=>(hCh x).symm)
      _=∫y:S,F y∂ρ:=hT
      _=_:=by
        change (∫x:S,poissonScalarField M c f x*(-roundLaplacian g x)∂ρ)=_
        rw [hScalar,hMean]
        rfl
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨E,_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  obtain ⟨F,_,hφB⟩:=continuous_sphere_bounded (hφ.continuous.comp continuous_subtypeVal)
  have hI:Integrable (fun U:G=>∫y:S,b y*φ (rotationEvaluation y U)∂m) I:=by
    have H:=groupSource_integrable_swap I m (hb.continuous.comp continuous_subtypeVal).measurable
      (hφ.continuous.comp continuous_subtypeVal).measurable (A:=max E F)
      (fun y=>(hbB y).trans (le_max_left _ _)) (fun y=>(hφB y).trans (le_max_right _ _))
      (K:=fun z=>(z.2.1:ℝ)*z.2.2) ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
    exact H.1
  have hI':Integrable (fun U:G=>∫y:S,b y*φ (rotationEvaluation y U⁻¹)∂m) I:=
    (measurePreserving_inv I).integrable_comp_of_integrable hI
  have hT:(∫U:G,∫x:S,K x*u (rotationEvaluation x U)∂ρ∂I)=
      (∫U:G,∫y:S,b y*φ (rotationEvaluation y U)∂m∂I)-d*(∫x:S,φ x∂ρ):=by
    calc
      _=∫U:G,(∫y:S,b y*φ (rotationEvaluation y U⁻¹)∂m)-d*(∫x:S,φ x∂ρ)∂I:=integral_congr_ae (ae_of_all _ hRotate)
      _=(∫U:G,∫y:S,b y*φ (rotationEvaluation y U⁻¹)∂m∂I)-d*(∫x:S,φ x∂ρ):=by
        rw [integral_sub hI' (integrable_const _)]
        simp
      _=_:=by rw [integral_inv_eq_self (fun U:G=>∫y:S,b y*φ (rotationEvaluation y U)∂m) I]
  rw [hT,hSelf']
  ring

/-- The average of a true short rotation scalar difference is zero, for
any bounded measurable scalar field, without a trace assumption. -/
theorem shortScalarDifference_mean_zero (I:Measure G)[IsProbabilityMeasure I]
    {u:S→ℝ}(hu:Measurable u){C:ℝ}(huB:∀x,‖u x‖≤C):
    (∫x:S,shortScalarDifference I u x∂ρ)=0:=by
  have h:=groupScalarDiff_pair I ρ hu (b:=fun _=>1) measurable_const (C:=max C 1)
    (fun x=>(huB x).trans (le_max_left _ _)) (fun _=>by simpa using (le_max_right C (1:ℝ)))
  simp only [one_mul] at h
  rw [←h]
  have hEq:(∫U:G,∫x:S,u (rotationEvaluation x U)∂ρ∂I)=∫x:S,u x∂ρ:=by
    calc
      _=∫U:G,(∫x:S,u x∂ρ)∂I:=integral_congr_ae (ae_of_all _ fun U=>by
        change (∫x:S,u (rotationEvaluation x U)∂ρ)=_
        have hp:=measurePreserving_rotationProbability U
        have H:=integral_map (μ:=ρ) hp.measurable.aemeasurable hu.aestronglyMeasurable
        rw [hp.map_eq] at H
        exact H.symm)
      _=_:=by simp
  rw [hEq,sub_self]

end YauGap.Rotation
