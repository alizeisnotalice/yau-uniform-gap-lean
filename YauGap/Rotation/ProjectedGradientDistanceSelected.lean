module

public import YauGap.Rotation.ProjectedGradientDistanceAveraging
public import YauGap.Rotation.ProjectedGradientDistanceContact

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace BigOperators
namespace YauGap.Rotation

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable {n:ℕ} {M:Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- A full-volume set on the sphere is seen almost surely by the actual
short Haar law at every center; this follows from its genuine density. -/
theorem projectedGradient_goodSet_rotated_ae (y:S)
    {A:Set S} (hA:MeasurableSet A) (hA0:ρ Aᶜ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0) :
    ∀ᵐ U∂shortHaarProbability μ t,rotationEvaluation y U∈A := by
  obtain ⟨w,hw,hyw⟩:=exists_referenceSphericalTangent n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y
  let ν:=compactHaarProbability (orthogonalStabilizer (y:V))
  have hm:=shortHaarProbability_map y hw hyw (μ:=μ) (ν:=ν) hB hBt
  have hN:((shortHaarProbability μ t).map (rotationEvaluation y)) Aᶜ=0:=by
    rw [hm]
    exact withDensity_absolutelyContinuous _ _ hA0
  apply (ae_map_iff (measurable_rotationEvaluation y).aemeasurable hA).mp
  exact ae_iff.mpr hN

/-- Actual rotated surface contact estimate on the same projected
gradient occurring in the short Haar average, with the strict lower
distance used to identify the clipped extension and the original trace. -/
theorem projectedGradient_rotated_contact_ae (hM:Hypersurface M) (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    {R:Set V} (hR:IsOpen R) {d:ℝ} (hd:0<d)
    {η:V→ℝ} {K:ℝ≥0} (hη:LipschitzWith K η)
    (a:ℝ≥0∞) (ha:a≠⊤)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0)
    (hD:∀ U∈shortRotationBall V t,∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R,
      d<Contacts.distance M v L x)
    (hContacts:∀ U∈shortRotationBall V t,∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R,
      ∃ y∈M,1/4<v y ∧ Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    (hs:∀ U∈shortRotationBall V t,(Unitary.linearIsometryEquiv U.1) '' closure (M∩support η)⊆R) :
    let ψ:=clippedWeightedLogDistance M v L d
    let c:=Contacts.contactCoercivity n L
    let τ:=volumeSphereTraceMeasure M a
    ∀ᵐ U∂shortHaarProbability μ t,
      (∫ y:S,η y^2*rotatedProjectedGradientEnergy M ψ y U∂τ)≤
        (2*(1+2*L*C₃)/c)*(∫ x,η x^2∂(a•surfaceMeasure M))+
        (4/c^2)*(∫ x,‖intrinsicTraceGradient M η x‖^2∂(a•surfaceMeasure M)) := by
  let ψ:=clippedWeightedLogDistance M v L d
  let τ:=volumeSphereTraceMeasure M a
  let m:=shortHaarProbability μ t
  let : IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let : IsFiniteMeasure τ:=projectedGradient_traceSphere_finite hM ha
  obtain ⟨A,hA,hA0,hAG⟩:=projectedGradient_goodSphereSet (clippedWeightedLogDistance_lipschitz hM hv hne hL.le hd)
  have hJoint : MeasurableSet {p:S×G|rotationEvaluation p.1 p.2∈A}:=hA.preimage projectedGradient_eval_measurable
  have hFub : ∀ᵐ U∂m,∀ᵐ y∂τ,rotationEvaluation y U∈A := by
    apply (ae_ae_comm (μ:=τ) (ν:=m) hJoint).mp
    exact ae_of_all _ fun y=>projectedGradient_goodSet_rotated_ae y hA hA0 hB hBt
  have hAE : ∀ᵐ U∂m,U∈shortRotationBall V t:=ae_smul_measure (ae_restrict_mem hB) _
  filter_upwards [hFub,hAE] with U hU hUt
  let e:=Unitary.linearIsometryEquiv U.1
  let M':=e '' M
  let Q:=weightedLogDistance M v L
  have hM' := rotated_hypersurface e hM
  have H := rotated_contact_cutoff_integral e hM hn hv hBounds hne hL hC hSmooth hLap hR
    (fun x hx=>hd.trans (hD U hUt x hx)) (hContacts U hUt) hη (hs U hUt) a
  let F x := η x^2*‖intrinsicTraceGradient M' Q (e x)‖^2
  have hF : Measurable F := (hη.continuous.measurable.pow_const _).mul
    (((intrinsicTraceGradient_measurable hM' Q).comp e.continuous.measurable).norm.pow_const _)
  have hMap : (∫ y:S,F y∂τ)=∫ x,F x∂(a•surfaceMeasure M) := by
    rw [←projectedGradient_traceSphere_map hM a]
    exact (integral_map measurable_subtypeVal.aemeasurable hF.aestronglyMeasurable).symm
  have hEq : (∫ y:S,η y^2*rotatedProjectedGradientEnergy M ψ y U∂τ)=∫ y:S,F y∂τ := by
    apply integral_congr_ae
    filter_upwards [hU,projectedGradient_traceSphere_ae hM a] with y hy hyM
    by_cases he:η (y:V)=0
    · simp [he,F]
    let x := rotationEvaluation y U
    have hxM : (x:V)∈M':=⟨y,hyM,rfl⟩
    have hxR : (x:V)∈R:=(hs U hUt) ⟨y,subset_closure ⟨hyM,he⟩,rfl⟩
    have hxD := hD U hUt (x:V) ⟨hxM,hxR⟩
    have hGrad := intrinsicTraceGradient_eventuallyEq hM' hxM
      (clippedWeightedLogDistance_eventuallyEq hM hv hne hL.le hxD)
    rw [intrinsicTraceGradient_radial_eq hM' hxM (hAG x hy)] at hGrad
    let z:=gradient (radialExtension ψ) (x:V)
    have hP := rotated_surfaceTangent e hM hyM (e.symm z)
    rw [e.apply_symm_apply] at hP
    have hNorm:‖intrinsicTraceGradient M' Q (x:V)‖=
      ‖surfaceTangent M (y:V) (e.symm z)‖:=by
      rw [←hGrad]; exact congrArg norm hP |>.trans (e.norm_map _)
    change η (y:V)^2*‖surfaceTangent M (y:V) (e.symm z)‖^2=
      η (y:V)^2*‖intrinsicTraceGradient M' Q (x:V)‖^2
    rw [hNorm]
  rw [hEq,hMap]
  exact H

/-- Case (b) of the projected-gradient lemma, with the actual weighted
log-distance on the true selected positive-distance neighborhoods.
The cutoff is globally Lipschitz (a local compact trace cutoff can be
extended by the proved ambient_cutoff_extension). Its rotated support,
positive lower distance, and interior contacts are the precise
geometric inputs. -/
theorem projectedGradient_distance_single_scale (hn:2≤n) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧
    ∀ (M:Set V) (hM:Hypersurface M) (v:V→ℝ) (L:ℝ)
      (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
      (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC₃:0≤C₃)
      (hSmooth:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
      (hLap:∀ (W:Set (E n)) (Y:E n→V),Patch M W Y→∀ b∈W,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
      {R:Set V} (hR:IsOpen R) {d:ℝ} (hd:0<d)
      {η:V→ℝ} {K:ℝ≥0} (hη:LipschitzWith K η)
      (a:ℝ≥0∞) (ha:a≠⊤)
      {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
      {h:ℝ},0<h→h<δ→
      MeasurableSet (shortRotationBall V (2*h))→μ (shortRotationBall V (2*h))≠0→
      (∀ U∈shortRotationBall V (2*h),∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R,
        d<Contacts.distance M v L x)→
      (∀ U∈shortRotationBall V (2*h),∀ x∈((Unitary.linearIsometryEquiv U.1) '' M)∩R,
        ∃ y∈M,1/4<v y ∧ Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)→
      (∀ U∈shortRotationBall V (2*h),(Unitary.linearIsometryEquiv U.1) '' closure (M∩support η)⊆R)→
      let c:=Contacts.contactCoercivity n L
      let ψ:=clippedWeightedLogDistance M v L d
      (∫ y:S,η y^2*projectedGradientBallEnergy M ψ y h∂volumeSphereTraceMeasure M a)≤
        C*(2*((2*(1+2*L*C₃)/c)*(∫ x,η x^2∂(a•surfaceMeasure M))+
          (4/c^2)*(∫ x,‖intrinsicTraceGradient M η x‖^2∂(a•surfaceMeasure M)))+
          18*(2*h)^2*(4*(Real.exp L/d))^2*(∫ x,η x^2∂(a•surfaceMeasure M))) := by
  obtain ⟨δ,C,hδ,hC,hAvg⟩:=projectedGrad_ball_average_from_rotation (n:=n) hn
  refine ⟨δ,C,hδ,hC,?_⟩
  intro M hM v L hv hBounds hne C₃ hL hC₃ hSmooth hLap R hR d hd η K hη a ha μ _ _ _ h hh hδ' hB hBt hD hContacts hs
  let ψ:=clippedWeightedLogDistance M v L d
  let c:=Contacts.contactCoercivity n L
  let A:=(2*(1+2*L*C₃)/c)*(∫ x,η x^2∂(a•surfaceMeasure M))+
          (4/c^2)*(∫ x,‖intrinsicTraceGradient M η x‖^2∂(a•surfaceMeasure M))
  have hAE := projectedGradient_rotated_contact_ae hM (by omega) hv hBounds hne hL hC₃
    hSmooth hLap hR hd hη a ha hB hBt hD hContacts hs
  have h := hAvg M hM a ha (clippedWeightedLogDistance_lipschitz hM hv hne hL.le hd)
    hη.continuous hh hδ' hB hBt A hAE
  have hMap : (∫ y:S,η y^2∂volumeSphereTraceMeasure M a)=∫ x,η x^2∂(a•surfaceMeasure M):=by
    rw [←projectedGradient_traceSphere_map hM a]
    exact (integral_map measurable_subtypeVal.aemeasurable (hη.continuous.measurable.pow_const 2).aestronglyMeasurable).symm
  rw [hMap] at h
  exact h

end YauGap.Rotation
