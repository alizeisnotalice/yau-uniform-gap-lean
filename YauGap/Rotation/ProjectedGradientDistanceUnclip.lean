module

public import YauGap.Rotation.ProjectedGradientDistanceSelected

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace BigOperators
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- The clipping does not alter the actual radial gradient anywhere in
the strict distance region, including totalized derivatives at points
where differentiability fails. -/
theorem projectedGradientDistance_unclip_gradient (hM:Hypersurface M)
    (hv:ContinuousOn v M) (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    {d:ℝ} (x:S) (hx:d<Contacts.distance M v L (x:V)) :
    gradient (radialExtension (clippedWeightedLogDistance M v L d)) (x:V)=
      gradient (radialExtension (weightedLogDistance M v L)) (x:V) := by
  have hEq := clippedWeightedLogDistance_eventuallyEq hM hv hne hL hx
  have hC:ContinuousAt radialRetraction (x:V):=(contDiffAt_radialRetraction (k:=∞)
    (by intro h;have H:=mem_sphere_zero_iff_norm.mp x.property;simp [h] at H)).continuousAt
  have hEq':radialExtension (clippedWeightedLogDistance M v L d)=ᶠ[𝓝 (x:V)]
      radialExtension (weightedLogDistance M v L) := by
    have h:=hC.tendsto
    rw [radialRetraction_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)] at h
    exact h.eventually hEq
  unfold gradient
  rw [hEq'.fderiv_eq]

theorem projectedGradientBallEnergy_unclip (hM:Hypersurface M)
    (hv:ContinuousOn v M) (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    {d h:ℝ} (y:S)
    (hBall:∀ x∈projectedGradientBall y h,d<Contacts.distance M v L (x:V)) :
    projectedGradientBallEnergy M (weightedLogDistance M v L) y h=
      projectedGradientBallEnergy M (clippedWeightedLogDistance M v L d) y h := by
  unfold projectedGradientBallEnergy
  apply integral_congr_ae
  have hAE : ∀ᵐ x∂projectedGradientBallProbability y h,x∈projectedGradientBall y h :=
    ae_smul_measure (ae_restrict_mem (projectedGradientBall_measurable y h)) _
  filter_upwards [hAE] with x hx
  unfold projectedGradientEnergy
  rw [projectedGradientDistance_unclip_gradient hM hv hne hL x (hBall x hx)]

theorem projectedGradientBallEnergy_bounds (hM:Hypersurface M) {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ)
    (y:S) {h:ℝ} (hh:0<h) (hh₁:h≤1) :
    0≤projectedGradientBallEnergy M ψ y h ∧ projectedGradientBallEnergy M ψ y h≤(4*(K:ℝ))^2:=by
  let : IsProbabilityMeasure (projectedGradientBallProbability y h):=projectedGradientBallProbability_isProbability hh hh₁ y
  have hm : Measurable (projectedGradientEnergy M ψ y):=
    (projectedGradient_transport_measurable hM ψ).comp (f:=fun x:S=>(y,x)) (measurable_const.prodMk measurable_id)
  have hI:Integrable (projectedGradientEnergy M ψ y) (projectedGradientBallProbability y h):=
    Integrable.of_bound hm.aestronglyMeasurable ((4*(K:ℝ))^2) (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (projectedGradientEnergy_bounds hM hψ y x).1]
      exact (projectedGradientEnergy_bounds hM hψ y x).2)
  exact ⟨integral_nonneg fun x=>(projectedGradientEnergy_bounds hM hψ y x).1,
    (integral_mono hI (integrable_const _) (fun x=>(projectedGradientEnergy_bounds hM hψ y x).2)).trans_eq (by simp)⟩

/-- On the actual smaller source patch the cutoff equals one. Hence the
unclipped projected-gradient ball average on that patch is dominated by
the weighted clipped estimate. -/
theorem projectedGradient_distance_smaller_patch (hM:Hypersurface M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L) {d:ℝ} (hd:0<d)
    {η:V→ℝ} (hη:Continuous η) (a:ℝ≥0∞) (ha:a≠⊤)
    {h:ℝ} (hh:0<h) (hh₁:h≤1) {P:Set S} (hP:MeasurableSet P)
    (hOne:∀ y∈P,η y=1)
    (hBall:∀ y∈P,∀ x∈projectedGradientBall y h,d<Contacts.distance M v L (x:V)) :
    (∫ y in P,projectedGradientBallEnergy M (weightedLogDistance M v L) y h∂volumeSphereTraceMeasure M a)≤
    ∫ y:S,η y^2*projectedGradientBallEnergy M (clippedWeightedLogDistance M v L d) y h∂volumeSphereTraceMeasure M a := by
  let ψ:=clippedWeightedLogDistance M v L d
  let τ:=volumeSphereTraceMeasure M a
  let : IsFiniteMeasure τ:=projectedGradient_traceSphere_finite hM ha
  let B:ℝ:=(4*(Real.exp L/d))^2
  have hψ:=clippedWeightedLogDistance_lipschitz hM hv hne hL hd
  have hB(y:S):0≤projectedGradientBallEnergy M ψ y h ∧ projectedGradientBallEnergy M ψ y h≤B:=
    projectedGradientBallEnergy_bounds hM hψ y hh hh₁
  obtain ⟨Z,hZ⟩:=(isCompact_sphere (0:V) 1).exists_bound_of_continuousOn hη.continuousOn
  have hMeas := ((hη.measurable.comp measurable_subtypeVal).pow_const 2).mul (projectedGradientBallEnergy_measurable hM ψ h)
  have hI:Integrable (fun y:S=>η y^2*projectedGradientBallEnergy M ψ y h) τ:=
    Integrable.of_bound hMeas.aestronglyMeasurable ((max Z 0)^2*B) (ae_of_all τ fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hB y).1)]
      have hZ':|η (y:V)|≤max Z 0:=(hZ y y.property).trans (le_max_left _ _)
      have hSq:=pow_le_pow_left₀ (abs_nonneg _) hZ' 2
      rw [sq_abs] at hSq
      exact mul_le_mul hSq (hB y).2 (hB y).1 (sq_nonneg _))
  have heq: P.indicator (fun y=>projectedGradientBallEnergy M (weightedLogDistance M v L) y h)=
      P.indicator (fun y=>projectedGradientBallEnergy M ψ y h) := by
    funext y
    by_cases hy:y∈P
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      exact projectedGradientBallEnergy_unclip hM hv hne hL y (hBall y hy)
    · rw [indicator_of_notMem hy,indicator_of_notMem hy]
  rw [←integral_indicator hP,heq]
  apply integral_mono (Integrable.of_bound ((projectedGradientBallEnergy_measurable hM ψ h).indicator hP).aestronglyMeasurable B
    (ae_of_all τ fun y=>by
      by_cases hy:y∈P
      · rw [indicator_of_mem hy,Real.norm_eq_abs,abs_of_nonneg (hB y).1];exact (hB y).2
      · rw [indicator_of_notMem hy,norm_zero];positivity)) hI
  intro y
  change P.indicator (fun y=>projectedGradientBallEnergy M ψ y h) y≤η (y:V)^2*projectedGradientBallEnergy M ψ y h
  by_cases hy:y∈P
  · rw [indicator_of_mem hy,hOne y hy,one_pow,one_mul]
  · rw [indicator_of_notMem hy];exact mul_nonneg (sq_nonneg _) (hB y).1

end YauGap.Rotation
