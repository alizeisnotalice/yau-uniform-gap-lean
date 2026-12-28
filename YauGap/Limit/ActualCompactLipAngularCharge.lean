module
public import YauGap.Limit.ActualCompactLipPointwise
public import YauGap.Rotation.ExponentialAngularApproxLimit

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem actualCompactLip_sharp_charge_limit (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))(P:ActualProductScalarData M f)
    (μ:Measure G){a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    (w:V)(t:ℝ)(hB:MeasurableSet (shortRotationBall V t)):
    Tendsto (fun j=>angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M) (fun x:S=>P.u j x) (physicalSurfaceNormal M c)) atTop
      (𝓝 (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M) (fun x:S=>f x) (physicalSurfaceNormal M c))):=by
  let m:=sphericalSurfaceMeasure M
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  let N:=physicalSurfaceNormal M c
  let H(p:S×S):ℝ:=jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hHm:Measurable H:=angularScaleJoint_measurable μ ν w t hB N hNm
  let C:=((μ (shortRotationBall V t)).toReal)⁻¹
  have hC:0≤C:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hHB(p:S×S):‖H p‖≤C:=by
    have h:=jointAngularReceiver_bounds (μ:=μ) (ν:=ν) w hB p.1 p.2 (hNu p.2) (hNu p.1)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  let b₀(x:S):ℝ:=f x
  let bF(j:ℕ)(x:S):ℝ:=P.u j x
  have bC:Continuous b₀:=hf.continuousOn.comp_continuous continuous_subtypeVal (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  have bFC(j:ℕ):Continuous (bF j):=(P.smooth j).continuous.comp continuous_subtypeVal
  have hFb(j:ℕ)(x:S):‖bF j x‖≤P.B:=P.value_bound j x (mem_sphere_zero_iff_norm.mp x.property)
  have hLb(x:S):Tendsto (fun j=>bF j x) atTop (𝓝 (b₀ x)):=P.value_limit x (mem_sphere_zero_iff_norm.mp x.property)
  have hfb(x:S):‖b₀ x‖≤P.B:=le_of_tendsto (hLb x).norm (Eventually.of_forall fun j=>hFb j x)
  have hEq₁(j:ℕ):angularScaleSharpIntegral μ ν w t m (bF j) N=boundedChargePair m H (bF j) (bF j):=
    sharpAngular_signed_pair μ ν w t hB m (bFC j).measurable hNm P.nonneg (hFb j) hNu
  have hEq₂:angularScaleSharpIntegral μ ν w t m b₀ N=boundedChargePair m H b₀ b₀:=
    sharpAngular_signed_pair μ ν w t hB m bC.measurable hNm P.nonneg hfb hNu
  change Tendsto (fun j=>angularScaleSharpIntegral μ ν w t m (bF j) N) atTop (𝓝 (angularScaleSharpIntegral μ ν w t m b₀ N))
  simp_rw [hEq₁,hEq₂]
  have hNorm:Tendsto (fun j=>∫x,‖bF j x-b₀ x‖∂m) atTop (𝓝 0):=by
    rw [←integral_zero S ℝ (μ:=m)]
    apply tendsto_integral_of_dominated_convergence (fun _=>2*P.B)
    · intro j;exact ((bFC j).sub bC).norm.aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact ae_of_all _ fun x=>by rw [norm_norm];exact (norm_sub_le _ _).trans (by linarith [hFb j x,hfb x])
    · exact ae_of_all _ fun x=>by simpa using ((hLb x).sub (tendsto_const_nhds (x:=b₀ x))).norm
  exact boundedChargePair_tendsto hHm hC hHB
    (fun j=>(bFC j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (bC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hNorm

end YauGap.Limit
