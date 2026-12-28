module
public import YauGap.Limit.ActualSamplingUnrotated

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ

/-- The actual nonnegative angular integral, divided by σ, with the
literal signed compact potential. No separate angular error is
postulated: use its actual measured absolute bound. -/
theorem actualSampling_angular_one
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hfm:Measurable f)(hfb:∀x∈unitSphere n,0≤f x∧f x≤1)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C κ σ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)
    (hκ:0≤κ)(hσ:0<σ)[IsProbabilityMeasure (shortHaarProbability μ t)]:
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let a₀:=actualSamplingCompactCoefficient M κ σ weight t k f
    let d₀:=actualSamplingCompactTrace M c κ σ weight t k f
    let I:=shortHaarProbability μ t
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc f hf)
    0≤(1/2:ℝ)*(κ^2*W/σ*incrementTensorEnergy I T)+
      2*(∫x,⟪intrinsicTraceGradient M f x,d₀ x⟫_ℝ∂μM)-
      (n:ℝ)*(∫x,f x*a₀ x∂μM)+
      (n:ℝ)*C/(W*σ)*t^2*(∫x,|f x|∂μM)^2:=by
  dsimp only
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let a₀:=actualSamplingCompactCoefficient M κ σ weight t k f
  let d₀:=actualSamplingCompactTrace M c κ σ weight t k f
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  let I:=shortHaarProbability μ t
  let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc f hf)
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  have hW:0<W:=roundVolume_mass_pos n
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have h0:=angularScaleSharpIntegral_nonneg μ ν w t B.sharp.ball_measurable
    (sphericalSurfaceMeasure M) (fun x:S=>f x) _ (hfm.comp measurable_subtypeVal) hNm
    (fun x=>hfb x (mem_sphere_zero_iff_norm.mp x.property)) hNu
  have hI0:0≤W⁻¹*angularScaleSharpIntegral μ ν w t (actualPhysicalAngularSource M κ)
      (fun x:S=>f x) (physicalSurfaceNormal M c):=by
    rw [actualPhysicalAngularIntegral_scale hM hκ]
    exact mul_nonneg (by positivity) h0
  obtain ⟨ε,hε,he⟩:=actualSignedCompact_angular hM hc hn hf hw haw B ht htsmall hC hκ
  have hL:(∫x,⟪intrinsicTraceGradient M f x,actualSignedCompactTrace M c κ weight t k f x⟫_ℝ∂μM)=
      σ*(∫x,⟪intrinsicTraceGradient M f x,d₀ x⟫_ℝ∂μM):=by
    rw [(actualSamplingCompact_physical_eq M c κ σ weight t k f hσ).2]
    simp_rw [real_inner_smul_right,integral_const_mul]
    rfl
  have hU:(∫x,f x*actualSignedCompactPotential M κ weight t k f x∂μM)=
      σ*(∫x,f x*a₀ x∂μM):=by
    rw [(actualSamplingCompact_physical_eq M c κ σ weight t k f hσ).1,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun _=>by dsimp only [a₀];ring
  change W⁻¹*angularScaleSharpIntegral μ ν w t (actualPhysicalAngularSource M κ)
      (fun x:S=>f x) (physicalSurfaceNormal M c)=
      (1/2:ℝ)*(κ^2*W*incrementTensorEnergy I T)+
      2*(∫x,⟪intrinsicTraceGradient M f x,actualSignedCompactTrace M c κ weight t k f x⟫_ℝ∂μM)-
      (n:ℝ)*(∫x,f x*actualSignedCompactPotential M κ weight t k f x∂μM)+ε at he
  rw [hL,hU] at he
  have hE:ε≤(n:ℝ)*C*t^2/W*(∫x,|f x|∂μM)^2:=(le_abs_self _).trans hε
  change 0≤(1/2:ℝ)*(κ^2*W/σ*incrementTensorEnergy I T)+
      2*(∫x,⟪intrinsicTraceGradient M f x,d₀ x⟫_ℝ∂μM)-
      (n:ℝ)*(∫x,f x*a₀ x∂μM)+(n:ℝ)*C/(W*σ)*t^2*(∫x,|f x|∂μM)^2
  apply (mul_le_mul_iff_right₀ hσ).mp
  rw [mul_zero,mul_comm σ]
  have hh:(1/2:ℝ)*(κ^2*W*incrementTensorEnergy I T)+
      2*σ*(∫x,⟪intrinsicTraceGradient M f x,d₀ x⟫_ℝ∂μM)-
      (n:ℝ)*σ*(∫x,f x*a₀ x∂μM)+(n:ℝ)*C*t^2/W*(∫x,|f x|∂μM)^2=
      ((1/2:ℝ)*(κ^2*W/σ*incrementTensorEnergy I T)+
      2*(∫x,⟪intrinsicTraceGradient M f x,d₀ x⟫_ℝ∂μM)-
      (n:ℝ)*(∫x,f x*a₀ x∂μM)+(n:ℝ)*C/(W*σ)*t^2*(∫x,|f x|∂μM)^2)*σ:=by
    field_simp
    <;> ring
  rw [←hh]
  linarith only [hI0,he,hE]

end YauGap.Limit
