module
public import YauGap.Limit.ActualCompactLipAngularIdentity
public import YauGap.Rotation.ExponentialCompactPhysicalDifference
public import YauGap.Hodge.ActualProductTestProfileFamily

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ

/-- The manuscript uses unnormalized round volume and the signed compact
difference (R−1). The actual radial kernel is positive and normalized
relative to probability volume. Both the minus sign and 1/W matter. -/
def actualSignedCompactPotential (M:Set V)(κ weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(x:V):ℝ:=
  -(κ/W)*wedgeActualPotential M weight t k f x

def actualSignedCompactTrace (M:Set V)(c:Round n→Bool)(κ weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(x:V):V:=
  (-(κ/W)) • actualCompactLipTrace M c weight t k f (intrinsicTraceGradient M f) x

/-- The exact signed physical compact equation, with the true scalar
Haar test and actual physical area κ dS, against smooth tests. -/
theorem actualSignedCompact_distribution
    (hM:Hypersurface M)(hn:2≤n)
    {f:V→ℝ}{L:ℝ≥0}(hf:LipschitzOnWith L f (unitSphere n))
    {a:S}{w:V}{μ:Measure G}{ν:Measure (orthogonalStabilizer (a:V))}
    {t C κ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(hC:0≤C)(hκ:0≤κ)
    [IsProbabilityMeasure (shortHaarProbability μ t)]
    {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ):
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    let I:=shortHaarProbability μ t
    (∫x,actualSignedCompactPotential M κ weight t k f x*(-roundLaplacian φ x)∂sphereVolume n)=
      (∫U:G,∫y,f y*φ (stabilizerValue 0 U y)∂μM∂I)-∫y,f y*φ y∂μM:=by
  dsimp only
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let I:=shortHaarProbability μ t
  let m:=sphericalSurfaceMeasure M
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨g,hg,hEq⟩:=hf.extend_real
  have hEqM:EqOn f g M:=fun x hx=>hEq (hM.2.2.1 x hx)
  have hUeq:wedgeActualPotential M weight t k f=wedgeActualPotential M weight t k g:=
    actualProduct_potential_congr_source hM weight t k hEqM
  have hbC:Continuous (fun x:S=>g x):=hg.continuous.comp continuous_subtypeVal
  obtain ⟨D,_,hD⟩:=continuous_sphere_bounded hbC
  let K:=radialCompactGreen n weight t k
  let P:=compactChargePotential m K (fun x:S=>g x)
  have hP(x:S):P x=W⁻¹*wedgeActualPotential M weight t k g x:=
    compactChargePotential_eq_physical hM B.kernel_measurable hg.continuous x
  have hDist:=compactChargePotential_distribution m B.kernel_measurable B.nonnegative
    B.row_integrable B.row_bound I B.distribution hbC.measurable hD hφ
  have hPc:ContinuousOn (wedgeActualPotential M weight t k g) (unitSphere n):=
    actualProduct_potential_continuous hM hn (sphericalRadialAreaRatio_pos n) ht B.t_pi hC
      B.radial_integrable B.size hg.continuous
  have hVol: AEStronglyMeasurable (fun x:V=>wedgeActualPotential M weight t k g x*(-roundLaplacian φ x)) (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict,←unitSphere_eq_sphere]
    exact (hPc.mul (continuous_roundLaplacian hφ).neg.continuousOn).aestronglyMeasurable (isCompact_unitSphere n).measurableSet
  have hL:(∫x:S,P x*(-roundLaplacian φ x)∂ρ)=W⁻¹*(W⁻¹*(∫x,wedgeActualPotential M weight t k g x*(-roundLaplacian φ x)∂sphereVolume n)):=by
    simp_rw [hP,mul_assoc]
    rw [integral_const_mul,integral_sphericalProbability_ambient_ae _ hVol]
  have hR(U:G):(∫y:S,g y*φ (rotationEvaluation y U)∂m)=
      W⁻¹*(∫y,g y*φ (stabilizerValue 0 U y)∂surfaceMeasure M):=
    integral_sphericalSurfaceMeasure_ae hM _ (hg.continuous.mul (hφ.continuous.comp (stabilizerValue 0 U).continuous)).aestronglyMeasurable
  have hR₀:(∫y:S,g y*φ y∂m)=W⁻¹*(∫y,g y*φ y∂surfaceMeasure M):=
    integral_sphericalSurfaceMeasure_ae hM _ (hg.continuous.mul hφ.continuous).aestronglyMeasurable
  change (∫x:S,P x*(-roundLaplacian φ x)∂ρ)=(∫y:S,g y*φ y∂m)-
    ∫U:G,∫y:S,g y*φ (rotationEvaluation y U)∂m∂I at hDist
  simp_rw [hL,hR₀,hR,integral_const_mul] at hDist
  have hW:W⁻¹≠0:=inv_ne_zero (roundVolume_mass_pos n).ne'
  have hD':W⁻¹*(∫x,wedgeActualPotential M weight t k g x*(-roundLaplacian φ x)∂sphereVolume n)=
      (∫y,g y*φ y∂surfaceMeasure M)-∫U:G,∫y,g y*φ (stabilizerValue 0 U y)∂surfaceMeasure M∂I:=by
    apply mul_left_cancel₀ hW
    rw [mul_sub]
    exact hDist
  have he(U:G):(∫y,f y*φ (stabilizerValue 0 U y)∂μM)=(∫y,g y*φ (stabilizerValue 0 U y)∂μM):=by
    apply integral_congr_ae
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) (ENNReal.ofReal κ)] with y hy
    rw [hEqM hy]
  have he₀:(∫y,f y*φ y∂μM)=(∫y,g y*φ y∂μM):=by
    apply integral_congr_ae
    filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) (ENNReal.ofReal κ)] with y hy
    rw [hEqM hy]
  change (∫x,actualSignedCompactPotential M κ weight t k f x*(-roundLaplacian φ x)∂sphereVolume n)=
    (∫U:G,∫y,f y*φ (stabilizerValue 0 U y)∂μM∂I)-∫y,f y*φ y∂μM
  unfold actualSignedCompactPotential
  rw [hUeq,he₀]
  conv_rhs => lhs; arg 2; ext U; rw [he U]
  simp_rw [mul_assoc,integral_const_mul]
  simp only [μM,integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  rw [integral_const_mul]
  rw [div_eq_mul_inv]
  nlinarith [congrArg (fun x:ℝ=>κ*x) hD']

end YauGap.Limit
