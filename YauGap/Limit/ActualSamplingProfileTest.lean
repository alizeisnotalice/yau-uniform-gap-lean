module
public import YauGap.Limit.ActualSamplingProfileDerivatives
public import YauGap.Limit.ActualRotationSamplingSum

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

/-- Fubini for the genuine Haar-shifted physical charge test. -/
theorem actualSampling_haar_fubini (hM:Hypersurface M)(κ:ℝ)
    (I:Measure G)[IsProbabilityMeasure I]
    {f ψ:V→ℝ}(hf:Measurable f)(hψ:Measurable ψ)
    {A B:ℝ}(hfB:∀ x∈unitSphere n,‖f x‖≤A)(hψB:∀ x∈unitSphere n,‖ψ x‖≤B):
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    (∫R:G,∫y,f y*ψ (stabilizerValue 0 R y)∂μM∂I)=
      ∫y,f y*(∫R:G,ψ (stabilizerValue 0 R y)∂I)∂μM:=by
  dsimp only
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  letI:IsFiniteMeasure μM:=(surfaceMeasure M).smul_finite ENNReal.ofReal_ne_top
  let F (p:G×V):ℝ:=f p.2*ψ (stabilizerValue 0 p.1 p.2)
  have hm:Measurable F:=(hf.comp measurable_snd).mul (hψ.comp
      (((isometry_stabilizerValue (0:V)).continuous.comp continuous_fst).clm_apply continuous_snd).measurable)
  have hS:∀ᵐ y∂μM,y∈unitSphere n:=Measure.ae_smul_measure
    ((ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet).mono fun x hx=>hM.2.2.1 x hx) _
  have hProdS:∀ᵐ p:G×V∂I.prod μM,p.2∈unitSphere n:=
    (measurePreserving_snd (μ:=I) (ν:=μM)).quasiMeasurePreserving.ae hS
  have hF:Integrable F (I.prod μM):=by
    apply Integrable.of_bound hm.aestronglyMeasurable (A*B)
    filter_upwards [hProdS] with p hp
    have hy:stabilizerValue 0 p.1 p.2∈unitSphere n:=
      (ContinuousLinearMap.norm_map_of_mem_unitary p.1.1.property p.2).trans hp
    change ‖f p.2*ψ (stabilizerValue 0 p.1 p.2)‖≤A*B
    rw [norm_mul]
    exact mul_le_mul (hfB _ hp) (hψB _ hy) (norm_nonneg _) ((norm_nonneg _).trans (hfB _ hp))
  change (∫R:G,∫y,f y*ψ (stabilizerValue 0 R y)∂μM∂I)=_
  rw [integral_integral_swap hF]
  simp_rw [integral_const_mul]
  rfl

/-- Actual normalized compact coefficient a=U/σ and the independently
identified wall derivative d=d_MU/σ. Both are produced for every
true Lipschitz source on the fixed hypersurface. -/
def actualSamplingCompactCoefficient (M:Set V)(κ σ weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(x:V):ℝ:=
  -(κ/(σ*W))*wedgeActualPotential M weight t k f x

def actualSamplingCompactTrace (M:Set V)(c:Round n→Bool)(κ σ weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(x:V):V:=
  (-(κ/(σ*W)))•actualCompactLipTrace M c weight t k f (intrinsicTraceGradient M f) x

theorem actualSamplingCompact_data
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    {a:S}{w:V}{μ:Measure G}{ν:Measure (orthogonalStabilizer (a:V))}
    {t C κ σ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(hC:0≤C):
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let a₀:=actualSamplingCompactCoefficient M κ σ weight t k f
    let d₀:=actualSamplingCompactTrace M c κ σ weight t k f
    Nonempty (ActualProductTraceData M a₀ d₀)∧
      (∀ᵐ x∂vol,DifferentiableAt ℝ (radialExtension a₀) x):=by
  dsimp only
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n weight t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  have h:=actualProduct_sphereLip_affine_trace hM hn hc (sphericalRadialAreaRatio_pos n) ht
    B.t_pi hC hC B.radial_integrable B.size hKd hf (-(κ/(σ*W))) 0
  change Nonempty (ActualProductTraceData M (fun x=>-(κ/(σ*W))*wedgeActualPotential M weight t k f x)
    (fun x=> (-(κ/(σ*W)))•actualCompactLipTrace M c weight t k f (intrinsicTraceGradient M f) x)) ∧
    (∀ᵐ x∂vol,DifferentiableAt ℝ (radialExtension (fun y=>-(κ/(σ*W))*wedgeActualPotential M weight t k f y)) x)
  simpa only [add_zero] using h

theorem actualSamplingCompact_physical_eq (M:Set V)(c:Round n→Bool)
    (κ σ weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(hσ:0<σ):
    (actualSignedCompactPotential M κ weight t k f=fun x=>σ*actualSamplingCompactCoefficient M κ σ weight t k f x)∧
    actualSignedCompactTrace M c κ weight t k f=fun x=>σ•actualSamplingCompactTrace M c κ σ weight t k f x:=by
  have hW:0<W:=roundVolume_mass_pos n
  constructor
  · funext x
    unfold actualSignedCompactPotential actualSamplingCompactCoefficient
    field_simp
  · funext x
    unfold actualSignedCompactTrace actualSamplingCompactTrace
    rw [smul_smul]
    congr 1
    field_simp

/-- Same actual U in scaled mainpair and the unscaled physical
compact equation, tested with the literal Lipschitz profile. -/
theorem actualSamplingCompact_test
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {f ψ:V→ℝ}{K L:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hψ:LipschitzOnWith L ψ (unitSphere n))
    (hfm:Measurable f)(hψm:Measurable ψ)
    {D E:ℝ}(hfB:∀ x∈unitSphere n,‖f x‖≤D)(hψB:∀ x∈unitSphere n,‖ψ x‖≤E)
    {a:S}{w:V}{μ:Measure G}{ν:Measure (orthogonalStabilizer (a:V))}
    {t C κ σ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(hC:0≤C)(hκ:0≤κ)(hσ:0<σ)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let a₀:=actualSamplingCompactCoefficient M κ σ weight t k f
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    let I:=shortHaarProbability μ t
    σ*(∫x,⟪gradient (radialExtension a₀) x,gradient (radialExtension ψ) x⟫_ℝ∂vol)=
      (∫y,f y*(∫R:G,ψ (stabilizerValue 0 R y)∂I)∂μM)-∫y,f y*ψ y∂μM:=by
  dsimp only
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let a₀:=actualSamplingCompactCoefficient M κ σ weight t k f
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  let I:=shortHaarProbability μ t
  have h:=actualSignedCompact_weak_test hM hc hn hf hψ B ht hC hκ
  have he:= (actualSamplingCompact_physical_eq M c κ σ weight t k f hσ).1
  have hA:∀ᵐ x∂vol,DifferentiableAt ℝ (radialExtension a₀) x:=
    (actualSamplingCompact_data hM hc hn hf (σ:=σ) (κ:=κ) B ht hC).2
  change (∫x,⟪gradient (radialExtension (actualSignedCompactPotential M κ weight t k f)) x,
        gradient (radialExtension ψ) x⟫_ℝ∂vol)=_ at h
  rw [he] at h
  have hD:(∫x,⟪gradient (radialExtension (fun y=>σ*a₀ y)) x,gradient (radialExtension ψ) x⟫_ℝ∂vol)=
      σ*(∫x,⟪gradient (radialExtension a₀) x,gradient (radialExtension ψ) x⟫_ℝ∂vol):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    have he:gradient (radialExtension (fun y=>σ*a₀ y)) x=σ•gradient (radialExtension a₀) x:=by
      simpa only [add_zero] using actualProduct_gradient_affine a₀ σ 0 hx
    rw [he,real_inner_smul_left]
  rw [hD,actualSampling_haar_fubini hM κ I hfm hψm hfB hψB] at h
  exact h

end YauGap.Limit
