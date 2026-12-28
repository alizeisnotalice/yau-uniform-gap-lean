module
public import YauGap.Limit.ActualCompactLipWeakGreen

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

/-- The physical charge test converges both in the original area
and the actual averaged rotation of that area, for the same smooth
approximants of the genuine Lipschitz sphere test. -/
theorem actualCompact_haar_test_limit (hM:Hypersurface M)
    {f ψ:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (Q:ActualProductScalarData M ψ)(κ:ℝ)(I:Measure G)[IsProbabilityMeasure I]:
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    Tendsto (fun j=>(∫U:G,∫y,f y*Q.u j (stabilizerValue 0 U y)∂μM∂I)
      -∫y,f y*Q.u j y∂μM) atTop
      (𝓝 ((∫U:G,∫y,f y*ψ (stabilizerValue 0 U y)∂μM∂I)-∫y,f y*ψ y∂μM)):=by
  dsimp only
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  letI:IsFiniteMeasure μM:=(surfaceMeasure M).smul_finite ENNReal.ofReal_ne_top
  obtain ⟨g,hg,he⟩:=hf.extend_real
  have hMae:∀ᵐ y∂μM,y∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) _
  have hSphere:∀ᵐ y∂μM,y∈unitSphere n:=hMae.mono fun y hy=>hM.2.2.1 y hy
  have hfg:f=ᵐ[μM]g:=hSphere.mono fun y hy=>he hy
  have hF (h:V→ℝ)(U:G):(∫y,f y*h (stabilizerValue 0 U y)∂μM)=
      ∫y,g y*h (stabilizerValue 0 U y)∂μM:=integral_congr_ae (hfg.mono fun y hy=>by dsimp only; rw [hy])
  have hF₀(h:V→ℝ):(∫y,f y*h y∂μM)=∫y,g y*h y∂μM:=
    integral_congr_ae (hfg.mono fun y hy=>by dsimp only; rw [hy])
  change Tendsto (fun j=>(∫U:G,∫y,f y*Q.u j (stabilizerValue 0 U y)∂μM∂I)
      -∫y,f y*Q.u j y∂μM) atTop
      (𝓝 ((∫U:G,∫y,f y*ψ (stabilizerValue 0 U y)∂μM∂I)-∫y,f y*ψ y∂μM))
  simp_rw [hF,hF₀]
  obtain ⟨D,hD⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hg.continuous.continuousOn
  let D₀:=max D 0
  have hD₀:0≤D₀:=le_max_right _ _
  have hB(y:V)(hy:y∈unitSphere n):‖g y‖≤D₀:=(hD y hy).trans (le_max_left _ _)
  have hRot (U:G)(y:V)(hy:y∈unitSphere n):stabilizerValue 0 U y∈unitSphere n:=
    (ContinuousLinearMap.norm_map_of_mem_unitary U.1.property y).trans hy
  have hInner(U:G):Tendsto (fun j=>∫y,g y*Q.u j (stabilizerValue 0 U y)∂μM) atTop
      (𝓝 (∫y,g y*ψ (stabilizerValue 0 U y)∂μM)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>D₀*Q.B)
    · intro j
      exact (hg.continuous.mul ((Q.smooth j).continuous.comp (stabilizerValue 0 U).continuous)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hSphere] with y hy
      rw [norm_mul]
      exact mul_le_mul (hB y hy) (Q.value_bound j _ (hRot U y hy)) (norm_nonneg _) hD₀
    · filter_upwards [hSphere] with y hy
      exact (Q.value_limit _ (hRot U y hy)).const_mul _
  have hUnrot:Tendsto (fun j=>∫y,g y*Q.u j y∂μM) atTop
      (𝓝 (∫y,g y*ψ y∂μM)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>D₀*Q.B)
    · intro j
      exact (hg.continuous.mul (Q.smooth j).continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hSphere] with y hy
      rw [norm_mul]
      exact mul_le_mul (hB y hy) (Q.value_bound j _ hy) (norm_nonneg _) hD₀
    · filter_upwards [hSphere] with y hy
      exact (Q.value_limit _ hy).const_mul _
  apply Tendsto.sub _ hUnrot
  apply tendsto_integral_of_dominated_convergence (fun _=>D₀*Q.B*μM.real univ)
  · intro j
    have hF:Continuous (fun p:G×V=>g p.2*Q.u j (stabilizerValue 0 p.1 p.2)):=
      (hg.continuous.comp continuous_snd).mul ((Q.smooth j).continuous.comp
        (((isometry_stabilizerValue (0:V)).continuous.comp continuous_fst).clm_apply continuous_snd))
    exact hF.measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · exact integrable_const _
  · intro j
    apply ae_of_all
    intro U
    refine (norm_integral_le_of_norm_le (integrable_const (D₀*Q.B)) ?_).trans_eq ?_
    · filter_upwards [hSphere] with y hy
      rw [norm_mul]
      exact mul_le_mul (hB y hy) (Q.value_bound j _ (hRot U y hy)) (norm_nonneg _) hD₀
    · rw [integral_const,smul_eq_mul,mul_comm]
  · exact ae_of_all _ hInner

/-- A genuinely Lipschitz test in the physical signed Green equation.
Here U and its weak derivative are the literal compact kernel, and
the resulting rotation difference has the original sign. -/
theorem actualSignedCompact_weak_test
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {f ψ:V→ℝ}{K L:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hψ:LipschitzOnWith L ψ (unitSphere n))
    {a:S}{w:V}{μ:Measure G}{ν:Measure (orthogonalStabilizer (a:V))}
    {t C κ:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(hC:0≤C)(hκ:0≤κ)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let weight:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let U:=actualSignedCompactPotential M κ weight t k f
    let μM:=ENNReal.ofReal κ • surfaceMeasure M
    let I:=shortHaarProbability μ t
    (∫x,⟪gradient (radialExtension U) x,gradient (radialExtension ψ) x⟫_ℝ∂vol)=
      (∫R:G,∫y,f y*ψ (stabilizerValue 0 R y)∂μM∂I)-∫y,f y*ψ y∂μM:=by
  dsimp only
  let weight:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let U:=actualSignedCompactPotential M κ weight t k f
  let μM:=ENNReal.ofReal κ • surfaceMeasure M
  let I:=shortHaarProbability μ t
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n weight t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  obtain ⟨⟨P₀⟩,hP₀⟩:=actualProduct_sphereLip_affine_trace hM hn hc
    (sphericalRadialAreaRatio_pos n) ht B.t_pi hC hC B.radial_integrable B.size hKd hf
    (-(κ/(Measure.real (roundVolume n) univ))) 0
  have hP:Nonempty (ActualProductWeakCoefficientData M U):=by
    obtain ⟨P⟩:=P₀.toActualProductWeakCoefficientData.congr_sphere
      (g:=U) (by intro x hx; dsimp [U,actualSignedCompactPotential]; rw [add_zero])
    exact ⟨P⟩
  obtain ⟨P⟩:=hP
  obtain ⟨Q⟩:=actualProduct_scalar_data_sphere hM hc ψ hψ
  have hL:=actualCompact_test_gradient_limit P Q
  have hR:=actualCompact_haar_test_limit hM hf Q κ I
  have he(j:ℕ):(∫x,⟪gradient (radialExtension U) x,roundGradient (Q.u j) x⟫_ℝ∂vol)=
      (∫R:G,∫y,f y*Q.u j (stabilizerValue 0 R y)∂μM∂I)-∫y,f y*Q.u j y∂μM:=by
    rw [actualCompact_weak_green P (Q.smooth j)]
    exact actualSignedCompact_distribution hM hn hf B ht hC hκ (Q.smooth j)
  exact tendsto_nhds_unique (hL.congr he) hR

end YauGap.Limit
