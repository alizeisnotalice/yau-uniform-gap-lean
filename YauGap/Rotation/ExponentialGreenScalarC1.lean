module
public import YauGap.Rotation.ExponentialGreenScalarIBP

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "F" => LocalAmbient n
local notation "S" => RoundSphere n

private theorem exists_global_bound_of_compactSupport {V:Type*}
    [NormedAddCommGroup V] {f:F→V} (hf:Continuous f) (hF:HasCompactSupport f):
    ∃ C:ℝ,0≤C ∧ ∀ x,‖f x‖≤C:=by
  obtain ⟨A,hA⟩:=(hF.isCompact.image hf.norm).bddAbove
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport f
  · exact (hA ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · have hz:f x=0:=notMem_support.mp (fun h=>hx (subset_tsupport _ h))
    simp [hz]

/-- The same actual spherical integration by parts now for a C¹ scalar
with no smoothness approximation hypothesis. Only the other test is smooth. -/
theorem sphereScalarIBP_C1_compact {f φ:F→ℝ} (hf:ContDiff ℝ 1 f) (hF:HasCompactSupport f)
    (hφ:ContDiff ℝ ∞ φ):
    (∫ q:S,f q * roundLaplacian φ q ∂sphericalProbability F)+
      (∫ q:S,fderiv ℝ f q (roundGradient φ q) ∂sphericalProbability F)=0:=by
  let μ:=sphericalProbability F
  let fJ (j:ℕ):F→ℝ:=besselTraceMollify volume f j
  have hfJ (j:ℕ):ContDiff ℝ ∞ (fJ j):=bessel_trace_mollify_smooth volume f hf.continuous j
  have hGrad:Continuous (roundGradient φ):=
    (contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt :
      ContDiff ℝ ∞ (roundGradient φ)).continuous
  have hLap:=continuous_roundLaplacian hφ
  obtain ⟨A,hA,hAb⟩:=exists_global_bound_of_compactSupport hf.continuous hF
  obtain ⟨B,hB,hBb⟩:=exists_global_bound_of_compactSupport
    (hf.continuous_fderiv (by simp)) (hF.fderiv ℝ)
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C,hC⟩:=isCompact_univ.bddAbove_image (f:=fun q:S=>‖roundLaplacian φ q‖)
    (hLap.norm.comp continuous_subtypeVal).continuousOn
  obtain ⟨D,hD⟩:=isCompact_univ.bddAbove_image (f:=fun q:S=>‖roundGradient φ q‖)
    (hGrad.norm.comp continuous_subtypeVal).continuousOn
  have hCb (q:S):‖roundLaplacian φ q‖≤max 0 C:=(hC (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
  have hDb (q:S):‖roundGradient φ q‖≤max 0 D:=(hD (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
  have hA' : Tendsto (fun j=>∫ q:S,fJ j q*roundLaplacian φ q ∂μ) atTop
      (𝓝 (∫ q:S,f q*roundLaplacian φ q ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>A*max 0 C)
    · exact fun j=>(((hfJ j).continuous.comp continuous_subtypeVal).mul (hLap.comp continuous_subtypeVal)).aestronglyMeasurable
    · exact integrable_const _
    · refine fun j=>ae_of_all _ fun q=>?_
      rw [norm_mul]
      exact mul_le_mul (greenMollifier_norm_le f hAb j q) (hCb q) (norm_nonneg _) hA
    · exact ae_of_all _ fun q=>(bessel_trace_mollify_pointwise volume f hf.continuous (q:F)).mul_const _
  have hB' : Tendsto (fun j=>∫ q:S,fderiv ℝ (fJ j) q (roundGradient φ q) ∂μ) atTop
      (𝓝 (∫ q:S,fderiv ℝ f q (roundGradient φ q) ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*max 0 D)
    · exact fun j=>((((hfJ j).continuous_fderiv (by simp)).comp continuous_subtypeVal).clm_apply
        (hGrad.comp continuous_subtypeVal)).aestronglyMeasurable
    · exact integrable_const _
    · refine fun j=>ae_of_all _ fun q=>?_
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      apply mul_le_mul _ (hDb q) (norm_nonneg _) hB
      rw [show fderiv ℝ (fJ j) q=besselTraceMollify volume (fderiv ℝ f) j q from
        bessel_trace_mollify_fderiv_eq volume f hf hF j q]
      exact greenMollifier_norm_le (fderiv ℝ f) hBb j q
    · refine ae_of_all _ fun q=>?_
      simp only [fJ,bessel_trace_mollify_fderiv_eq volume f hf hF]
      exact ((ContinuousLinearMap.apply ℝ ℝ (roundGradient φ q)).continuous.tendsto _).comp
        (bessel_trace_mollify_pointwise volume (fderiv ℝ f) (hf.continuous_fderiv (by simp)) q)
  have H:=hA'.add hB'
  have hzero:(fun j=>(∫ q:S,fJ j q*roundLaplacian φ q ∂μ)+
      (∫ q:S,fderiv ℝ (fJ j) q (roundGradient φ q) ∂μ))=fun _=>0:=by
    funext j
    exact sphereScalarIBP_smooth (hfJ j) hφ
  rw [hzero] at H
  exact (tendsto_nhds_unique tendsto_const_nhds H).symm

/-- Localizing a C¹ scalar by a fixed bump equal to one near the sphere removes
compact support as an extra assumption. -/
theorem sphereScalarIBP_C1 {f φ:F→ℝ} (hf:ContDiff ℝ 1 f) (hφ:ContDiff ℝ ∞ φ):
    (∫ q:S,f q * roundLaplacian φ q ∂sphericalProbability F)+
      (∫ q:S,fderiv ℝ f q (roundGradient φ q) ∂sphericalProbability F)=0:=by
  let β:ContDiffBump (0:F):=⟨2,3,by norm_num,by norm_num⟩
  let g (q:F):ℝ:=β q*f q
  have hg:ContDiff ℝ 1 g:=(show ContDiff ℝ 1 (β:F→ℝ) from β.contDiff).mul hf
  have hgF:HasCompactSupport g:=β.hasCompactSupport.mul_right
  have he (q:S):g=ᶠ[𝓝 (q:F)] f:=by
    have hn:‖(q:F)‖=1:=mem_sphere_zero_iff_norm.mp q.property
    filter_upwards [Metric.ball_mem_nhds (q:F) (show 0<(1/2:ℝ) by norm_num)] with x hx
    have hx':‖x‖≤β.rIn:=by
      have h:=norm_add_le (x-(q:F)) (q:F)
      rw [sub_add_cancel,hn,←dist_eq_norm] at h
      have hdist:=mem_ball.mp hx
      change ‖x‖≤2
      linarith
    change β x*f x=f x
    rw [β.one_of_mem_closedBall (by simpa [mem_closedBall,dist_zero_right] using hx'),one_mul]
  have hA : (fun q:S=>g q*roundLaplacian φ q) = fun q:S=>f q*roundLaplacian φ q := by
    funext q
    rw [(he q).self_of_nhds]
  have hB : (fun q:S=>fderiv ℝ g q (roundGradient φ q)) =
      fun q:S=>fderiv ℝ f q (roundGradient φ q) := by
    funext q
    rw [(he q).fderiv_eq]
  simpa only [hA,hB] using sphereScalarIBP_C1_compact hg hgF hφ

end YauGap.Rotation
