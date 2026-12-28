module

public import YauGap.Sampling.LocalRadialStationarity
public import YauGap.Rotation.ExponentialGreenScalarC1

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem wedge_surfaceTangent_norm_le {M:Set V} (hM:Hypersurface M) {y:V}
    (hy:y∈M) (b:V) : ‖surfaceTangent M y b‖≤‖b‖ := by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hX hu]
  unfold tangent
  exact Submodule.norm_starProjection_apply_le _ _

theorem wedge_surfaceGradient_pair {M:Set V} (hM:Hypersurface M) {y:V}
    (hy:y∈M) (b:V) (g:V→ℝ) :
    ⟪surfaceGradient M g y,b⟫_ℝ=fderiv ℝ g y (surfaceTangent M y b) := by
  unfold surfaceGradient
  calc
    _=⟪b,surfaceTangent M y (gradient g y)⟫_ℝ:=real_inner_comm _ _
    _=⟪surfaceTangent M y b,surfaceTangent M y (gradient g y)⟫_ℝ:=
      (local_surfaceTangent_pair hM hy _ _).symm
    _=⟪surfaceTangent M y (gradient g y),surfaceTangent M y b⟫_ℝ:=real_inner_comm _ _
    _=⟪gradient g y,surfaceTangent M y b⟫_ℝ:=local_surfaceTangent_pair hM hy _ _
    _=_:=inner_gradient_left

theorem wedge_green_linear_smooth {M:Set V} (hM:Hypersurface M) (b:V)
    {g:V→ℝ} (hg:ContDiff ℝ ∞ g) :
    (∫ y,fderiv ℝ g y (surfaceTangent M y b) ∂surfaceMeasure M)=
      (n:ℝ)*∫ y,g y*⟪b,y⟫_ℝ ∂surfaceMeasure M := by
  have hh:=Green.green_first hM (show ContDiff ℝ ∞ (fun y:V=>⟪b,y⟫_ℝ) from (innerSL ℝ b).contDiff)
    (continuous_const.mul (innerSL ℝ b).continuous).continuousOn
    (isLaplacian_local_linear hM b) hg
  unfold dirichletForm at hh
  have he:(∫ y,⟪surfaceGradient M (fun z=>⟪b,z⟫_ℝ) y,surfaceGradient M g y⟫_ℝ ∂surfaceMeasure M)=
      ∫ y,fderiv ℝ g y (surfaceTangent M y b) ∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [local_surfaceGradient_linear]
    exact (local_surfaceTangent_pair hM hy _ _).trans
      ((real_inner_comm _ _).trans (wedge_surfaceGradient_pair hM hy b g))
  rw [he] at hh
  have he' : (fun y:V=>g y*(-(n:ℝ)*⟪b,y⟫_ℝ))=(fun y=>-(n:ℝ)*(g y*⟪b,y⟫_ℝ)):=by
    funext y; ring
  change _=-(∫ y,g y*(-(n:ℝ)*⟪b,y⟫_ℝ) ∂surfaceMeasure M) at hh
  rw [he',integral_const_mul,neg_mul,neg_neg] at hh
  exact hh

private theorem wedge_compactSupport_bound {F:Type*} [NormedAddCommGroup F]
    {g:V→F} (hg:Continuous g) (hS:HasCompactSupport g) :
    ∃ C:ℝ,0≤C ∧ ∀ x,‖g x‖≤C := by
  obtain ⟨A,hA⟩:=(hS.isCompact.image hg.norm).bddAbove
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro x
  by_cases hx:x∈tsupport g
  · exact (hA ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · have hz:g x=0:=notMem_support.mp (fun h=>hx (subset_tsupport _ h))
    simp [hz]

/-- Actual C¹ Green pairing with a linear coordinate on the compact minimal
surface; smooth mollification is only an approximation of the test. -/
theorem wedge_green_linear_C1_compact {M:Set V} (hM:Hypersurface M) (b:V)
    {g:V→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g) :
    (∫ y,fderiv ℝ g y (surfaceTangent M y b) ∂surfaceMeasure M)=
      (n:ℝ)*∫ y,g y*⟪b,y⟫_ℝ ∂surfaceMeasure M := by
  let μ:=surfaceMeasure M
  letI : IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let gJ (j:ℕ):V→ℝ:=besselTraceMollify volume g j
  have hgJ (j:ℕ):ContDiff ℝ ∞ (gJ j):=bessel_trace_mollify_smooth volume g hg.continuous j
  have ha : ∀ᵐ y ∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  obtain ⟨A,hA,hAb⟩:=wedge_compactSupport_bound hg.continuous hS
  obtain ⟨B,hB,hBb⟩:=wedge_compactSupport_bound (hg.continuous_fderiv (by simp)) (hS.fderiv ℝ)
  have hmeas (j:ℕ):AEStronglyMeasurable (fun y=>fderiv ℝ (gJ j) y (surfaceTangent M y b)) μ := by
    have hC : ContinuousOn (surfaceTangent M · b) M := by
      simp_rw [←local_surfaceGradient_linear M b]
      exact continuousOn_surfaceGradient hM.2.2.2.1 (innerSL ℝ b).contDiff
    exact (((hgJ j).continuous_fderiv (by simp)).continuousOn.clm_apply hC).aestronglyMeasurable hM.1.measurableSet
  have hL:Tendsto (fun j=>∫ y,fderiv ℝ (gJ j) y (surfaceTangent M y b) ∂μ) atTop
      (𝓝 (∫ y,fderiv ℝ g y (surfaceTangent M y b) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*‖b‖)
    · exact hmeas
    · exact integrable_const _
    · intro j
      filter_upwards [ha] with y hy
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (wedge_surfaceTangent_norm_le hM hy b)
        (norm_nonneg _) hB)
      rw [show fderiv ℝ (gJ j) y=besselTraceMollify volume (fderiv ℝ g) j y from
        bessel_trace_mollify_fderiv_eq volume g hg hS j y]
      exact greenMollifier_norm_le _ hBb j y
    · exact ae_of_all μ fun y=>by
        simp only [gJ,bessel_trace_mollify_fderiv_eq volume g hg hS]
        exact ((ContinuousLinearMap.apply ℝ ℝ (surfaceTangent M y b)).continuous.tendsto _).comp
          (bessel_trace_mollify_pointwise volume (fderiv ℝ g) (hg.continuous_fderiv (by simp)) y)
  have hR:Tendsto (fun j=>∫ y,gJ j y*⟪b,y⟫_ℝ ∂μ) atTop
      (𝓝 (∫ y,g y*⟪b,y⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>A*‖b‖)
    · exact fun j=>((hgJ j).continuous.mul (innerSL ℝ b).continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [ha] with y hy
      rw [norm_mul]
      refine mul_le_mul (greenMollifier_norm_le _ hAb j y) ?_ (norm_nonneg _) hA
      exact (norm_inner_le_norm _ _).trans (by rw [hM.2.2.1 y hy,mul_one])
    · exact ae_of_all μ fun y=>(bessel_trace_mollify_pointwise volume g hg.continuous y).mul_const _
  have hEq : (fun j=>∫ y,fderiv ℝ (gJ j) y (surfaceTangent M y b) ∂μ)=
      fun j=>(n:ℝ)*∫ y,gJ j y*⟪b,y⟫_ℝ ∂μ := funext fun j=>wedge_green_linear_smooth hM b (hgJ j)
  rw [hEq] at hL
  exact tendsto_nhds_unique hL (hR.const_mul _)

end YauGap.Rotation
