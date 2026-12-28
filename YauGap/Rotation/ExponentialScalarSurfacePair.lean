module
public import YauGap.Rotation.ExponentialSmoothedScalarGradient
public import YauGap.Green.Ambient
public import YauGap.Green.Identity

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem smoothVolume_scalar_surface_pair (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D)
    (hSymm:∀U:G,D (stabilizerValue 0 U⁻¹)=D (stabilizerValue 0 U))
    {u j:S→ℝ}(hu:Measurable u)(hj:Measurable j){C:ℝ}(huB:∀x,‖u x‖≤C)(hjB:∀x,‖j x‖≤C):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*(∫y:S,j y*u (rotationEvaluation y U)∂m)) μ ∧
    (∫y:S,j y*smoothVolumeReceiver μ D smoothScalarAction u y∂m)=
      ∫U:G,D (stabilizerValue 0 U)*(∫y:S,j y*u (rotationEvaluation y U)∂m)∂μ:=by
  let K(z:B×(ℝ×ℝ)):ℝ:=D z.1*(z.2.1*z.2.2)
  have hK:Continuous K:=(hD.comp continuous_fst).mul ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
  have h:=groupSource_integrable_swap μ m hj hu hjB huB hK
  have hEq:(fun U:G=>∫y:S,K (stabilizerValue 0 U,(j y,u (rotationEvaluation y U)))∂m)=
      fun U:G=>D (stabilizerValue 0 U)*(∫y:S,j y*u (rotationEvaluation y U)∂m):=by
    funext U
    dsimp only [K]
    rw [integral_const_mul]
  rw [hEq] at h
  refine ⟨h.1,?_⟩
  haveI:IsInvInvariant μ:=orthogonalStabilizer_probability_inv (0:V) μ
  calc
    _=∫y:S,∫U:G,D (stabilizerValue 0 U)*(j y*u (rotationEvaluation y U⁻¹))∂μ∂m:=by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change j y*(∫U:G,D (stabilizerValue 0 U)*u (rotationEvaluation y U⁻¹)∂μ)=_
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by ring
    _=∫y:S,∫U:G,D (stabilizerValue 0 U)*(j y*u (rotationEvaluation y U))∂μ∂m:=by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      let F(U:G):ℝ:=D (stabilizerValue 0 U)*(j y*u (rotationEvaluation y U))
      have hF:∀U:G,F U⁻¹=D (stabilizerValue 0 U)*(j y*u (rotationEvaluation y U⁻¹)):=by
        intro U
        unfold F
        rw [hSymm]
      simp_rw [←hF]
      exact integral_inv_eq_self F μ
    _=_:=h.2

theorem normalized_surface_gradient_pair {M:Set V}(hM:Hypersurface M)
    {b u L:V→ℝ}(hb:ContDiff ℝ ∞ b)(hu:ContDiff ℝ ∞ u)(hL:ContDiff ℝ ∞ L)(hΔ:YauGap.Green.IsLaplacian M b L):
    (∫x:S,⟪physicalSurfaceGradient M b x,roundGradient u x⟫_ℝ∂sphericalSurfaceMeasure M)=
      -(∫x:S,L x*u x∂sphericalSurfaceMeasure M):=by
  let F(q:V):ℝ:=⟪surfaceGradient M b q,surfaceGradient M u q⟫_ℝ
  have hF:Integrable F (surfaceMeasure M):=integrable_surfaceGradient_inner hM (hb.of_le (by simp)) (hu.of_le (by simp))
  have hLui:Integrable (fun q=>L q*u q) (surfaceMeasure M):=surface_integrable_of_continuousOn hM (hL.continuous.mul hu.continuous).continuousOn
  have hW:=YauGap.Green.green_first hM hb hL.continuous.continuousOn hΔ hu
  have hW':(∫q,F q∂surfaceMeasure M)=-(∫q,L q*u q∂surfaceMeasure M):=by
    unfold F
    rw [dirichletForm] at hW
    simpa only [mul_comm] using hW
  have hEq:(∫x:S,⟪physicalSurfaceGradient M b x,roundGradient u x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,F x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    have hJ:=physicalSurfaceGradient_tangent hM hb x
    rw [physicalSurfaceGradient,if_pos hx] at hJ
    have hJ':⟪surfaceGradient M b x,(x:V)⟫_ℝ=0:=(real_inner_comm _ _).trans hJ
    rw [physicalSurfaceGradient,if_pos hx,roundGradient,roundProjection,inner_sub_right,real_inner_smul_right,hJ',mul_zero,sub_zero]
    obtain ⟨U,X,hX,v,hv,he⟩:=hM.2.2.2.1 x hx
    unfold F
    rw [←he,←YauGap.Green.push_gradCoeffs hX hv (hb.differentiable (by simp) _)]
    let z:=YauGap.Green.gradCoeffs X b v
    change ⟪fderiv ℝ X v z,gradient u (X v)⟫_ℝ=⟪fderiv ℝ X v z,surfaceGradient M u (X v)⟫_ℝ
    calc
      _=⟪gradient u (X v),fderiv ℝ X v z⟫_ℝ:=real_inner_comm _ _
      _=fderiv ℝ (u∘X) v z:=by
        rw [inner_gradient_left,fderiv_comp v (hu.differentiable (by simp) _)
          ((hX.2.1.contDiffAt (hX.1.mem_nhds hv)).differentiableAt (by simp))]
        rfl
      _=⟪surfaceGradient M u (X v),fderiv ℝ X v z⟫_ℝ:=(inner_surfaceGradient_chartDiff hX hv (hu.differentiable (by simp) _) z).symm
      _=_:=real_inner_comm _ _
  rw [hEq,integral_sphericalSurfaceMeasure_ae hM F hF.aestronglyMeasurable,
    integral_sphericalSurfaceMeasure_ae hM _ hLui.aestronglyMeasurable,hW']
  ring

end YauGap.Rotation
