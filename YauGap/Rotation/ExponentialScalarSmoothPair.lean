module
public import YauGap.Rotation.ExponentialPoissonScalarGradient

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
local notation "vol" => YauGap.Harmonic.sphereVolume n

def smoothScalarAction (_:B)(s:ℝ):ℝ:=s

theorem smoothScalarAction_smooth:ContDiff ℝ ∞ (Function.uncurry (smoothScalarAction (n:=n))):=contDiff_snd

theorem smoothVolumeScalar_ext_global (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D){u:S→ℝ}(hu:Measurable u){C:ℝ}(huB:∀x,‖u x‖≤C):
    ∃ U:V→ℝ,ContDiff ℝ ∞ U∧∀x:S,U x=smoothVolumeReceiver μ D smoothScalarAction u x:=
  smoothVolumeReceiver_ext_global μ hD smoothScalarAction_smooth hu huB

theorem normalized_scalar_stokes {U:V→ℝ}(hU:ContDiff ℝ ∞ U)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
    (∫x:S,U x*sphereDivergence (radialTangentField Y) x∂ρ)+
      ∫x:S,⟪roundGradient U x,Y x⟫_ℝ∂ρ=0:=by
  let R:=radialTangentField Y
  have hR(q:V)(hq:q≠0):ContDiffAt ℝ ∞ R q:=contDiffAt_radialTangentField hq hY.contDiffAt
  have hI₁:Integrable (fun q=>U q*sphereDivergence R q) vol:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun q hq=>hU.continuous.continuousAt.mul
      (continuousAt_sphereDivergence_of_contDiffAt ((hR q (by intro h; have h1:=mem_sphere_zero_iff_norm.mp hq; simp [h] at h1)).of_le (by simp)))
  have hI₂:Integrable (fun q=>⟪roundGradient U q,R q⟫_ℝ) vol:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun q hq=>
      (contDiffAt_sphereProjectedGradient_of_contDiffAt hU.contDiffAt).continuousAt.inner
        ((hR q (by intro h; have h1:=mem_sphere_zero_iff_norm.mp hq; simp [h] at h1)).continuousAt)
  have hW:=integrationByParts_roundField hR (fun q _=>inner_radialTangentField_position Y q) hU
  rw [←sphereVolume_eq_hausdorff_restrict] at hW
  have hEq:(∫x:S,⟪roundGradient U x,Y x⟫_ℝ∂ρ)=∫x:S,⟪roundGradient U x,R x⟫_ℝ∂ρ:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ⟪roundGradient U x,Y x⟫_ℝ=⟪roundGradient U x,R x⟫_ℝ
      rw [show R x=Y x from radialTangentField_of_tangent_on_sphere (mem_sphere_zero_iff_norm.mp x.property)
        (hYt x (mem_sphere_zero_iff_norm.mp x.property))]
  rw [hEq,integral_sphericalProbability_ambient_ae _ hI₁.aestronglyMeasurable,integral_sphericalProbability_ambient_ae _ hI₂.aestronglyMeasurable,hW]
  ring

theorem sphereDivergence_radial_rotate (e:V≃ₗᵢ[ℝ]V){Y:V→V}(hY:ContDiff ℝ ∞ Y){q:V}(hq:‖q‖=1):
    sphereDivergence (radialTangentField (rotateVector e Y)) (e q)=
      sphereDivergence (radialTangentField Y) q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  rw [sphereDivergence_radial_eq_traceCovariant,sphereDivergence_radial_eq_traceCovariant]
  have h:=covariantDerivative_rotate e hY (show e q≠0 from fun he=>hq0 (e.injective (he.trans e.map_zero.symm)))
  rw [h,rotateTensor,e.symm_apply_apply]
  exact poissonTensor_trace_conjugate e _

/-- Scalar-volume pairing written in actual Haar group coordinates first,
with source tests evaluated at the forward rotation. -/
theorem smoothVolume_scalar_pair_groupFirst (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){u j:S→ℝ}(hu:Measurable u)(hj:Measurable j){C:ℝ}
    (huB:∀x,‖u x‖≤C)(hjB:∀x,‖j x‖≤C):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*(∫y:S,u y*j (rotationEvaluation y U)∂ρ)) μ ∧
    (∫x:S,j x*smoothVolumeReceiver μ D smoothScalarAction u x∂ρ)=
      ∫U:G,D (stabilizerValue 0 U)*(∫y:S,u y*j (rotationEvaluation y U)∂ρ)∂μ:=by
  let K(z:B×(ℝ×ℝ)):ℝ:=D z.1*(z.2.1*z.2.2)
  have hK:Continuous K:=(hD.comp continuous_fst).mul ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
  have h:=groupSource_integrable_swap μ ρ hu hj huB hjB hK
  have hEq:(fun U:G=>∫y:S,K (stabilizerValue 0 U,(u y,j (rotationEvaluation y U)))∂ρ)=
      fun U:G=>D (stabilizerValue 0 U)*(∫y:S,u y*j (rotationEvaluation y U)∂ρ):=by
    funext U
    dsimp only [K]
    rw [integral_const_mul]
  rw [hEq] at h
  refine ⟨h.1,?_⟩
  have hPair:=smoothVolume_inner_pair μ hD smoothScalarAction_smooth.continuous hu hj huB hjB
  simp only [Real.inner_apply,smoothScalarAction] at hPair
  rw [hPair]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  change D (stabilizerValue 0 U)*(∫x:S,j x*u (rotationEvaluation x U⁻¹)∂ρ)=
      D (stabilizerValue 0 U)*(∫y:S,u y*j (rotationEvaluation y U)∂ρ)
  congr 1
  let F(x:S):ℝ:=u (rotationEvaluation x U⁻¹)*j x
  have hF:Measurable F:=(hu.comp (measurePreserving_rotationProbability U⁻¹).measurable).mul hj
  have hMap:=measurePreserving_rotationProbability U
  have hC:(∫x:S,F x∂ρ)=∫y:S,F (rotationEvaluation y U)∂ρ:=by
    have H:=integral_map (μ:=ρ) hMap.measurable.aemeasurable hF.aestronglyMeasurable
    rw [hMap.map_eq] at H
    exact H
  calc
    _=∫x:S,F x∂ρ:=by apply integral_congr_ae; exact ae_of_all _ fun x=>by simp [F,mul_comm]
    _=∫y:S,F (rotationEvaluation y U)∂ρ:=hC
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by change u (rotationEvaluation (rotationEvaluation y U) U⁻¹)*j (rotationEvaluation y U)=_;rw [rotationEvaluation_inv]

end YauGap.Rotation
