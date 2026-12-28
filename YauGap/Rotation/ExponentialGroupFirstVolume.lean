module
public import YauGap.Rotation.ExponentialGroupFirstPair

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem smoothVolume_tensor_pair_groupFirst (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){f g:S→B}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A)
    {C:ℝ}(hgC:∀x,‖covariantCoordinates (g x)‖≤C):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*
      (∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂ρ)) μ ∧
    (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction f x)⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U)*
        (∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂ρ)∂μ:=by
  let K(p:B×(B×B)):ℝ:=D p.1*⟪covariantCoordinates p.2.2,
    covariantCoordinates (smoothTensorAction p.1 p.2.1)⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((covariantCoordinates_continuous.comp (continuous_snd.comp continuous_snd)).inner
      (covariantCoordinates_continuous.comp (smoothTensorAction_smooth.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
  have hI:=groupVolume_pullback_integrable μ hf hg hfB hgB hK
  have he(U:G):(∫ x:S,⟪covariantCoordinates (g x),rotateSphereTensor U f x⟫_ℝ∂ρ)=
    ∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂ρ:=by
    rw [rotationTensor_pair_fixed U g f hg hf]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>real_inner_comm _ _
  have hEq:(fun U:G=>∫ x:S,K (stabilizerValue 0 U,(f (rotationEvaluation x U⁻¹),g x))∂ρ)=
      fun U:G=>D (stabilizerValue 0 U)*(∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂ρ):=by
    funext U
    dsimp only [K]
    rw [integral_const_mul,←he U]
    congr 1
  rw [hEq] at hI
  refine ⟨hI,?_⟩
  rw [smoothVolume_tensor_pair μ hD hf hg hfB hgC]
  simp_rw [he]

theorem smoothVolume_vector_pair_groupFirst (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){f g:S→V}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*
      (∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂ρ)) μ ∧
    (∫ x:S,⟪g x,smoothVolumeReceiver μ D smoothVectorAction f x⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U)*
        (∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂ρ)∂μ:=by
  let K(p:B×(V×V)):ℝ:=D p.1*⟪p.2.2,smoothVectorAction p.1 p.2.1⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((continuous_snd.comp continuous_snd).inner
      (smoothVectorAction_smooth.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have hI:=groupVolume_pullback_integrable μ hf hg hfB hgB hK
  have he(U:G):(∫ x:S,⟪g x,rotateSphereVector U f x⟫_ℝ∂ρ)=
    ∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂ρ:=by
    rw [rotationVector_pair_fixed U g f hg hf]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>real_inner_comm _ _
  have hEq:(fun U:G=>∫ x:S,K (stabilizerValue 0 U,(f (rotationEvaluation x U⁻¹),g x))∂ρ)=
      fun U:G=>D (stabilizerValue 0 U)*(∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂ρ):=by
    funext U
    dsimp only [K]
    rw [integral_const_mul,←he U]
    rfl
  rw [hEq] at hI
  refine ⟨hI,?_⟩
  rw [smoothVolume_inner_pair μ hD smoothVectorAction_smooth.continuous hf hg hfB hgB]
  exact integral_congr_ae (ae_of_all _ fun U=>congrArg (fun z=>D (stabilizerValue 0 U)*z) (he U))

theorem smoothSurface_vector_pair_groupFirst {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){f g:S→V}
    (hf:Measurable f)(hg:Measurable g){A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*
      (∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂m)) μ ∧
    (∫ x:S,⟪g x,smoothSurfaceReceiver ν w m D smoothVectorAction f x⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U)*
        (∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂m)∂μ:=by
  let K(p:B×(V×V)):ℝ:=D p.1*⟪p.2.2,smoothVectorAction p.1 p.2.1⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((continuous_snd.comp continuous_snd).inner
      (smoothVectorAction_smooth.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have h:=groupSource_integrable_swap μ m hf hg hfB hgB hK
  have he(U:G)(y:S):⟪g (rotationEvaluation y U),smoothVectorAction (stabilizerValue 0 U) (f y)⟫_ℝ=
      ⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ:=by
    let e:=Unitary.linearIsometryEquiv U.1
    rw [rotateSphereVector,inv_inv]
    change ⟪g (rotationEvaluation y U),e (f y)⟫_ℝ=⟪f y,e.symm (g (rotationEvaluation y U))⟫_ℝ
    rw [←e.inner_map_map (f y) (e.symm (g (rotationEvaluation y U))),e.apply_symm_apply]
    exact real_inner_comm _ _
  have hEq:(fun U:G=>∫ y:S,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂m)=
      fun U:G=>D (stabilizerValue 0 U)*(∫ y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂m):=by
    funext U
    unfold K
    simp_rw [he U,integral_const_mul]
  rw [hEq] at h
  exact ⟨h.1,(smoothSurface_inner_pair hw haw (μ:=μ) (ν:=ν) m hD
    smoothVectorAction_smooth.continuous hf hg hfB hgB).trans h.2⟩

end YauGap.Rotation
