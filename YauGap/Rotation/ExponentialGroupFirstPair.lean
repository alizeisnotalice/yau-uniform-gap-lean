module
public import YauGap.Rotation.ExponentialTensorReceiverPair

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

variable {E E':Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
  [NormedAddCommGroup E'][NormedSpace ℝ E'][FiniteDimensional ℝ E'][MeasurableSpace E'][BorelSpace E']

/-- Bounded measured data on the true product group/source space. No
smoothness of the source field is needed for Fubini. -/
theorem groupSource_integrable_swap (μ:Measure G)[IsProbabilityMeasure μ]
    (m:Measure S)[IsFiniteMeasure m]{f:S→E}{g:S→E'}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀x,‖f x‖≤A)(hgB:∀x,‖g x‖≤A)
    {K:B×(E×E')→ℝ}(hK:Continuous K):
    Integrable (fun U:G=>∫ y:S,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂m) μ ∧
    (∫ y:S,∫ U:G,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂μ∂m)=
      ∫ U:G,∫ y:S,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂m∂μ:=by
  let T(p:G×S):B×(E×E'):=(stabilizerValue 0 p.1,(f p.2,g (rotationEvaluation p.2 p.1)))
  have hT:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst).prodMk
    ((hf.comp measurable_snd).prodMk (hg.comp continuous_rotation_eval_joint.measurable))
  have hTB(p:G×S):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 p.1,(f p.2,g (rotationEvaluation p.2 p.1)))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one p.1.1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  have hI:Integrable (fun p=>K (T p)) (μ.prod m):=
    integrable_continuous_comp_bounded hT hTB hK
  exact ⟨hI.integral_prod_left,(integral_integral_swap hI).symm⟩

theorem groupVolume_pullback_integrable (μ:Measure G)[IsProbabilityMeasure μ]
    {f:S→E}{g:S→E'}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀x,‖f x‖≤A)(hgB:∀x,‖g x‖≤A)
    {K:B×(E×E')→ℝ}(hK:Continuous K):
    Integrable (fun U:G=>∫ x:S,K (stabilizerValue 0 U,(f (rotationEvaluation x U⁻¹),g x))∂ρ) μ:=by
  let T(p:G×S):B×(E×E'):=(stabilizerValue 0 p.1,(f (rotationEvaluation p.2 p.1⁻¹),g p.2))
  have hT:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst).prodMk
    ((hf.comp measurable_rotation_pullback).prodMk (hg.comp measurable_snd))
  have hTB(p:G×S):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 p.1,(f (rotationEvaluation p.2 p.1⁻¹),g p.2))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one p.1.1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  exact (integrable_continuous_comp_bounded (m:=μ.prod ρ) hT hTB hK).integral_prod_left

/-- Group-first version of the actual surface tensor receiver pair, including
integrability of the weighted group correlation. -/
theorem smoothSurface_tensor_pair_groupFirst {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){f g:S→B}
    (hf:Measurable f)(hg:Measurable g){A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A)
    {C:ℝ}(hgC:∀x,‖covariantCoordinates (g x)‖≤C):
    Integrable (fun U:G=>D (stabilizerValue 0 U)*
      (∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂m)) μ ∧
    (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction f x)⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U)*
        (∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂m)∂μ:=by
  let K(p:B×(B×B)):ℝ:=D p.1*⟪covariantCoordinates p.2.2,
    covariantCoordinates (smoothTensorAction p.1 p.2.1)⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((covariantCoordinates_continuous.comp (continuous_snd.comp continuous_snd)).inner
      (covariantCoordinates_continuous.comp (smoothTensorAction_smooth.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
  have h:=groupSource_integrable_swap μ m hf hg hfB hgB hK
  have he(U:G)(y:S):
      ⟪covariantCoordinates (g (rotationEvaluation y U)),
        covariantCoordinates (smoothTensorAction (stabilizerValue 0 U) (f y))⟫_ℝ=
      ⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ:=by
    let e:=Unitary.linearIsometryEquiv U.1
    have heInv:Unitary.linearIsometryEquiv (U⁻¹).1=e.symm:=by
      change Unitary.linearIsometryEquiv (U.1⁻¹)=(Unitary.linearIsometryEquiv U.1)⁻¹
      rw [map_inv]
    rw [smoothTensorAction_unitary,rotateSphereTensor,inv_inv,heInv,real_inner_comm]
    have H:=covariantCoordinates_conjugate_inner e (f y) (e.symm.conjStarAlgEquiv (g (rotationEvaluation y U)))
    have hi:e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv (g (rotationEvaluation y U)))=g (rotationEvaluation y U):=by
      apply ContinuousLinearMap.ext
      intro z
      simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_symm,e.apply_symm_apply]
    rwa [hi] at H
  have hEq:(fun U:G=>∫ y:S,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂m)=
      fun U:G=>D (stabilizerValue 0 U)*(∫ y:S,⟪covariantCoordinates (f y),rotateSphereTensor U⁻¹ g y⟫_ℝ∂m):=by
    funext U
    unfold K
    simp_rw [he U,integral_const_mul]
  rw [hEq] at h
  refine ⟨h.1,?_⟩
  exact (smoothSurface_tensor_pair hw haw (μ:=μ) (ν:=ν) m hD hf hg hfB hgC).trans h.2

end YauGap.Rotation
