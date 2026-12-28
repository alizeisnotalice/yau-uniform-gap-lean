module
public import YauGap.Rotation.ExponentialGroupFirstVolume
public import YauGap.Rotation.ExponentialBallInversion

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

theorem smoothSurface_vector_adjoint {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D)
    (hSymm:∀U:G,D (stabilizerValue 0 U⁻¹)=D (stabilizerValue 0 U))
    {f g:S→V}(hf:Measurable f)(hg:Measurable g){C:ℝ}
    (hfB:∀x,‖f x‖≤C)(hgB:∀x,‖g x‖≤C):
    (∫x:S,⟪g x,smoothSurfaceReceiver ν w m D smoothVectorAction f x⟫_ℝ∂ρ)=
      ∫y:S,⟪f y,smoothVolumeReceiver μ D smoothVectorAction g y⟫_ℝ∂m:=by
  rw [(smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m hD hf hg hfB hgB).2]
  let F(U:G):ℝ:=D (stabilizerValue 0 U)*(∫y:S,⟪f y,rotateSphereVector U⁻¹ g y⟫_ℝ∂m)
  haveI:IsInvInvariant μ:=orthogonalStabilizer_probability_inv (0:V) μ
  change (∫U,F U∂μ)=_
  rw [←integral_inv_eq_self F μ]
  have hInv(U:G):F U⁻¹=D (stabilizerValue 0 U)*(∫y:S,⟪f y,rotateSphereVector U g y⟫_ℝ∂m):=by
    unfold F
    rw [hSymm,inv_inv]
  simp_rw [hInv]
  let K(p:B×(V×V)):ℝ:=D p.1*⟪p.2.1,smoothVectorAction p.1 p.2.2⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((continuous_fst.comp continuous_snd).inner
      (smoothVectorAction_smooth.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  let L(p:G×S):B×(V×V):=(stabilizerValue 0 p.1,(f p.2,g (rotationEvaluation p.2 p.1⁻¹)))
  have hL:Measurable L:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst).prodMk
    ((hf.comp measurable_snd).prodMk (hg.comp measurable_rotation_pullback))
  have hLB(p:G×S):‖L p‖≤max 1 C:=by
    change ‖(stabilizerValue 0 p.1,(f p.2,g (rotationEvaluation p.2 p.1⁻¹)))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one p.1.1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  have hI:Integrable (fun p=>K (L p)) (μ.prod m):=integrable_continuous_comp_bounded hL hLB hK
  calc
    _=∫U:G,∫y:S,K (L (U,y))∂m∂μ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by
        change D (stabilizerValue 0 U)*(∫y:S,⟪f y,rotateSphereVector U g y⟫_ℝ∂m)=
          ∫y:S,D (stabilizerValue 0 U)*⟪f y,rotateSphereVector U g y⟫_ℝ∂m
        rw [integral_const_mul]
    _=∫y:S,∫U:G,K (L (U,y))∂μ∂m:=integral_integral_swap hI
    _=_:=by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      let T(U:G):B×V:=(stabilizerValue 0 U,g (rotationEvaluation y U⁻¹))
      let R(p:B×V):V:=D p.1 • smoothVectorAction p.1 p.2
      have hT:Measurable T:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
        (hg.comp ((measurable_rotationEvaluation y).comp measurable_inv))
      have hTB(U:G):‖T U‖≤max 1 C:=by
        change ‖(stabilizerValue 0 U,g (rotationEvaluation y U⁻¹))‖≤_
        rw [Prod.norm_def]
        exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _)) ((hgB _).trans (le_max_right _ _))
      have hR:Continuous R:=(hD.comp continuous_fst).smul smoothVectorAction_smooth.continuous
      have hI₀:Integrable (fun U=>R (T U)) μ:=integrable_continuous_comp_bounded hT hTB hR
      change (∫U:G,K (L (U,y))∂μ)=⟪f y,∫U,R (T U)∂μ⟫_ℝ
      rw [←integral_inner hI₀]
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by
        change D (stabilizerValue 0 U)*⟪f y,smoothVectorAction (stabilizerValue 0 U) (g (rotationEvaluation y U⁻¹))⟫_ℝ=_
        change _=⟪f y,D (stabilizerValue 0 U) • smoothVectorAction (stabilizerValue 0 U) (g (rotationEvaluation y U⁻¹))⟫_ℝ
        rw [real_inner_smul_right]

end YauGap.Rotation
