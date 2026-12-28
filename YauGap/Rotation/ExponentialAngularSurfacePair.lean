module
public import YauGap.Rotation.ExponentialAngularLimit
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

theorem surface_tensor_pair_double {a:S}{w:V}
    (m m':Measure S)[IsFiniteMeasure m][IsFiniteMeasure m']
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    {D:B→ℝ}(hD:Continuous D){f g:S→B}(hf:Measurable f)(hg:Measurable g)
    {C:ℝ}(hfB:∀x,‖f x‖≤C)(hgB:∀x,‖g x‖≤C):
    (∫x:S,⟪covariantCoordinates (g x),covariantCoordinates
       (smoothSurfaceReceiver ν w m D smoothTensorAction f x)⟫_ℝ∂m')=
      ∫p:AngularPairDomain a,D (stabilizerValue 0 (gaugeRotation a w p.1.1 p.1.2 p.2)) *
       ⟪covariantCoordinates (g p.1.2),covariantCoordinates
          (smoothTensorAction (stabilizerValue 0 (gaugeRotation a w p.1.1 p.1.2 p.2)) (f p.1.1))⟫_ℝ∂(m.prod m').prod ν:=by
  let H:=orthogonalStabilizer (a:V)
  let R(p:AngularPairDomain a):G:=gaugeRotation a w p.1.1 p.1.2 p.2
  let F(p:AngularPairDomain a):B×(B×B):=(stabilizerValue 0 (R p),(f p.1.1,g p.1.2))
  let K(p:B×(B×B)):ℝ:=D p.1*⟪covariantCoordinates p.2.2,covariantCoordinates (smoothTensorAction p.1 p.2.1)⟫_ℝ
  let L(p:AngularPairDomain a):ℝ:=K (F p)
  have hF:Measurable F:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp (gaugeRotation_measurable a w)).prodMk
    ((hf.comp (measurable_fst.comp measurable_fst)).prodMk (hg.comp (measurable_snd.comp measurable_fst)))
  have hFB(p:AngularPairDomain a):‖F p‖≤max 1 C:=by
    change ‖(stabilizerValue 0 (R p),(f p.1.1,g p.1.2))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one (R p).1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((covariantCoordinates_continuous.comp (continuous_snd.comp continuous_snd)).inner
      (covariantCoordinates_continuous.comp (smoothTensorAction_smooth.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
  have hI:Integrable L ((m.prod m').prod ν):=integrable_continuous_comp_bounded hF hFB hK
  have hJ:Integrable (fun q:S×S=>∫U:H,L (q,U)∂ν) (m.prod m'):=hI.integral_prod_left
  have hSlice(x:S):Integrable (fun p:S×H=>L ((p.1,x),p.2)) (m.prod ν):=
    integrable_continuous_comp_bounded (hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
      (fun p=>hFB ((p.1,x),p.2)) hK
  have hPoint(x:S):⟪covariantCoordinates (g x),covariantCoordinates
      (smoothSurfaceReceiver ν w m D smoothTensorAction f x)⟫_ℝ=
      ∫p:S×H,L ((p.1,x),p.2)∂m.prod ν:=by
    let F₀(p:S×H):B×B:=(stabilizerValue 0 (R ((p.1,x),p.2)),f p.1)
    let K₀(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
    have hR₀:Measurable (fun p:S×H=>R ((p.1,x),p.2)):=
      (gaugeRotation_measurable a w).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hF₀:Measurable F₀:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR₀).prodMk (hf.comp measurable_fst)
    have hF₀B(p:S×H):‖F₀ p‖≤max 1 C:=by
      change ‖(stabilizerValue 0 (R ((p.1,x),p.2)),f p.1)‖≤_
      rw [Prod.norm_def]
      exact max_le ((norm_unitary_le_one (R ((p.1,x),p.2)).1.property).trans (le_max_left _ _))
        ((hfB _).trans (le_max_right _ _))
    have hK₀:Continuous K₀:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
    have hI₀:Integrable (fun p=>K₀ (F₀ p)) (m.prod ν):=integrable_continuous_comp_bounded hF₀ hF₀B hK₀
    change ⟪covariantCoordinates (g x),covariantCoordinatesCLM (∫p,K₀ (F₀ p)∂m.prod ν)⟫_ℝ=_
    rw [←covariantCoordinatesCLM.integral_comp_comm hI₀]
    have hI₁:Integrable (fun p=>covariantCoordinatesCLM (K₀ (F₀ p))) (m.prod ν):=covariantCoordinatesCLM.integrable_comp hI₀
    rw [←integral_inner hI₁]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    change ⟪covariantCoordinates (g x),covariantCoordinatesCLM (D (stabilizerValue 0 (R ((p.1,x),p.2))) •
      smoothTensorAction (stabilizerValue 0 (R ((p.1,x),p.2))) (f p.1))⟫_ℝ=_
    rw [map_smul,real_inner_smul_right]
    rfl
  change (∫x:S,⟪covariantCoordinates (g x),covariantCoordinates
      (smoothSurfaceReceiver ν w m D smoothTensorAction f x)⟫_ℝ∂m')=∫p,L p∂(m.prod m').prod ν
  simp_rw [hPoint]
  calc
    _=∫x:S,∫y:S,∫U:H,L ((y,x),U)∂ν∂m∂m':=integral_congr_ae (ae_of_all _ fun x=>integral_prod _ (hSlice x))
    _=∫y:S,∫x:S,∫U:H,L ((y,x),U)∂ν∂m'∂m:=(integral_integral_swap hJ).symm
    _=∫q:S×S,∫U:H,L (q,U)∂ν∂m.prod m':=(integral_prod _ hJ).symm
    _=_:=(integral_prod _ hI).symm

end YauGap.Rotation
