module
public import YauGap.Rotation.ExponentialSmoothPairing
public import YauGap.Rotation.ExponentialAngularAlgebra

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
local notation "H" => CovariantTensor n

/-- The actual ambient HS coordinate map, explicitly linear and continuous. -/
def covariantCoordinatesCLM : B→L[ℝ] H where
  toLinearMap:=
    { toFun:=covariantCoordinates
      map_add':=by
        intro A T
        unfold covariantCoordinates
        rw [←WithLp.toLp_add]
        apply congrArg (WithLp.toLp 2)
        funext ij
        exact inner_add_right _ _ _
      map_smul':=by
        intro r A
        unfold covariantCoordinates
        rw [←WithLp.toLp_smul]
        apply congrArg (WithLp.toLp 2)
        funext ij
        exact real_inner_smul_right _ _ _ }
  cont:=covariantCoordinates_continuous

theorem covariantCoordinatesCLM_apply (A:B):
    covariantCoordinatesCLM A=covariantCoordinates A:=rfl

theorem covariantCoordinatesCLM_smooth:
    ContDiff ℝ ∞ (covariantCoordinatesCLM (n:=n)):=
  ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=B) (F:=H) (n:=∞) _

/-- The physical tensor pairing after actual singular-measure smoothing. -/
theorem smoothSurface_tensor_pair {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){f g:S→B}
    (hf:Measurable f)(hg:Measurable g){A:ℝ}(hfB:∀y,‖f y‖≤A)
    {C:ℝ}(hgB:∀x,‖covariantCoordinates (g x)‖≤C):
    (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction f x)⟫_ℝ∂ρ)=
      ∫ y:S,(∫ U:G,D (stabilizerValue 0 U) *
        ⟪covariantCoordinates (g (rotationEvaluation y U)),
          covariantCoordinates (smoothTensorAction (stabilizerValue 0 U) (f y))⟫_ℝ∂μ)∂m:=by
  let Q(A T:B):H:=covariantCoordinates (smoothTensorAction A T)
  have hQ:Continuous (Function.uncurry Q):=covariantCoordinates_continuous.comp smoothTensorAction_smooth.continuous
  have Hpair:=smoothSurface_inner_pair hw haw (μ:=μ) (ν:=ν) m hD hQ hf
    (covariantCoordinates_continuous.measurable.comp hg) (A:=max A C)
    (fun y=>(hfB y).trans (le_max_left _ _)) (fun x=>(hgB x).trans (le_max_right _ _))
  refine Eq.trans ?_ Hpair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let R(p:S×orthogonalStabilizer (a:V)):G:=gaugeRotation a w p.1 x p.2
  let T(p:S×orthogonalStabilizer (a:V)):B×B:=(stabilizerValue 0 (R p),f p.1)
  have hR:Measurable R:=(gaugeRotation_measurable a w).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hTm:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR).prodMk (hf.comp measurable_fst)
  have hTb(p:S×orthogonalStabilizer (a:V)):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 (R p),f p.1)‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one (R p).1.property).trans (le_max_left _ _))
      ((hfB _).trans (le_max_right _ _))
  let L(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
  have hI:Integrable (fun p=>L (T p)) (m.prod ν):=integrable_continuous_comp_bounded hTm hTb hL
  have hE:covariantCoordinates (∫ p,L (T p)∂m.prod ν)=
      ∫ p,D (stabilizerValue 0 (R p)) • Q (stabilizerValue 0 (R p)) (f p.1) ∂m.prod ν:=by
    change covariantCoordinatesCLM (∫ p,L (T p)∂m.prod ν)=_
    rw [←covariantCoordinatesCLM.integral_comp_comm hI]
    apply integral_congr_ae
    exact ae_of_all _ fun p=>by
      change covariantCoordinatesCLM (D (stabilizerValue 0 (R p)) • smoothTensorAction (stabilizerValue 0 (R p)) (f p.1))=_
      rw [map_smul]
      rfl
  change ⟪covariantCoordinates (g x),covariantCoordinates (∫ p,L (T p)∂m.prod ν)⟫_ℝ=_
  rw [hE]
  rfl

theorem smoothVolume_tensor_pair (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){f g:S→B}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀y,‖f y‖≤A){C:ℝ}(hgB:∀x,‖covariantCoordinates (g x)‖≤C):
    (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction f x)⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U) *(∫ x:S,⟪covariantCoordinates (g x),rotateSphereTensor U f x⟫_ℝ∂ρ)∂μ:=by
  let Q(A T:B):H:=covariantCoordinates (smoothTensorAction A T)
  have hQ:Continuous (Function.uncurry Q):=covariantCoordinates_continuous.comp smoothTensorAction_smooth.continuous
  have Hpair:=smoothVolume_inner_pair μ hD hQ hf (covariantCoordinates_continuous.measurable.comp hg)
    (A:=max A C) (fun y=>(hfB y).trans (le_max_left _ _)) (fun x=>(hgB x).trans (le_max_right _ _))
  refine Eq.trans ?_ (Eq.trans Hpair ?_)
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    let T(U:G):B×B:=(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))
    have hTm:Measurable T:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
      (hf.comp ((measurable_rotationEvaluation x).comp measurable_inv))
    have hTb(U:G):‖T U‖≤max 1 A:=by
      change ‖(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))‖≤_
      rw [Prod.norm_def]
      exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _))
        ((hfB _).trans (le_max_right _ _))
    let L(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
    have hL:Continuous L:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
    have hI:Integrable (fun p=>L (T p)) μ:=integrable_continuous_comp_bounded hTm hTb hL
    have hE:covariantCoordinates (∫ p,L (T p)∂μ)=
        ∫ U,D (stabilizerValue 0 U) • Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹)) ∂μ:=by
      change covariantCoordinatesCLM (∫ p,L (T p)∂μ)=_
      rw [←covariantCoordinatesCLM.integral_comp_comm hI]
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by
        change covariantCoordinatesCLM (D (stabilizerValue 0 U) • smoothTensorAction (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹)))=_
        rw [map_smul]
        rfl
    change ⟪covariantCoordinates (g x),covariantCoordinates (∫ p,L (T p)∂μ)⟫_ℝ=_
    rw [hE]
    rfl
  · apply integral_congr_ae
    apply ae_of_all
    intro U
    congr 1

end YauGap.Rotation
