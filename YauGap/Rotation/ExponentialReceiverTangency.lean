module
public import YauGap.Rotation.ExponentialTensorReceiverPair
public import YauGap.Rotation.ExponentialGaugeMeasure

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem vectorIntegral_tangent {α:Type*}[MeasurableSpace α]{m:Measure α}{F:α→V}
    (hF:Integrable F m)(x:V)(hT:∀ᵐ a∂m,⟪x,F a⟫_ℝ=0):
    ⟪x,∫ a,F a∂m⟫_ℝ=0:=by
  rw [←integral_inner hF,integral_congr_ae hT,integral_zero]

theorem tensorIntegral_tangent {α:Type*}[MeasurableSpace α]{m:Measure α}{T:α→B}
    (hT:Integrable T m)(x:V)
    (hRad:∀ᵐ a∂m,T a x=0)(hTan:∀u:V,∀ᵐ a∂m,⟪x,T a u⟫_ℝ=0):
    (∫ a,T a∂m) x=0 ∧ ∀u:V,⟪x,(∫ a,T a∂m) u⟫_ℝ=0:=by
  refine ⟨?_,?_⟩
  · rw [ContinuousLinearMap.integral_apply hT,integral_congr_ae hRad,integral_zero]
  · intro u
    rw [ContinuousLinearMap.integral_apply hT]
    exact vectorIntegral_tangent (hT.apply_continuousLinearMap _) x (hTan u)

theorem smoothTensorAction_sends_tangent (U:G) (y x:S)
    (hU:rotationEvaluation y U=x)(T:B)
    (hRad:T (y:V)=0)(hTan:∀u:V,⟪(y:V),T u⟫_ℝ=0):
    smoothTensorAction (stabilizerValue 0 U) T (x:V)=0 ∧
      ∀u:V,⟪(x:V),smoothTensorAction (stabilizerValue 0 U) T u⟫_ℝ=0:=by
  let e:=Unitary.linearIsometryEquiv U.1
  have he:e (y:V)=(x:V):=congrArg Subtype.val hU
  rw [smoothTensorAction_unitary]
  constructor
  · change e (T (e.symm (x:V)))=0
    rw [←he,e.symm_apply_apply,hRad,map_zero]
  · intro u
    change ⟪(x:V),e (T (e.symm u))⟫_ℝ=0
    rw [←he,e.inner_map_map,hTan]

theorem smoothVectorAction_sends_tangent (U:G)(y x:S)(hU:rotationEvaluation y U=x)
    (z:V)(hTan:⟪(y:V),z⟫_ℝ=0):
    ⟪(x:V),smoothVectorAction (stabilizerValue 0 U) z⟫_ℝ=0:=by
  let e:=Unitary.linearIsometryEquiv U.1
  have he:e (y:V)=(x:V):=congrArg Subtype.val hU
  change ⟪(x:V),e z⟫_ℝ=0
  rw [←he,e.inner_map_map,hTan]

theorem smoothVolumeTensor_tangent (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){T:S→B}(hT:Measurable T){A:ℝ}(hB:∀x,‖T x‖≤A)
    (hRad:∀x:S,T x (x:V)=0)(hTan:∀x:S,∀u:V,⟪(x:V),T x u⟫_ℝ=0)(x:S):
    smoothVolumeReceiver μ D smoothTensorAction T x (x:V)=0 ∧
      ∀u:V,⟪(x:V),smoothVolumeReceiver μ D smoothTensorAction T x u⟫_ℝ=0:=by
  let L(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
  let F(U:G):B×B:=(stabilizerValue 0 U,T (rotationEvaluation x U⁻¹))
  have hF:Measurable F:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
    (hT.comp ((measurable_rotationEvaluation x).comp measurable_inv))
  have hFB(U:G):‖F U‖≤max 1 A:=by
    change ‖(stabilizerValue 0 U,T (rotationEvaluation x U⁻¹))‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
  have hI:Integrable (fun U=>L (F U)) μ:=integrable_continuous_comp_bounded hF hFB hL
  apply tensorIntegral_tangent hI (x:V)
  · apply ae_of_all
    intro U
    let y:=rotationEvaluation x U⁻¹
    have hU:rotationEvaluation y U=x:=by dsimp [y]; simpa only [inv_inv] using rotationEvaluation_inv x U⁻¹
    have h:=smoothTensorAction_sends_tangent U y x hU (T y) (hRad y) (hTan y)
    change (D (stabilizerValue 0 U) • smoothTensorAction (stabilizerValue 0 U) (T y)) (x:V)=0
    simp [h.1]
  · intro u
    apply ae_of_all
    intro U
    let y:=rotationEvaluation x U⁻¹
    have hU:rotationEvaluation y U=x:=by dsimp [y]; simpa only [inv_inv] using rotationEvaluation_inv x U⁻¹
    have h:=smoothTensorAction_sends_tangent U y x hU (T y) (hRad y) (hTan y)
    change ⟪(x:V),(D (stabilizerValue 0 U) • smoothTensorAction (stabilizerValue 0 U) (T y)) u⟫_ℝ=0
    simp [real_inner_smul_right,h.2 u]

theorem smoothVolumeVector_tangent (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){f:S→V}(hf:Measurable f){A:ℝ}(hB:∀x,‖f x‖≤A)
    (hTan:∀x:S,⟪(x:V),f x⟫_ℝ=0)(x:S):
    ⟪(x:V),smoothVolumeReceiver μ D smoothVectorAction f x⟫_ℝ=0:=by
  let L(p:B×V):V:=D p.1 • smoothVectorAction p.1 p.2
  let F(U:G):B×V:=(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))
  have hF:Measurable F:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
    (hf.comp ((measurable_rotationEvaluation x).comp measurable_inv))
  have hFB(U:G):‖F U‖≤max 1 A:=by
    change ‖(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothVectorAction_smooth.continuous
  have hI:Integrable (fun U=>L (F U)) μ:=integrable_continuous_comp_bounded hF hFB hL
  apply vectorIntegral_tangent hI (x:V)
  apply ae_of_all
  intro U
  let y:=rotationEvaluation x U⁻¹
  have hU:rotationEvaluation y U=x:=by dsimp [y]; simpa only [inv_inv] using rotationEvaluation_inv x U⁻¹
  change ⟪(x:V),D (stabilizerValue 0 U) • smoothVectorAction (stabilizerValue 0 U) (f y)⟫_ℝ=0
  rw [real_inner_smul_right,smoothVectorAction_sends_tangent U y x hU _ (hTan y),mul_zero]

theorem smoothSurfaceTensor_tangent {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){T:S→B}(hT:Measurable T)
    {A:ℝ}(hB:∀y,‖T y‖≤A)
    (hRad:∀ᵐ (y:S)∂m,T y (y:V)=0)
    (hTan:∀ᵐ (y:S)∂m,∀u:V,⟪(y:V),T y u⟫_ℝ=0)(x:S):
    smoothSurfaceReceiver ν w m D smoothTensorAction T x (x:V)=0 ∧
      ∀u:V,⟪(x:V),smoothSurfaceReceiver ν w m D smoothTensorAction T x u⟫_ℝ=0:=by
  let R(p:S×orthogonalStabilizer (a:V)):G:=gaugeRotation a w p.1 x p.2
  let F(p:S×orthogonalStabilizer (a:V)):B×B:=(stabilizerValue 0 (R p),T p.1)
  let L(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
  have hR:Measurable R:=(gaugeRotation_measurable a w).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hF:Measurable F:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR).prodMk (hT.comp measurable_fst)
  have hFB(p:S×orthogonalStabilizer (a:V)):‖F p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 (R p),T p.1)‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one (R p).1.property).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
  have hI:Integrable (fun p=>L (F p)) (m.prod ν):=integrable_continuous_comp_bounded hF hFB hL
  have hr:∀ᵐ p∂m.prod ν,T p.1 (p.1:V)=0:=quasiMeasurePreserving_fst.ae hRad
  have ht:∀ᵐ p∂m.prod ν,∀u:V,⟪(p.1:V),T p.1 u⟫_ℝ=0:=quasiMeasurePreserving_fst.ae hTan
  apply tensorIntegral_tangent hI (x:V)
  · filter_upwards [hr,ht] with p hp hq
    have h:=smoothTensorAction_sends_tangent (R p) p.1 x (gaugeRotation_sends hw haw p.1 x p.2) (T p.1) hp hq
    change (D (stabilizerValue 0 (R p)) • smoothTensorAction (stabilizerValue 0 (R p)) (T p.1)) (x:V)=0
    simp [h.1]
  · intro u
    filter_upwards [hr,ht] with p hp hq
    have h:=smoothTensorAction_sends_tangent (R p) p.1 x (gaugeRotation_sends hw haw p.1 x p.2) (T p.1) hp hq
    change ⟪(x:V),(D (stabilizerValue 0 (R p)) • smoothTensorAction (stabilizerValue 0 (R p)) (T p.1)) u⟫_ℝ=0
    simp [real_inner_smul_right,h.2 u]

end YauGap.Rotation
