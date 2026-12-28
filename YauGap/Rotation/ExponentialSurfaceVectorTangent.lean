module
public import YauGap.Rotation.ExponentialReceiverTangency

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem smoothSurfaceVector_tangent {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){f:S→V}(hf:Measurable f)
    {A:ℝ}(hB:∀y,‖f y‖≤A)
    (hTan:∀ᵐ (y:S)∂m,⟪(y:V),f y⟫_ℝ=0)(x:S):
    ⟪(x:V),smoothSurfaceReceiver ν w m D smoothVectorAction f x⟫_ℝ=0:=by
  let R(p:S×orthogonalStabilizer (a:V)):G:=gaugeRotation a w p.1 x p.2
  let F(p:S×orthogonalStabilizer (a:V)):B×V:=(stabilizerValue 0 (R p),f p.1)
  let L(p:B×V):V:=D p.1 • smoothVectorAction p.1 p.2
  have hR:Measurable R:=(gaugeRotation_measurable a w).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hF:Measurable F:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR).prodMk (hf.comp measurable_fst)
  have hFB(p:S×orthogonalStabilizer (a:V)):‖F p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 (R p),f p.1)‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one (R p).1.property).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothVectorAction_smooth.continuous
  have hI:Integrable (fun p=>L (F p)) (m.prod ν):=integrable_continuous_comp_bounded hF hFB hL
  apply vectorIntegral_tangent hI (x:V)
  have ht:∀ᵐ p∂m.prod ν,⟪(p.1:V),f p.1⟫_ℝ=0:=quasiMeasurePreserving_fst.ae hTan
  filter_upwards [ht] with p hp
  change ⟪(x:V),D (stabilizerValue 0 (R p)) • smoothVectorAction (stabilizerValue 0 (R p)) (f p.1)⟫_ℝ=0
  rw [real_inner_smul_right,smoothVectorAction_sends_tangent (R p) p.1 x (gaugeRotation_sends hw haw p.1 x p.2) _ hp,mul_zero]

end YauGap.Rotation
