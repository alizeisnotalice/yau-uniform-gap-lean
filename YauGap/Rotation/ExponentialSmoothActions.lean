module
public import YauGap.Rotation.ExponentialSmoothGlobal
public import YauGap.Rotation.ExponentialRotationAdjoint
public import Mathlib.Topology.Algebra.Module.Star

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

variable {E H:Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
  [NormedAddCommGroup H][NormedSpace ℝ H][CompleteSpace H]

theorem smoothVolumeReceiver_ext_global (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D){Q:B→E→H}(hQ:ContDiff ℝ ∞ (Function.uncurry Q))
    {f:S→E}(hf:Measurable f){A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→H,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothVolumeReceiver μ D Q f x :=
  sphereTwoPole_smooth_extension (smoothVolumeReceiver_ext_local μ hD hQ hf hB)

theorem smoothSurfaceReceiver_ext_global {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D){Q:B→E→H}
    (hQ:ContDiff ℝ ∞ (Function.uncurry Q)){f:S→E}(hf:Measurable f){A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→H,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothSurfaceReceiver ν w m D Q f x :=
  sphereTwoPole_smooth_extension (smoothSurfaceReceiver_ext_local hw haw ν m hD hQ hf hB)

def smoothVectorAction (A:B)(z:V):V:=A z

def smoothTensorAction (A T:B):B:=A*T*star A

theorem smoothVectorAction_smooth:
    ContDiff ℝ ∞ (Function.uncurry (smoothVectorAction (n:=n))):=
  contDiff_fst.clm_apply contDiff_snd

theorem smoothTensorAction_smooth:
    ContDiff ℝ ∞ (Function.uncurry (smoothTensorAction (n:=n))):=by
  let L:B→L[ℝ] B:=(starL' ℝ : B≃L[ℝ] B).toContinuousLinearMap
  have hL:ContDiff ℝ ∞ L:=ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=B) (F:=B) (n:=∞) L
  exact (contDiff_fst.mul contDiff_snd).mul (hL.comp contDiff_fst)

theorem smoothTensorAction_unitary (U:G)(T:B):
    smoothTensorAction (stabilizerValue 0 U) T=(Unitary.linearIsometryEquiv U.1).conjStarAlgEquiv T:=by
  apply ContinuousLinearMap.ext
  intro z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rfl

theorem smoothVolumeVector_ext_global (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D){f:S→V}(hf:Measurable f){A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→V,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothVolumeReceiver μ D smoothVectorAction f x :=
  smoothVolumeReceiver_ext_global μ hD smoothVectorAction_smooth hf hB

theorem smoothVolumeTensor_ext_global (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D){f:S→B}(hf:Measurable f){A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→B,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothVolumeReceiver μ D smoothTensorAction f x :=
  smoothVolumeReceiver_ext_global μ hD smoothTensorAction_smooth hf hB

theorem smoothSurfaceTensor_ext_global {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D){f:S→B}(hf:Measurable f)
    {A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→B,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothSurfaceReceiver ν w m D smoothTensorAction f x :=
  smoothSurfaceReceiver_ext_global hw haw ν m hD smoothTensorAction_smooth hf hB

theorem smoothSurfaceVector_ext_global {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D){f:S→V}(hf:Measurable f)
    {A:ℝ}(hB:∀x,‖f x‖≤A):
    ∃ F:V→V,ContDiff ℝ ∞ F ∧ ∀x:S,F x=smoothSurfaceReceiver ν w m D smoothVectorAction f x :=
  smoothSurfaceReceiver_ext_global hw haw ν m hD smoothVectorAction_smooth hf hB

end YauGap.Rotation
