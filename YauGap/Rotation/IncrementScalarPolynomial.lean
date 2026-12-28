module
public import YauGap.Rotation.IncrementScalarDualRotation

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

def incrementRotateScalarMap (U:G):C(S,ℝ)→ₗ[ℝ] C(S,ℝ) where
  toFun a:=⟨fun x=>a (rotationEvaluation x U),a.continuous.comp
    (continuous_rotation_eval_joint.comp (continuous_const.prodMk continuous_id))⟩
  map_add' a b:=by ext x;rfl
  map_smul' k a:=by ext x;rfl

theorem incrementRotateScalar_zonal (U:G)(v:V):
    incrementRotateScalarMap U (zonalLinear n v)=
      zonalLinear n ((Unitary.linearIsometryEquiv U.1).symm v):=by
  apply ContinuousMap.ext
  intro x
  let R:=Unitary.linearIsometryEquiv U.1
  change ⟪v,R (x:V)⟫_ℝ=⟪R.symm v,(x:V)⟫_ℝ
  have h:=R.inner_map_map (R.symm v) (x:V)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

theorem incrementRotateScalar_mem_powerSpan (U:G){a:C(S,ℝ)}
    (ha:a∈powerSpan (zonalLinear n).range):incrementRotateScalarMap U a∈powerSpan (zonalLinear n).range:=by
  have h:powerSpan (zonalLinear n).range≤
      (powerSpan (zonalLinear n).range).comap (incrementRotateScalarMap U):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,k⟩,rfl⟩
    obtain ⟨v,hv⟩:=z.property
    change incrementRotateScalarMap U ((z:C(S,ℝ))^k)∈powerSpan (zonalLinear n).range
    have he:incrementRotateScalarMap U ((z:C(S,ℝ))^k)=
      (zonalLinear n ((Unitary.linearIsometryEquiv U.1).symm v))^k:=by
      apply ContinuousMap.ext
      intro x
      change ((z:C(S,ℝ)) (rotationEvaluation x U))^k=_
      rw [←hv]
      change (incrementRotateScalarMap U (zonalLinear n v) x)^k=_
      rw [incrementRotateScalar_zonal]
      rfl
    rw [he]
    exact Submodule.subset_span ⟨(⟨_,⟨_,rfl⟩⟩,k),rfl⟩
  exact h ha

theorem increment_const_mem_powerSpan (c:ℝ):
    ContinuousMap.const S c∈powerSpan (zonalLinear n).range:=by
  have h:(0:C(S,ℝ))^0∈powerSpan (zonalLinear n).range:=
    Submodule.subset_span ⟨(⟨0,(zonalLinear n).range.zero_mem⟩,0),rfl⟩
  have he:ContinuousMap.const S c=c • (0:C(S,ℝ))^0:=by ext x;simp
  rw [he]
  exact (powerSpan (zonalLinear n).range).smul_mem _ h

theorem increment_centered_powerSpan {L:C(S,ℝ)}(hL:L∈powerSpan (zonalLinear n).range):
    centerRoundMap n L∈powerSpan (zonalLinear n).range:=by
  have he:centerRoundMap n L=L-ContinuousMap.const S (roundAverage n L):=by
    ext x;rw [centerRoundMap_apply];rfl
  rw [he]
  exact (powerSpan (zonalLinear n).range).sub_mem hL (increment_const_mem_powerSpan _)

end YauGap.Rotation
