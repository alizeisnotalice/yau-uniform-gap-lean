module
public import YauGap.Rotation.ExponentialTensorReceiverPair

@[expose] public noncomputable section
open Set Metric MeasureTheory YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V

/-- Actual rank-one contraction with any ambient linear map. -/
theorem covariantCoordinates_rankOne_pair (z:V)(T:B):
    ⟪covariantCoordinates (InnerProductSpace.rankOne ℝ z z),covariantCoordinates T⟫_ℝ=⟪z,T z⟫_ℝ:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [covariantCoordinates_rankOne,PiLp.inner_apply,Fintype.sum_prod_type]
  calc
    _=(∑ i,∑ j,(⟪b i,z⟫_ℝ*⟪b j,z⟫_ℝ)*⟪b i,T (b j)⟫_ℝ):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change ⟪b.repr z i*b.repr z j,⟪b i,T (b j)⟫_ℝ⟫_ℝ=_
      rw [b.repr_apply_apply,b.repr_apply_apply]
      simp [Real.inner_apply,mul_comm]
    _=∑ j,⟪b j,z⟫_ℝ*⟪z,T (b j)⟫_ℝ:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h:=b.sum_inner_mul_inner z (T (b j))
      rw [←h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he:⟪b i,z⟫_ℝ=⟪z,b i⟫_ℝ:=real_inner_comm _ _
      rw [he]
      ring
    _=⟪z,T (∑ i,⟪b i,z⟫_ℝ • b i)⟫_ℝ:=by
      simp only [map_sum,inner_sum,map_smul,real_inner_smul_right]
    _=⟪z,T z⟫_ℝ:=by rw [b.sum_repr' z]

theorem covariantCoordinates_charge_rankOne_pair (b:ℝ)(z:V)(T:B):
    ⟪covariantCoordinates (b • InnerProductSpace.rankOne ℝ z z),covariantCoordinates T⟫_ℝ=
      b*⟪z,T z⟫_ℝ:=by
  change ⟪covariantCoordinatesCLM (b • InnerProductSpace.rankOne ℝ z z),covariantCoordinates T⟫_ℝ=_
  rw [map_smul,covariantCoordinatesCLM_apply,real_inner_smul_left,covariantCoordinates_rankOne_pair]

end YauGap.Rotation
