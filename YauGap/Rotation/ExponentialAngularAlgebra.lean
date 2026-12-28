module
public import YauGap.Rotation.ExponentialRotationAdjoint
public import YauGap.Rotation.ProjectorNormalMatrix
public import YauGap.Rotation.ExponentialGaugeMeasure

@[expose] public noncomputable section
open Set Metric MeasureTheory YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem covariantCoordinates_rankOne (z:V):
    covariantCoordinates (InnerProductSpace.rankOne ℝ z z)=
      normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) z:=by
  apply congrArg (WithLp.toLp 2)
  funext ij
  change ⟪coordinateVector ij.1,InnerProductSpace.rankOne ℝ z z (coordinateVector ij.2)⟫_ℝ=
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ).repr z ij.1*(EuclideanSpace.basisFun (Fin (n+2)) ℝ).repr z ij.2
  rw [InnerProductSpace.rankOne_apply,real_inner_smul_right,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.repr_apply_apply]
  change ⟪z,coordinateVector ij.2⟫_ℝ*⟪coordinateVector ij.1,z⟫_ℝ=
    ⟪coordinateVector ij.1,z⟫_ℝ*⟪coordinateVector ij.2,z⟫_ℝ
  rw [real_inner_comm (coordinateVector ij.2) z]
  ring

theorem covariantCoordinates_one_rankOne_inner (z:V):
    ⟪covariantCoordinates (1:V→L[ℝ]V),covariantCoordinates (InnerProductSpace.rankOne ℝ z z)⟫_ℝ=‖z‖^2:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [covariantCoordinates_rankOne,PiLp.inner_apply,Fintype.sum_prod_type]
  have h:(∑ i,∑ j,
      ⟪coordinateVector i,coordinateVector j⟫_ℝ* (b.repr z i*b.repr z j))=
      ∑ i,(b.repr z i)^2:=by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [(b.orthonormal.1 i |> fun h=>show ⟪b i,b i⟫_ℝ=1 by rw [real_inner_self_eq_norm_sq,h];norm_num)]
      ring
    · intro j _ hne
      rw [show ⟪coordinateVector i,coordinateVector j⟫_ℝ=0 from b.orthonormal.2 (Ne.symm hne),zero_mul]
    · simp
  calc
    _=(∑ i,∑ j,⟪b i,b j⟫_ℝ*(b.repr z i*b.repr z j)):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change ⟪⟪b i,b j⟫_ℝ,b.repr z i*b.repr z j⟫_ℝ=_
      simp [Real.inner_apply,mul_comm]
    _=∑ i,(b.repr z i)^2:=h
    _=‖z‖^2:=by simpa [b.repr_apply_apply] using b.sum_sq_inner_right z

/-- The angular trace-complement contraction in the physical tangent
space, not in an abstract matrix model. -/
theorem angularRankOne_contraction (x:S){u z:V}(hxt:⟪(x:V),z⟫_ℝ=0)(hz:‖z‖=1):
    ⟪covariantCoordinates (sphereTangentProjection (x:V)-InnerProductSpace.rankOne ℝ u u),
      covariantCoordinates (InnerProductSpace.rankOne ℝ z z)⟫_ℝ=1-⟪u,z⟫_ℝ^2:=by
  have he:sphereTangentProjection (x:V)=(1:V→L[ℝ]V)-InnerProductSpace.rankOne ℝ (x:V) (x:V):=by
    apply ContinuousLinearMap.ext
    intro w
    rw [sphereTangentProjection_apply]
    rfl
  rw [he,covariantCoordinates_sub,covariantCoordinates_sub,inner_sub_left,inner_sub_left,
    covariantCoordinates_one_rankOne_inner,hz,covariantCoordinates_rankOne,covariantCoordinates_rankOne,
    covariantCoordinates_rankOne,inner_normalProjectorMatrix,inner_normalProjectorMatrix,hxt]
  norm_num

theorem gaugeRotation_transported_tangent {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (y x:S)(U:orthogonalStabilizer (a:V)){z:V}(hyz:⟪(y:V),z⟫_ℝ=0):
    ⟪(x:V),stabilizerValue 0 (gaugeRotation a w y x U) z⟫_ℝ=0:=by
  let R:=gaugeRotation a w y x U
  have hR:stabilizerValue 0 R (y:V)=(x:V):=congrArg Subtype.val (gaugeRotation_sends hw haw y x U)
  change ⟪(x:V),stabilizerValue 0 R z⟫_ℝ=0
  rw [←hR]
  exact (ContinuousLinearMap.inner_map_map_of_mem_unitary R.1.property _ _).trans hyz

end YauGap.Rotation
