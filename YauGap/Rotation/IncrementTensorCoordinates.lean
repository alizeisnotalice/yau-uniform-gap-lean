module
public import YauGap.Rotation.ExponentialSmoothTests
public import YauGap.Rotation.ExponentialTensorAction
public import YauGap.Rotation.ExponentialBallInversion
public import YauGap.Limit.ActualIncrementDivergenceColumns

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ
set_option maxHeartbeats 1500000

/-- Actual inverse of the ambient Hilbert--Schmidt coordinate map,
using the genuine finite orthonormal frame rank-one expansion. -/
def incrementTensorInverse : H→L[ℝ]B:=
  (show H→ₗ[ℝ]B from {
    toFun:=fun A=>∑ i:Fin (n+2),∑ j:Fin (n+2),
      A (i,j) • ((innerSL ℝ (e j)).smulRight (e i))
    map_add':=by
      intro A B'; simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=by
      intro t A
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul,mul_assoc]
  }).toContinuousLinearMap

theorem incrementTensorInverse_coords (A:H):
    covariantCoordinates (incrementTensorInverse A)=A:=by
  ext ij
  rcases ij with ⟨i,j⟩
  change ⟪e i,(∑k:Fin (n+2),∑l:Fin (n+2),A (k,l) •
      ((innerSL ℝ (e l)).smulRight (e k))) (e j)⟫_ℝ=A (i,j)
  have hEval:((∑k:Fin (n+2),∑l:Fin (n+2),A (k,l) •
      ((innerSL ℝ (e l)).smulRight (e k))) (e j))=
      ∑k:Fin (n+2),∑l:Fin (n+2),A (k,l) • (⟪e l,e j⟫_ℝ • e k):=by
    change (ContinuousLinearMap.apply ℝ V (e j)) (∑k:Fin (n+2),∑l:Fin (n+2),A (k,l) •
      ((innerSL ℝ (e l)).smulRight (e k)))=_
    simp only [_root_.map_sum,map_smul,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  rw [hEval]
  have he(k l:Fin (n+2)):⟪e k,e l⟫_ℝ=if l=k then 1 else 0:=by
    rw [EuclideanSpace.basisFun_inner,EuclideanSpace.basisFun_apply]
    by_cases h:k=l <;> simp [h,eq_comm]
  have hSum:(∑k:Fin (n+2),∑l:Fin (n+2),A (k,l) • (⟪e l,e j⟫_ℝ • e k))=
      ∑k:Fin (n+2),A (k,j) • e k:=by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single j]
    · rw [he,if_pos rfl,one_smul]
    · intro l _ hlj
      rw [he,if_neg (Ne.symm hlj),zero_smul,smul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hSum,inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [he,if_pos rfl,mul_one]
  · intro k _ hki
    rw [he,if_neg hki,mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem incrementTensorInverse_left (A:B):
    incrementTensorInverse (covariantCoordinates A)=A:=by
  apply covariantCoordinates_injective
  exact incrementTensorInverse_coords _

/-- Genuine orthogonal conjugation on Hilbert--Schmidt coordinates. -/
def incrementTensorAction (U:G):H→L[ℝ]H:=
  (show H→ₗ[ℝ]H from {
    toFun:=fun A=>covariantCoordinates ((Unitary.linearIsometryEquiv U.1).conjStarAlgEquiv (incrementTensorInverse A))
    map_add':=by
      intro A B'
      change covariantCoordinatesCLM _=covariantCoordinatesCLM _+covariantCoordinatesCLM _
      rw [map_add,map_add,map_add]
    map_smul':=by
      intro t A
      change covariantCoordinatesCLM _=t • covariantCoordinatesCLM _
      rw [map_smul,map_smul,map_smul]
  }).toContinuousLinearMap

theorem incrementTensorAction_apply (U:G)(A:H):
    incrementTensorAction U A=
      covariantCoordinates ((Unitary.linearIsometryEquiv U.1).conjStarAlgEquiv (incrementTensorInverse A)):=rfl

theorem incrementTensorAction_norm (U:G)(A:H):‖incrementTensorAction U A‖=‖A‖:=by
  rw [incrementTensorAction_apply,covariantCoordinates_conjugate_norm,incrementTensorInverse_coords]

theorem incrementTensorAction_coords (U:G)(A:B):
    incrementTensorAction U (covariantCoordinates A)=
      covariantCoordinates ((Unitary.linearIsometryEquiv U.1).conjStarAlgEquiv A):=by
  rw [incrementTensorAction_apply,incrementTensorInverse_left]

theorem incrementTensorAction_continuous:
    Continuous (fun p:G×H=>incrementTensorAction p.1 p.2):=by
  let R(p:G×H):B:=stabilizerValue 0 p.1
  let RI(p:G×H):B:=stabilizerValue 0 p.1⁻¹
  have hR:Continuous R:=(isometry_stabilizerValue (0:V)).continuous.comp continuous_fst
  have hRI:Continuous RI:=(isometry_stabilizerValue (0:V)).continuous.comp continuous_fst.inv
  change Continuous (fun p:G×H=>covariantCoordinates (R p*(incrementTensorInverse p.2*RI p)))
  exact covariantCoordinates_continuous.comp
    (hR.mul ((incrementTensorInverse.continuous.comp continuous_snd).mul hRI))

end YauGap.Rotation
