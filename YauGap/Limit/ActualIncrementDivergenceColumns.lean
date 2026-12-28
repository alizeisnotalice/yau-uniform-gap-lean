module
public import YauGap.Limit.ActualPoissonCanonicalTensorContinuity
public import YauGap.Rotation.ExponentialPoissonTrace

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ

/-- Evaluate a regular tensor in an actual ambient direction, continuously
in its Hilbert--Schmidt coordinate slots. -/
def actualTensorColumnCLM (v:V):CovariantTensor n→L[ℝ]V:=
  (show CovariantTensor n→ₗ[ℝ]V from {
    toFun:=fun T=>∑ ij:Fin (n+2)×Fin (n+2),(T ij*⟪e ij.2,v⟫_ℝ) • e ij.1
    map_add':=by
      intro A B'; simp only [PiLp.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
    map_smul':=by
      intro t A
      simp only [PiLp.smul_apply,smul_eq_mul, RingHom.id_apply,Finset.smul_sum,smul_smul,mul_assoc]
  }).toContinuousLinearMap

def actualTensorTraceCLM (n:ℕ):CovariantTensor n→L[ℝ]ℝ:=
  (show CovariantTensor n→ₗ[ℝ]ℝ from {
    toFun:=fun T=>∑ i:Fin (n+2),T (i,i)
    map_add':=by intro A B'; simp only [PiLp.add_apply,Finset.sum_add_distrib]
    map_smul':=by intro t A; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
  }).toContinuousLinearMap

theorem actualTensorColumnCLM_coords (A:B)(v:V):
    actualTensorColumnCLM v (covariantCoordinates A)=A v:=by
  change (∑ ij:Fin (n+2)×Fin (n+2),(⟪e ij.1,A (e ij.2)⟫_ℝ*⟪e ij.2,v⟫_ℝ) • e ij.1)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ j:Fin (n+2), ⟪e j,v⟫_ℝ • A (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ⟪e j,v⟫_ℝ • (∑ i:Fin (n+2),⟪e i,A (e j)⟫_ℝ • e i) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [smul_smul,mul_comm]
        _ = _ := by rw [(EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr']
    _ = A v := by simp_rw [←map_smul]; rw [←map_sum]; rw [(EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr']

theorem actualTensorTraceCLM_coords (A:B):
    actualTensorTraceCLM n (covariantCoordinates A)=traceCLM n A:=by
  change (∑ i:Fin (n+2),⟪e i,A (e i)⟫_ℝ)=_
  rw [traceCLM_apply,LinearMap.trace_eq_sum_inner _ e]
  simp

theorem actualTensor_trace_projection_pair (A:B)(q:V)(hA:A q=0):
    ⟪covariantCoordinates A,covariantCoordinates (sphereTangentProjection q)⟫_ℝ=traceCLM n A:=by
  have h:=traceComplement_pair q (0:V) A hA
  have hz:InnerProductSpace.rankOne ℝ (0:V) (0:V)=0:=by ext z; simp [InnerProductSpace.rankOne_apply]
  rw [hz,sub_zero,map_zero,inner_zero_right,sub_zero] at h
  exact (real_inner_comm _ _).trans h

theorem actualTensor_pair_rankOne_general (A:B)(u v:V):
    ⟪covariantCoordinates A,covariantCoordinates ((innerSL ℝ u).smulRight v)⟫_ℝ=⟪A u,v⟫_ℝ:=by
  rw [poissonTensor_covariant_pair]
  calc
    _ = ∑ j:Fin (n+2),⟪A (e j),⟪u,e j⟫_ℝ • v⟫_ℝ:=by rfl
    _ = ⟪A u,v⟫_ℝ:=by
      simp only [real_inner_smul_right]
      calc
        _=⟪∑ j:Fin (n+2),⟪e j,u⟫_ℝ • A (e j),v⟫_ℝ:=by
          rw [sum_inner]
          apply Finset.sum_congr rfl
          intro j _
          rw [real_inner_smul_left,real_inner_comm u (e j)]
        _=_:=by simp_rw [←map_smul];rw [←map_sum]; rw [(EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr']

end YauGap.Limit
