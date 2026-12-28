module
public import YauGap.Rotation.IncrementLowerOrderJet
public import YauGap.Limit.ActualCanonicalTensorGeometry
public import YauGap.Limit.ActualPoissonH1Geometry

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "B" => V→L[ℝ]V
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1500000

theorem incrementRankTest_pair_unprojected (T:CovariantTensor n)(e v:V):
    ⟪T,covariantCoordinates (InnerProductSpace.rankOne ℝ v e)⟫_ℝ=
      ⟪actualTensorColumnCLM e T,v⟫_ℝ:=by
  rw [PiLp.inner_apply]
  change _=⟪(∑ij:Fin (n+2)×Fin (n+2),(T ij*⟪(EuclideanSpace.basisFun (Fin (n+2)) ℝ) ij.2,e⟫_ℝ) • (EuclideanSpace.basisFun (Fin (n+2)) ℝ) ij.1),v⟫_ℝ
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro ij _
  change ⟪T ij,⟪(EuclideanSpace.basisFun (Fin (n+2)) ℝ) ij.1,InnerProductSpace.rankOne ℝ v e ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) ij.2)⟫_ℝ⟫_ℝ=_
  rw [InnerProductSpace.rankOne_apply,real_inner_smul_left,real_inner_smul_right,Real.inner_apply,
    real_inner_comm e ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) ij.2)]
  ring

theorem incrementRankTest_pair {T:CovariantTensor n}(q e v:V)(b:V→ℝ)
    (hTan:∀u:V,⟪q,actualTensorColumnCLM u T⟫_ℝ=0)
    (hRad:actualTensorColumnCLM q T=0):
    ⟪T,covariantCoordinates (incrementRankTest b e v q)⟫_ℝ=
      b q*⟪actualTensorColumnCLM e T,v⟫_ℝ:=by
  change ⟪T,covariantCoordinatesCLM (b q • InnerProductSpace.rankOne ℝ
    (sphereTangentProjection q v) (sphereTangentProjection q e))⟫_ℝ=_
  rw [map_smul,covariantCoordinatesCLM_apply,real_inner_smul_right,incrementRankTest_pair_unprojected,
    sphereTangentProjection_apply]
  have hE:actualTensorColumnCLM (e-⟪q,e⟫_ℝ • q) T=actualTensorColumnCLM e T:=by
    rw [sub_eq_add_neg,←neg_smul,actualTensorColumnCLM_add_direction,actualTensorColumnCLM_smul_direction,
      hRad,smul_zero,add_zero]
  have ht:⟪actualTensorColumnCLM e T,q⟫_ℝ=0:=(real_inner_comm _ _).trans (hTan e)
  rw [hE,sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero]

theorem incrementRankTest_integral_pair (T:S→CovariantTensor n)
    (b:V→ℝ)(e v:V)(h:∀ᵐ q:S ∂ρ,(∀u:V,⟪(q:V),actualTensorColumnCLM u (T q)⟫_ℝ=0)∧
      actualTensorColumnCLM (q:V) (T q)=0):
    (∫q:S,⟪T q,covariantCoordinates (incrementRankTest b e v (q:V))⟫_ℝ∂ρ)=
      ∫q:S,b (q:V)*⟪actualTensorColumnCLM e (T q),v⟫_ℝ∂ρ:=by
  have hEq:∀ᵐ q:S ∂ρ,⟪T q,covariantCoordinates (incrementRankTest b e v (q:V))⟫_ℝ=
      b (q:V)*⟪actualTensorColumnCLM e (T q),v⟫_ℝ:=h.mono (fun q hq=>
      incrementRankTest_pair (T:=T q) (q:V) e v b hq.1 hq.2)
  exact integral_congr_ae hEq

end YauGap.Rotation
