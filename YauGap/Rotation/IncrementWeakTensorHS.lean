module
public import YauGap.Rotation.IncrementWeakTensorDivergenceBound
public import YauGap.Rotation.ExponentialRankPairing

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem increment_HS_eq_columns (T:V→L[ℝ]V):
    ‖covariantCoordinates T‖^2=∑ i:Fin (n+2),‖T ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖^2:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [covariantCoordinates_norm_sq,tensorNormSquared,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact b.sum_sq_inner_right (T (b i))

theorem increment_operator_le_HS (T:V→L[ℝ]V):‖T‖≤‖covariantCoordinates T‖:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he:T v=∑ i,⟪b i,v⟫_ℝ • T (b i):=by
    conv_lhs => rw [←b.sum_repr' v]
    simp only [map_sum,map_smul]
  have hN:‖T v‖≤∑i,|⟪b i,v⟫_ℝ| *‖T (b i)‖:=by
    rw [he]
    exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_smul,Real.norm_eq_abs])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have ha:‖T v‖^2≤(∑i,|⟪b i,v⟫_ℝ| *‖T (b i)‖)^2:=by gcongr
  have hb:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i=>|⟪b i,v⟫_ℝ|) (fun i=>‖T (b i)‖)
  have hC:(∑i,|⟪b i,v⟫_ℝ|^2)=‖v‖^2:=by simp only [sq_abs];exact b.sum_sq_inner_right v
  rw [hC,←increment_HS_eq_columns T] at hb
  rw [mul_pow,mul_comm]
  exact ha.trans hb

theorem increment_normal_tensor_le_HS (T:V→L[ℝ]V){ν:V}(hν:‖ν‖=1):
    |⟪ν,T ν⟫_ℝ|^2≤‖covariantCoordinates T‖^2:=by
  have h:|⟪ν,T ν⟫_ℝ|≤‖covariantCoordinates T‖:=
    ((abs_real_inner_le_norm ν (T ν)).trans (by rw [hν,one_mul];exact (T.le_opNorm ν).trans (by rw [hν,mul_one]; exact increment_operator_le_HS T)))
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem increment_tensor_divergence_HS_pointwise (n:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ (H:LocalAmbient n→LocalAmbient n→L[ℝ]LocalAmbient n)
      (q:LocalAmbient n),‖q‖=1→(∀u,⟪q,H q u⟫_ℝ=0)→
      ‖poissonFullTensorDiv H q‖^2≤
        C*(∑ i:Fin (n+2),(covariantEnergy (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q+
          ‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖^2)):=by
  obtain ⟨C,hC,hB⟩:=increment_tensor_divergence_pointwise n
  refine ⟨C,hC,?_⟩
  intro H q hq hTan
  refine (hB H q hq hTan).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  apply Finset.sum_le_sum
  intro i _
  refine add_le_add ?_ le_rfl
  rw [covariantEnergy,←covariantCoordinates_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (increment_operator_le_HS _) 2

end YauGap.Rotation
