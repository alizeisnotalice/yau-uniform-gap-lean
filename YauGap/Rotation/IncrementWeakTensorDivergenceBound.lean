module
public import YauGap.Rotation.IncrementWeakTensorDual
public import YauGap.Rotation.ProjectorVariableActualCutoffJet
public import YauGap.Rotation.IncrementWeakDivCoordinate

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "basisₙ" => EuclideanSpace.basisFun (Fin (n+2)) ℝ

theorem increment_projection_norm {q:V}(hq:‖q‖=1):‖sphereTangentProjection q‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [one_mul]
  have he:sphereTangentProjection q v=roundProjection q v:=by
    rw [sphereTangentProjection_apply,roundProjection,real_inner_comm q v]
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [roundProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hq,mul_one,real_inner_smul_right,sq_abs]
  nlinarith [sq_nonneg ⟪v,q⟫_ℝ]

theorem increment_tensor_divRow_bound (H:V→V→L[ℝ]V){q:V}(hq:‖q‖=1)
    (hTan:∀u,⟪q,H q u⟫_ℝ=0)(e:V)(he:‖e‖=1):
    ‖poissonTensorDivRow H q e e‖≤
      ‖covariantDerivative (fun y=>H y e) q‖+‖traceCLM n‖*‖H q e‖:=by
  unfold poissonTensorDivRow
  have hPe:‖sphereTangentProjection q e‖≤1:=by
    exact ((sphereTangentProjection q).le_opNorm e).trans (by rw [he,mul_one]; exact increment_projection_norm hq)
  have hconst:‖covariantDerivative (fun _=>e) q‖≤1:=by
    rw [increment_covariant_const hq e,norm_smul,Real.norm_eq_abs,abs_neg]
    have h1:|⟪q,e⟫_ℝ|≤1:=by simpa [hq,he] using abs_real_inner_le_norm q e
    exact (mul_le_mul h1 (increment_projection_norm hq) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have htr:|traceCLM n (covariantDerivative (fun _=>e) q)|≤‖traceCLM n‖:=by
    rw [←Real.norm_eq_abs]
    exact ((traceCLM n).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left hconst (norm_nonneg (traceCLM n)))
  rw [radialTangentField_eq _ hq (hTan e)]
  calc
    _≤‖covariantDerivative (fun y=>H y e) q (sphereTangentProjection q e)‖+
      ‖traceCLM n (covariantDerivative (fun _=>e) q) • H q e‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_smul,Real.norm_eq_abs]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
      have hD := (covariantDerivative (fun y=>H y e) q).le_opNorm (sphereTangentProjection q e)
      exact hD.trans (by simpa using mul_le_mul_of_nonneg_left hPe (norm_nonneg (covariantDerivative (fun y => H y e) q)))

set_option maxHeartbeats 2500000 in
theorem increment_tensor_divergence_pointwise (n:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ (H:LocalAmbient n→LocalAmbient n→L[ℝ]LocalAmbient n)
      (q:LocalAmbient n),‖q‖=1→(∀u,⟪q,H q u⟫_ℝ=0)→
      ‖poissonFullTensorDiv H q‖^2≤
        C*(∑ i : Fin (n+2), (‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖^2+‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖^2)):=by
  let L:=‖traceCLM n‖
  refine ⟨2*((n:ℝ)+2)*(1+L^2),by positivity,?_⟩
  intro H q hq hTan
  let a(i:Fin (n+2)):=‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖+L*‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖
  have h1:‖poissonFullTensorDiv H q‖≤∑i,a i:=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>increment_tensor_divRow_bound H hq hTan ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ).norm_eq_one i))
  have h2:‖poissonFullTensorDiv H q‖^2≤(∑i,a i)^2:=by gcongr
  have h3 := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a)
  simp only [Finset.card_univ,Fintype.card_fin] at h3
  have h4:∑i,a i^2≤2*(1+L^2)*(∑ i : Fin (n+2), (‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖^2+‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖^2)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [a]
    have h := sq_nonneg (‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖-L*‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖)
    nlinarith [sq_nonneg L, sq_nonneg ‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖,
      sq_nonneg ‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖,mul_nonneg (sq_nonneg L) (sq_nonneg ‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖)]
  refine h2.trans (h3.trans ?_)
  calc
    _≤(n+2:ℕ)* (2*(1+L^2)*(∑ i : Fin (n+2), (‖covariantDerivative (fun y=>H y ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) q‖^2+‖H q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)‖^2))):= by
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _=_:=by push_cast;ring

end YauGap.Rotation
