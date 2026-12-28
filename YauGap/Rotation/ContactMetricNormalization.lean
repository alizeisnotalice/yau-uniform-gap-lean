module

public import YauGap.Rotation.ContactPositiveDirections
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact local normalization of an arbitrary positive-definite metric
to a matrix near the identity, with constant directions in the original
coordinates. The positive weights are not an extra geometric hypothesis. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology BigOperators MatrixOrder
namespace YauGap.Rotation

variable {n:ℕ}

theorem exists_real_metric_factor {A:Matrix (Fin n) (Fin n) ℝ} (hA:A.PosDef) :
    ∃ X:Matrix (Fin n) (Fin n) ℝ,
      Xᵀ=X ∧ IsUnit X.det ∧ X*Xᵀ=A := by
  let X:=CFC.sqrt A
  have hps:X.PosSemidef:=(CFC.sqrt_nonneg A).posSemidef
  have hXs:Xᵀ=X:=by
    ext i j
    have H:=congrFun (congrFun hps.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply,Matrix.transpose_apply] using H
  have hXX:X*X=A:=by
    simpa [X,pow_two] using CFC.sq_sqrt A
  have hd:X.det≠0:=by
    intro hz
    have H:=congrArg Matrix.det hXX
    rw [Matrix.det_mul,hz,zero_mul] at H
    exact hA.det_pos.ne' H.symm
  exact ⟨X,hXs, isUnit_iff_ne_zero.mpr hd,by rw [hXs,hXX]⟩

def normalMetric (X A:Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X⁻¹*A*(X⁻¹)ᵀ

theorem normalMetric_at_base {X A:Matrix (Fin n) (Fin n) ℝ}
    (hX:IsUnit X.det) (hA:X*Xᵀ=A) :
    normalMetric X A=1 := by
  have hL:X⁻¹*X=1:=Matrix.nonsing_inv_mul _ hX
  have hR:Xᵀ*(X⁻¹)ᵀ=1:=by rw [←Matrix.transpose_mul,hL,Matrix.transpose_one]
  unfold normalMetric
  rw [←hA,←mul_assoc,hL,one_mul,hR]

theorem normalMetric_reconstruction {X A:Matrix (Fin n) (Fin n) ℝ}
    (hX:IsUnit X.det) :
    X*normalMetric X A*Xᵀ=A := by
  have hR:X*X⁻¹=1:=Matrix.mul_nonsing_inv _ hX
  have hL:(X⁻¹)ᵀ*Xᵀ=1:=by rw [←Matrix.transpose_mul,hR,Matrix.transpose_one]
  unfold normalMetric
  rw [←mul_assoc,←mul_assoc,hR,one_mul,mul_assoc,hL,mul_one]

theorem normalMetric_symm {X A:Matrix (Fin n) (Fin n) ℝ}
    (hA:Aᵀ=A) : (normalMetric X A)ᵀ=normalMetric X A := by
  unfold normalMetric
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hA,mul_assoc]

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def constantMetricDirections (X:Matrix (Fin n) (Fin n) ℝ) (e:Fin n→E) (i:Fin n) : E :=
  ∑ k,X k i•e k

theorem metric_direction_transform (X A:Matrix (Fin n) (Fin n) ℝ)
    (e:Fin n→E) (B:E→L[ℝ] E→L[ℝ] ℝ) :
    (∑ i,∑ j,A i j*B (constantMetricDirections X e i) (constantMetricDirections X e j))=
      ∑ k,∑ l,(X*A*Xᵀ) k l*B (e k) (e l) := by
  let H:Matrix (Fin n) (Fin n) ℝ:=fun k l=>B (e k) (e l)
  have he (i j:Fin n):B (constantMetricDirections X e i) (constantMetricDirections X e j)=
      (Xᵀ*H*X) i j := by
    unfold constantMetricDirections
    simp [map_sum,map_smul,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,H,
       Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change (∑ k:Fin n,X l j*(X k i*H k l))=(∑ k:Fin n,X k i*H k l)*X l j
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [he]
  have htrace (P Q:Matrix (Fin n) (Fin n) ℝ):
      (∑ i,∑ j,P i j*Q i j)=(P*Qᵀ).trace:=by
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
  rw [htrace,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  change Matrix.trace (A*(Xᵀ*(Hᵀ*X)))=(∑ k,∑ l,(X*A*Xᵀ) k l*H k l)
  rw [htrace]
  simp only [←mul_assoc]
  simpa only [mul_assoc] using Matrix.trace_mul_comm (A*Xᵀ*Hᵀ) X

/-- For a continuous metric field at a positive-definite base point,
the nearby normalized diagonal exceeds 1/2 and every off diagonal
is smaller than any fixed positive δ. -/
theorem localMetric_near_identity {P:Type*} [TopologicalSpace P]
    (A:P→Matrix (Fin n) (Fin n) ℝ) {x:P} (hA:ContinuousAt A x) (hP:(A x).PosDef)
    {δ:ℝ} (hδ:0<δ) :
    ∃ X:Matrix (Fin n) (Fin n) ℝ, IsUnit X.det ∧
      (∀ᶠ y in 𝓝 x,(∀ i,(1/2:ℝ)≤normalMetric X (A y) i i) ∧
        (∀ i j,i≠j→|normalMetric X (A y) i j|≤δ)) := by
  obtain ⟨X,_,hX,hXeq⟩:=exists_real_metric_factor hP
  have hN:normalMetric X (A x)=1:=normalMetric_at_base hX hXeq
  have hC:ContinuousAt (fun y=>normalMetric X (A y)) x:=by
    unfold normalMetric
    exact (continuousAt_const.mul hA).mul continuousAt_const
  have hEntry (i j:Fin n):ContinuousAt (fun y=>normalMetric X (A y) i j) x:=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hC)
  refine ⟨X,hX,(eventually_all.mpr fun i=>?_).and (eventually_all.mpr fun i=>eventually_all.mpr fun j=>?_)⟩
  · have H:(1/2:ℝ)<normalMetric X (A x) i i:=by rw [hN];norm_num
    exact ((hEntry i i).eventually (lt_mem_nhds H)).mono fun y hy=>hy.le
  · by_cases hij:i=j
    · exact Eventually.of_forall fun _ h=>False.elim (h hij)
    · have H:|normalMetric X (A x) i j|<δ:=by rw [hN,Matrix.one_apply_ne hij,abs_zero];exact hδ
      exact (((hEntry i j).abs).eventually (gt_mem_nhds H)).mono fun y hy _=>hy.le

end YauGap.Rotation
