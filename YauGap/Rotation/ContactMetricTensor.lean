module

public import YauGap.Rotation.ContactMetricDrift

/-! Tensor coefficient identities and their first derivatives for the
constant-direction decomposition of the true local metric. -/
@[expose] public noncomputable section
open YauGap Geometry Filter Matrix Set
open scoped BigOperators InnerProductSpace ContDiff Topology Matrix
namespace YauGap.Rotation

variable {n:ℕ}

def metricDirections (X:Matrix (Fin n) (Fin n) ℝ) : PositiveDirectionIndex n→E n :=
  positiveDirection (constantMetricDirections X coordinateVector)

theorem metricDirection_tensor_eq (X A:Matrix (Fin n) (Fin n) ℝ)
    (hX:IsUnit X.det) (hA:Aᵀ=A) (δ:ℝ) (i j:Fin n) :
    (∑ k, positiveWeight δ (normalMetric X A) k * (metricDirections X k i) * (metricDirections X k j))=A i j := by
  let B:E n→L[ℝ] E n→L[ℝ] ℝ :=
    (EuclideanSpace.proj i:E n→L[ℝ]ℝ).smulRight (EuclideanSpace.proj j:E n→L[ℝ]ℝ)
  have hN:(normalMetric X A)ᵀ=normalMetric X A:=normalMetric_symm hA
  have hSym (k l:Fin n):normalMetric X A k l=normalMetric X A l k:=by
    exact (congrFun (congrFun hN l) k)
  have H:=positiveDirection_trace (normalMetric X A) hSym δ
    (constantMetricDirections X coordinateVector) B
  rw [metric_direction_transform,normalMetric_reconstruction hX] at H
  have he (k l:Fin n):B (coordinateVector k) (coordinateVector l)=
      (if k=i then 1 else 0)*(if l=j then 1 else 0):=by
    change coordinateVector k i * coordinateVector l j=_
    simp [coordinateVector,EuclideanSpace.basisFun_apply,Pi.single_apply,eq_comm]
  simp_rw [he] at H
  have hsum:(∑ k:Fin n,∑ l:Fin n,A k l*((if k=i then 1 else 0)*(if l=j then 1 else 0)))=A i j:=by
    simp [mul_ite,ite_mul]
  rw [hsum] at H
  calc
    _=∑ k,positiveWeight δ (normalMetric X A) k * B (metricDirections X k) (metricDirections X k):=by
      apply Finset.sum_congr rfl
      intro k _
      change _=positiveWeight δ (normalMetric X A) k*((metricDirections X k i)*(metricDirections X k j))
      ring
    _=_:=H

variable {ι:Type*} [Fintype ι]

theorem directional_tensor_derivative (v:ι→E n) (φ:ι→E n→ℝ)
    (T:E n→Matrix (Fin n) (Fin n) ℝ) {x:E n}
    (hφ:∀ k,DifferentiableAt ℝ (φ k) x)
    (he:∀ i j,(fun y=>∑ k,φ k y*v k i*v k j)=ᶠ[𝓝 x] fun y=>T y i j) (j:Fin n) :
    (∑ k,fderiv ℝ (φ k) x (v k)*v k j)=
      ∑ i,fderiv ℝ (fun y=>T y i j) x (coordinateVector i) := by
  have heq (i:Fin n) :
      fderiv ℝ (fun y=>T y i j) x (coordinateVector i)=
        ∑ k,fderiv ℝ (φ k) x (coordinateVector i)*v k i*v k j := by
    rw [←(he i j).fderiv_eq]
    have Hd:HasFDerivAt (fun y=>∑ k,φ k y*v k i*v k j)
      (∑ k,(v k i*v k j)•fderiv ℝ (φ k) x) x:=by
      apply HasFDerivAt.fun_sum
      intro k _
      have H:=((hφ k).hasFDerivAt.mul_const (v k i)).mul_const (v k j)
      convert H using 1
      ext w
      simp [mul_assoc,mul_left_comm,mul_comm]
    rw [Hd.fderiv]
    simp [mul_assoc,mul_left_comm,mul_comm]
  simp_rw [heq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have H:=congrArg (fun w:E n=>fderiv ℝ (φ k) x w) ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v k))
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr] at H
  rw [←H,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem directional_linear_pairing_expand (v:ι→E n) (a:ι→ℝ) (L:E n→L[ℝ]ℝ) :
    (∑ k,a k*L (v k))=∑ j,L (coordinateVector j)*(∑ k,a k*v k j) := by
  have he (k:ι):L (v k)=∑ j,v k j*L (coordinateVector j):=by
    have H:=congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v k))
    simpa only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr] using H.symm
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _

  apply Finset.sum_congr rfl
  intro k _
  ring

end YauGap.Rotation
