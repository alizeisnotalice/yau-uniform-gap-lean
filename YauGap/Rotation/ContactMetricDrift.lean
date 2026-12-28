module

public import YauGap.Rotation.ContactChartDivergence

/-! The coefficient derivative of the true metric volume form is the
negative contracted Christoffel drift. We test the previously established
actual chart divergence with coordinate-linear functions, avoiding a
second inverse-matrix differentiation argument. -/
@[expose] public noncomputable section
open YauGap Geometry Set Filter Matrix
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))} {O:Set (E n)}
  {X:E n→E (n+2)} {x:E n}

def chartDrift (X:E n→E (n+2)) (x:E n) : E n :=
  tangentCoordinate X x (contract X x X)

def chartMetricDensity (X:E n→E (n+2)) (x:E n) : Matrix (Fin n) (Fin n) ℝ :=
  Area.jacobian X x • (metric X x)⁻¹

theorem chartMetricDensity_smoothAt (hX:Patch M O X) (hx:x∈O) (i j:Fin n) :
    ContDiffAt ℝ ∞ (fun y=>chartMetricDensity X y i j) x :=
  (Green.smooth_jacobian hX hx).mul (Green.smooth_inverse_metric_entry hX hx i j)

theorem chartGradCoeffs_coordinate_val (X:E n→E (n+2)) (j i:Fin n) (y:E n) :
    chartGradCoeffs X (EuclideanSpace.proj j) y i=(metric X y)⁻¹ i j := by
  unfold chartGradCoeffs
  have he (k:Fin n) : (fderiv ℝ (EuclideanSpace.proj j) y (coordinateVector k))=
      if k=j then 1 else 0 := by
    rw [(EuclideanSpace.proj j:E n→L[ℝ]ℝ).fderiv]
    by_cases h:k=j
    · subst k;simp [coordinateVector,EuclideanSpace.basisFun_apply]
    · simp [coordinateVector,EuclideanSpace.basisFun_apply,h,Ne.symm h]
  simp_rw [he]
  simp [Matrix.mulVec, dotProduct,coordinateVector,EuclideanSpace.basisFun_apply,
       PiLp.smul_apply, WithLp.ofLp_sum,Pi.single_apply,eq_comm]

theorem chartLaplacian_coordinate (X:E n→E (n+2)) (j:Fin n) (x:E n) :
    localLaplacian X (EuclideanSpace.proj j) x= -(chartDrift X x j) := by
  have he:fderiv ℝ (EuclideanSpace.proj j:E n→ℝ)=fun _=>(EuclideanSpace.proj j:E n→L[ℝ]ℝ):=by
    funext y
    exact (EuclideanSpace.proj j:E n→L[ℝ]ℝ).fderiv
  unfold localLaplacian localSecond
  simp_rw [he]
  have h0:fderiv ℝ (fun _:E n=>(EuclideanSpace.proj j:E n→L[ℝ]ℝ)) x=0:=
    (hasFDerivAt_const (𝕜:=ℝ) (c:=(EuclideanSpace.proj j:E n→L[ℝ]ℝ)) (x:=x)).fderiv
  rw [h0]
  simp only [zero_apply,metricTrace,smul_zero,Finset.sum_const_zero,zero_sub]
  rfl

theorem chartMetricDensity_derivative_column (hX:Patch M O X) (hx:x∈O) (j:Fin n) :
    (∑ i, fderiv ℝ (fun y=>chartMetricDensity X y i j) x (coordinateVector i))=
      -Area.jacobian X x*chartDrift X x j := by
  let f : E n→L[ℝ]ℝ := EuclideanSpace.proj j
  have H:=chartDivergence_weightedPullback hX hx
    (show ContDiffAt ℝ 2 (f:E n→ℝ) x from f.contDiff.contDiffAt)
  rw [show (f:E n→ℝ)=EuclideanSpace.proj j from rfl,chartLaplacian_coordinate] at H
  unfold Green.euclideanDivergence at H
  have he (i:Fin n) :
    fderiv ℝ (fun y=>Area.jacobian X y•chartGradCoeffs X (EuclideanSpace.proj j) y) x (coordinateVector i) i=
      fderiv ℝ (fun y=>chartMetricDensity X y i j) x (coordinateVector i) := by
    let W (y:E n):E n:=Area.jacobian X y•chartGradCoeffs X (EuclideanSpace.proj j) y
    have hw:DifferentiableAt ℝ W x:=
      ((Green.smooth_jacobian hX hx).differentiableAt (by simp)).smul
        ((chartGradCoeffs_smoothAt hX hx (show ContDiffAt ℝ 2 ((EuclideanSpace.proj j):E n→ℝ) x from
          (EuclideanSpace.proj j:E n→L[ℝ]ℝ).contDiff.contDiffAt)).differentiableAt (by simp))
    have heq:(EuclideanSpace.proj i) ∘ W=fun y=>chartMetricDensity X y i j:=by
      funext y
      change Area.jacobian X y*chartGradCoeffs X (EuclideanSpace.proj j) y i=_
      rw [chartGradCoeffs_coordinate_val];rfl
    rw [←heq,(EuclideanSpace.proj i).fderiv_comp_left hw]
    rfl
  simp_rw [he] at H
  linarith

end YauGap.Rotation
