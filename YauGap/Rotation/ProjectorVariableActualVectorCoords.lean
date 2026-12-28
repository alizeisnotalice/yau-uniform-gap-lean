module

public import YauGap.Rotation.ProjectorVariableActualChartPull
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Reassemble the actual smoothed coordinates in the canonical orthonormal
ambient frame. No additional unknown extension or arbitrary interpolant. -/
def projectorVariableCoordinateVector (z:Fin (n+2) → V → ℝ) (q:V):V:=
  ∑ i,z i q • coordinateVector i

theorem projectorVariable_coordinateVector_smooth {z:Fin (n+2) → V → ℝ}
    (hz:∀i,ContDiff ℝ ∞ (z i)) : ContDiff ℝ ∞ (projectorVariableCoordinateVector z):=
  ContDiff.sum fun i _=>(hz i).smul contDiff_const

theorem projectorVariable_coordinateVector_norm_sq (z:Fin (n+2) → V → ℝ) (q:V):
    ‖projectorVariableCoordinateVector z q‖^2=∑ i,(z i q)^2:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he:projectorVariableCoordinateVector z q=b.repr.symm (WithLp.toLp 2 (fun i=>z i q)):=by
    unfold projectorVariableCoordinateVector
    have hh:=b.sum_repr_symm (WithLp.toLp 2 (fun i=>z i q))
    change (∑ i,z i q • coordinateVector i)=_ at hh
    exact hh
  rw [he,LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq]

theorem projectorVariable_coordinateVector_error {Y:V → V} {q:V} (hq:‖q‖=1)
    (z:Fin (n+2) → V → ℝ):
    ‖projectorVariableCoordinateVector z q-radialTangentField Y q‖^2=
      ∑ i,(z i q-tangentComponent Y i q)^2:=by
  have h:radialTangentField Y q=projectorVariableCoordinateVector (tangentComponent Y) q:=by
    unfold projectorVariableCoordinateVector
    simp_rw [tangentComponent_eq Y _ hq]
    exact ((EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr' _).symm
  rw [h,show projectorVariableCoordinateVector z q-projectorVariableCoordinateVector (tangentComponent Y) q =
      projectorVariableCoordinateVector (fun i q=>z i q-tangentComponent Y i q) q from by
      unfold projectorVariableCoordinateVector
      simp_rw [sub_smul,Finset.sum_sub_distrib]]
  exact projectorVariable_coordinateVector_norm_sq _ _

theorem projectorVariable_coordinateVector_fderiv_sq {z:Fin (n+2) → V → ℝ}
    (hz:∀i,ContDiff ℝ ∞ (z i)) (q:V):
    ‖fderiv ℝ (projectorVariableCoordinateVector z) q‖^2≤(n+2:ℝ)*∑ i,‖fderiv ℝ (z i) q‖^2:=by
  let D (i:Fin (n+2)):=fderiv ℝ (fun q=>z i q • (coordinateVector i:V)) q
  have hDnorm i:‖D i‖≤‖fderiv ℝ (z i) q‖:=by
    have h:=((hz i).differentiable (by simp) q).hasFDerivAt.smul_const (coordinateVector i:V)
    rw [show D i=_ from h.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [ContinuousLinearMap.smulRight_apply,norm_smul]
    have hi:‖(coordinateVector i:V)‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
    rw [hi,mul_one]
    exact ContinuousLinearMap.le_opNorm _ _
  have hEq:fderiv ℝ (projectorVariableCoordinateVector z) q=∑ i,D i:=by
    unfold projectorVariableCoordinateVector
    exact fderiv_fun_sum (fun i _=>((hz i).smul contDiff_const).differentiable (by simp) q)
  rw [hEq]
  have hh:‖∑ i,D i‖≤∑ i,‖fderiv ℝ (z i) q‖:=(norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>hDnorm i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by
    simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i:Fin (n+2)=>‖fderiv ℝ (z i) q‖))

end YauGap.Rotation
