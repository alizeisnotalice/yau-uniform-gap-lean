module

public import YauGap.Hodge.PoissonFullTensorDivergence

@[expose] public noncomputable section
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Set Metric Filter Function MeasureTheory
open YauGap.Geometry YauGap.Rotation

namespace YauGap.Hodge

variable {n : ℕ}
local notation "V" => LocalAmbient n

theorem poissonTensor_rotate_smooth (g:V≃ₗᵢ[ℝ]V) {H:V→V→L[ℝ]V}
    (hH:ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (rotateTensor g H) := by
  have he : rotateTensor g H=fun q=>
      g.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((H (g.symm q)).comp g.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext q
    ext w
    rfl
  rw [he]
  exact contDiff_const.clm_comp ((hH.comp g.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).clm_comp contDiff_const)

theorem poissonTensor_trace_conjugate (g:V≃ₗᵢ[ℝ]V) (A:V→L[ℝ]V) :
    traceCLM n (g.conjStarAlgEquiv A)=traceCLM n A := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [traceCLM_apply,traceCLM_apply,LinearMap.trace_eq_sum_inner _ (b.map g),LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  simp only [OrthonormalBasis.map_apply,ContinuousLinearMap.coe_coe,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,g.symm_apply_apply,g.inner_map_map]

theorem poissonTensorDivRow_rotate (g:V≃ₗᵢ[ℝ]V) {H:V→V→L[ℝ]V}
    (hH:ContDiff ℝ ∞ H) (q u v:V) (hq:‖q‖=1) :
    poissonTensorDivRow (rotateTensor g H) (g q) (g u) (g v)=g (poissonTensorDivRow H q u v) := by
  have hq0 : g q≠0 := by
    intro he
    have hh := g.norm_map q
    rw [he,norm_zero,hq] at hh
    norm_num at hh
  have hcol : (fun y=>rotateTensor g H y (g v))=rotateVector g (fun y=>H y v) := by
    funext y
    simp only [rotateTensor,rotateVector,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,g.symm_apply_apply]
  have hconst : (fun _ : V=>g u)=rotateVector g (fun _ : V=>u) := rfl
  unfold poissonTensorDivRow
  rw [hcol,hconst,covariantDerivative_rotate g (hH.clm_apply contDiff_const) hq0,
    covariantDerivative_rotate g contDiff_const hq0,radialTangentField_rotate,sphereTangentProjection_rotation]
  simp only [rotateTensor,rotateVector,g.symm_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,poissonTensor_trace_conjugate,map_add,map_smul]

/-- Actual orthogonal covariance of the intrinsic projected tensor divergence. -/
theorem poissonFullTensorDiv_rotate (g:V≃ₗᵢ[ℝ]V) {H:V→V→L[ℝ]V}
    (hH:ContDiff ℝ ∞ H) (q:V) (hq:‖q‖=1) :
    poissonFullTensorDiv (rotateTensor g H) (g q)=g (poissonFullTensorDiv H q) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [←poissonTensorDivBasis_eq (b.map g) (poissonTensor_rotate_smooth g hH)
    (show ‖g q‖=1 by rw [g.norm_map,hq])]
  change (∑ i,poissonTensorDivRow (rotateTensor g H) (g q) ((b.map g) i) ((b.map g) i))=
    g (∑ i,poissonTensorDivRow H q (b i) (b i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [OrthonormalBasis.map_apply]
  exact poissonTensorDivRow_rotate g hH q (b i) (b i) hq

end YauGap.Hodge
