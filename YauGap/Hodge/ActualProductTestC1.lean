module

public import YauGap.Rotation.ProjectorVariableActualC1Approx
public import YauGap.Hodge.ActualProductTestWeakApprox

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Smooth a fixed C¹ scalar with arbitrarily small uniform value and
first derivative error on the sphere. -/
theorem actualProduct_C1_smooth_scalar {f:V→ℝ}(hf:ContDiff ℝ 1 f) {ε:ℝ}(hε:0<ε):
    ∃g:V→ℝ,ContDiff ℝ ∞ g∧∀x∈unitSphere n,‖g x-f x‖≤ε∧
      ‖gradient (radialExtension g) x-gradient (radialExtension f) x‖≤2*ε:=by
  let e:V:=coordinateVector (0:Fin (n+2))
  have he:‖e‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one _
  let Y(x:V):V:=f x•e
  have hY:ContDiff ℝ 1 Y:=hf.smul contDiff_const
  obtain ⟨Z,hZ,hV,hD⟩:=projectorVariable_C1_approximation hY
  obtain ⟨j,hjV,hjD⟩:=((hV ε hε).and (hD ε hε)).exists
  let g(x:V):ℝ:=⟪e,Z j x⟫_ℝ
  have hg:ContDiff ℝ ∞ g:=contDiff_const.inner ℝ (hZ j)
  let T:V→L[ℝ] ℝ:=innerSL ℝ e
  have hT:‖T‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖⟪e,x⟫_ℝ‖≤1*‖x‖
    exact (norm_inner_le_norm _ _).trans_eq (by rw[he])
  have heq:T ∘ Y=f:=by funext x;change ⟪e,f x•e⟫_ℝ=f x;rw[real_inner_smul_right,real_inner_self_eq_norm_sq,he];ring
  have hgEq:T ∘ Z j=g:=rfl
  refine ⟨g,hg,?_⟩
  intro x hx
  have hΔ:‖fderiv ℝ g x-fderiv ℝ f x‖≤ε:=by
    have hDg:=T.hasFDerivAt.comp x ((hZ j).differentiable (by simp) x).hasFDerivAt
    have hDf:=T.hasFDerivAt.comp x (hY.differentiable_one x).hasFDerivAt
    rw[←hgEq,←heq,hDg.fderiv,hDf.fderiv,←comp_sub]
    exact (opNorm_comp_le T _).trans ((mul_le_mul hT (hjD x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hval:‖g x-f x‖≤ε:=by
    rw[←hgEq,←heq,Function.comp_apply,Function.comp_apply,←map_sub]
    exact (T.le_opNorm _).trans ((mul_le_mul hT (hjV x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  refine ⟨hval,?_⟩
  rw[gradient_radialExtension_eq_sphereProjectedGradient hx ((hg.differentiable (by simp) x)),
    gradient_radialExtension_eq_sphereProjectedGradient hx (hf.differentiable_one x)]
  unfold sphereProjectedGradient
  have heq(z:V):roundProjection x z=sphereTangentProjection x z:=by rw[roundProjection,sphereTangentProjection_apply,real_inner_comm x z]
  rw[heq,heq,←map_sub,←heq]
  refine (projectorVariable_roundProjection_norm hx _).trans ?_
  unfold gradient
  rw[←map_sub,LinearIsometryEquiv.norm_map]
  linarith

end YauGap.Hodge
