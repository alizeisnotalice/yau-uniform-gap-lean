module
public import YauGap.Rotation.IncrementScalarTestIdentity
public import YauGap.Limit.ActualIncrementDivergenceColumns

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1500000

theorem increment_scalarDivTest_smooth {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V):
    ContDiff ℝ ∞ (incrementScalarDivTest b e):=by
  have hG:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun z=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  exact ((innerSL ℝ e).contDiff.comp hG).sub
    (contDiff_const.mul ((innerSL ℝ e).contDiff.mul hb))

theorem increment_scalarDivTest_grad {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V){q:V}(hq:‖q‖=1):
    roundGradient (incrementScalarDivTest b e) q=
      covariantDerivative (gradient b) q e-((n:ℝ)*⟪e,q⟫_ℝ) • roundGradient b q-
      (((n:ℝ)-1)*b q) • roundProjection q e:=by
  have hY:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun z=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  have hE:ContDiff ℝ ∞ (fun y:V=>⟪e,y⟫_ℝ):=(innerSL ℝ e).contDiff
  have hF:ContDiff ℝ ∞ (fun y:V=>⟪e,roundGradient b y⟫_ℝ):=(innerSL ℝ e).contDiff.comp hY
  have hTe:covariantDerivative (gradient b) q (roundProjection q e)=covariantDerivative (gradient b) q e:=by
    rw [roundProjection,map_sub,map_smul,covariantDerivative_position,smul_zero,sub_zero]
  unfold incrementScalarDivTest
  rw [show roundGradient (fun y=>⟪e,roundGradient b y⟫_ℝ-((n:ℝ)-1)*(⟪e,y⟫_ℝ*b y)) q=
      roundGradient (fun y=>⟪e,roundGradient b y⟫_ℝ) q-
      ((n:ℝ)-1) • roundGradient (fun y=>⟪e,y⟫_ℝ*b y) q from by
        simpa only [sub_eq_add_neg,neg_mul,neg_smul] using congrFun
          (increment_roundGradient_add_mul (hF.differentiable (by simp)) ((hE.mul hb).differentiable (by simp)) (-((n:ℝ)-1))) q]
  rw [increment_gradient_component hb e hq,hTe,local_roundGradient_mul (hE.differentiable (by simp)) (hb.differentiable (by simp))]
  simp only [increment_projected_linear]
  module

theorem increment_scalarDivTest_point_budget {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V)(he:‖e‖≤1)
    {q:V}(hq:‖q‖=1):
    ‖incrementScalarDivTest b e q‖^2≤
      2*(‖roundGradient b q‖^2+((n:ℝ)-1)^2*‖b q‖^2) ∧
    ‖roundGradient (incrementScalarDivTest b e) q‖^2≤
      3*(‖actualTensorColumnCLM e‖^2*‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+
          (n:ℝ)^2*‖roundGradient b q‖^2+4*((n:ℝ)-1)^2*‖b q‖^2):=by
  let g:=roundGradient b q
  let T:=covariantDerivative (gradient b) q
  have hi:|⟪e,q⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans (by rw [hq,mul_one];exact he)
  have hg:‖⟪e,g⟫_ℝ‖≤‖g‖:=by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  have h₁:‖incrementScalarDivTest b e q‖≤‖g‖+|((n:ℝ)-1)| *‖b q‖:=by
    unfold incrementScalarDivTest
    refine (norm_sub_le _ _).trans (add_le_add hg ?_)
    simp only [norm_mul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_of_le_one_left (abs_nonneg _) hi
  have hP:‖roundProjection q e‖≤2:=by
    unfold roundProjection
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,hq,mul_one]
    linarith only [he,hi]
  have hT:‖T e‖≤‖actualTensorColumnCLM e‖*‖covariantCoordinates T‖:=by
    rw [←actualTensorColumnCLM_coords T e]
    exact (actualTensorColumnCLM e).le_opNorm _
  have h₂:‖roundGradient (incrementScalarDivTest b e) q‖≤
      ‖actualTensorColumnCLM e‖*‖covariantCoordinates T‖+(n:ℝ)*‖g‖+2*|((n:ℝ)-1)| *‖b q‖:=by
    rw [increment_scalarDivTest_grad hb e hq]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hT ?_)) ?_)
    · rw [norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),Real.norm_eq_abs]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hi) (Nat.cast_nonneg _)
    · rw [norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      calc
        _≤|((n:ℝ)-1)| *|b q| *2:=mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _=_:=by ring
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    rw [←sq_abs ((n:ℝ)-1)]
    nlinarith only [sq_nonneg (‖g‖-|((n:ℝ)-1)| *‖b q‖)]
  · refine (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans ?_
    let A:=‖actualTensorColumnCLM e‖*‖covariantCoordinates T‖
    let B:ℝ:=(n:ℝ)*‖g‖
    let D:=2*|((n:ℝ)-1)| *‖b q‖
    have heq:3*(A^2+B^2+D^2)=
        3*(‖actualTensorColumnCLM e‖^2*‖covariantCoordinates T‖^2+
          (n:ℝ)^2*‖g‖^2+4*((n:ℝ)-1)^2*‖b q‖^2):=by
      dsimp [A,B,D];rw [←sq_abs ((n:ℝ)-1)];ring
    rw [←heq]
    change (A+B+D)^2≤3*(A^2+B^2+D^2)
    nlinarith only [sq_nonneg (A-B),sq_nonneg (A-D),sq_nonneg (B-D)]

end YauGap.Rotation
