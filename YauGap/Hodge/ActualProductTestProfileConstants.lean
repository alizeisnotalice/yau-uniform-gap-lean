module
public import YauGap.Hodge.ActualProductTestMainPairPhysical
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge

theorem actualProduct_profile_truncated_lip {f:ℝ→ℝ}(hf:Differentiable ℝ f)
    {B:ℝ}(hB:0≤B)(h0:∀u,|f u|≤B)(h1:∀u,|deriv f u|≤B)
    (v u:ℝ):|f v-f u|≤(2*B)*min 1 |v-u|:=by
  have hLip:|f v-f u|≤B*|v-u|:=by
    simpa only[Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (s:=(univ:Set ℝ))
        (fun u _=>hf u) (fun u _=>by simpa only[Real.norm_eq_abs] using h1 u)
        convex_univ (mem_univ u) (mem_univ v))
  have hfar:|f v-f u|≤2*B:=by
    refine (abs_sub _ _).trans ?_
    linarith only[h0 v,h0 u]
  by_cases h:|v-u|≤1
  · rw[min_eq_right h]
    exact hLip.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · rw[min_eq_left (le_of_not_ge h),mul_one]
    exact hfar

theorem actualProduct_single_profile_constants {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hSupp:HasCompactSupport φ):
    ∃L:ℝ,0≤L∧(∀u,|deriv φ u|≤L)∧(∀u,|deriv (deriv φ) u|≤L)∧
      (∀v u,|deriv φ v-deriv φ u|≤L*min 1 |v-u|)∧
      (∀v u,|deriv (deriv φ) v-deriv (deriv φ) u|≤L*min 1 |v-u|):=by
  have h₁:ContDiff ℝ ∞ (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2
  have h₂:ContDiff ℝ ∞ (deriv (deriv φ)):=(contDiff_infty_iff_deriv.mp h₁).2
  have h₃:ContDiff ℝ ∞ (deriv (deriv (deriv φ))):=(contDiff_infty_iff_deriv.mp h₂).2
  obtain ⟨A,hA⟩:=h₁.continuous.bounded_above_of_compact_support hSupp.deriv
  obtain ⟨B,hB⟩:=h₂.continuous.bounded_above_of_compact_support hSupp.deriv.deriv
  obtain ⟨D,hD⟩:=h₃.continuous.bounded_above_of_compact_support hSupp.deriv.deriv.deriv
  let R:=max 0 (max A (max B D))
  have hR:0≤R:=le_max_left _ _
  have hA'(u:ℝ):|deriv φ u|≤R:=by rw[←Real.norm_eq_abs];exact (hA u).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB'(u:ℝ):|deriv (deriv φ) u|≤R:=by rw[←Real.norm_eq_abs];exact (hB u).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD'(u:ℝ):|deriv (deriv (deriv φ)) u|≤R:=by rw[←Real.norm_eq_abs];exact (hD u).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨2*R,by positivity,fun u=>(hA' u).trans (by linarith),fun u=>(hB' u).trans (by linarith),?_,?_⟩
  · exact actualProduct_profile_truncated_lip (h₁.differentiable (by simp)) hR hA' hB'
  · exact actualProduct_profile_truncated_lip (h₂.differentiable (by simp)) hR hB' hD'

theorem actualProduct_fixed_profile_constants {J:Type*}[Fintype J](φ:J→ℝ→ℝ)
    (hφ:∀j,ContDiff ℝ ∞ (φ j))(hSupp:∀j,HasCompactSupport (φ j)):
    ∃L:ℝ,0≤L∧(∀j u,|deriv (φ j) u|≤L)∧(∀j u,|deriv (deriv (φ j)) u|≤L)∧
      (∀j v u,|deriv (φ j) v-deriv (φ j) u|≤L*min 1 |v-u|)∧
      (∀j v u,|deriv (deriv (φ j)) v-deriv (deriv (φ j)) u|≤L*min 1 |v-u|):=by
  classical
  choose L hL h1 h2 h3 h4 using fun j=>actualProduct_single_profile_constants (hφ j) (hSupp j)
  let B:=∑j,L j
  have hB:0≤B:=sum_nonneg fun j _=>hL j
  have hLe(j:J):L j≤B:=single_le_sum (fun k _=>hL k) (mem_univ j)
  exact ⟨B,hB,fun j u=>(h1 j u).trans (hLe j),fun j u=>(h2 j u).trans (hLe j),
    fun j v u=>(h3 j v u).trans (mul_le_mul_of_nonneg_right (hLe j) (le_min zero_le_one (abs_nonneg _))),
    fun j v u=>(h4 j v u).trans (mul_le_mul_of_nonneg_right (hLe j) (le_min zero_le_one (abs_nonneg _)))⟩

end YauGap.Hodge
