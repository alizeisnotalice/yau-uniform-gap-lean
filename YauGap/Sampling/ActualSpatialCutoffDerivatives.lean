module

public import YauGap.Sampling.ActualSpatialCutoffDyadic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section
open Filter Function Finset Set
open scoped BigOperators ContDiff Topology
namespace YauGap.Sampling

theorem actualDyadicRho_deriv (j:ℤ) (t:ℝ) :
    deriv (actualDyadicRho j) t=
      ((Real.pi/2)*deriv Real.smoothTransition (t-(j:ℝ)+1)*
        Real.cos ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ)+1)))*
        Real.cos ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ)))+
      Real.sin ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ)+1))*
        (-(Real.sin ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ))))*
        ((Real.pi/2)*deriv Real.smoothTransition (t-(j:ℝ)))) := by
  let S:=Real.smoothTransition
  have hu := ((hasDerivAt_id t).sub_const (j:ℝ)).add_const 1
  have hv := (hasDerivAt_id t).sub_const (j:ℝ)
  have h₁ := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp t hu).const_mul (Real.pi/2)
  have h₂ := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp t hv).const_mul (Real.pi/2)
  have he:HasDerivAt (actualDyadicRho j) _ t:=h₁.sin.mul h₂.cos
  rw [he.deriv]
  dsimp only [Function.comp_apply,id_eq]
  ring

theorem actualDyadicWide_deriv (j:ℤ) (t:ℝ) :
    deriv (actualDyadicWide j) t=
      (2*deriv Real.smoothTransition (2*(t-(j:ℝ)+2)))*
        Real.smoothTransition (2*((j:ℝ)+2-t))-
      Real.smoothTransition (2*(t-(j:ℝ)+2))*
        (2*deriv Real.smoothTransition (2*((j:ℝ)+2-t))) := by
  let S:=Real.smoothTransition
  have hu:=(((hasDerivAt_id t).sub_const (j:ℝ)).add_const 2).const_mul (2:ℝ)
  have hv:=((hasDerivAt_const t ((j:ℝ)+2)).sub (hasDerivAt_id t)).const_mul (2:ℝ)
  have h₁:=(((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp t hu)
  have h₂:=(((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp t hv)
  have he:HasDerivAt (actualDyadicWide j) _ t:=h₁.mul h₂
  rw [he.deriv]
  dsimp [S]
  ring

theorem actualDyadic_deriv_uniform :
    ∃ C:ℝ,0<C ∧ ∀ j:ℤ,∀t:ℝ,|deriv (actualDyadicRho j) t|≤C ∧ |deriv (actualDyadicWide j) t|≤C := by
  obtain ⟨D,hD,hST⟩:=YauGap.Limit.smoothTransition_global_derivative
  let C:=(Real.pi+4)*D
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro j t
  constructor
  · rw [actualDyadicRho_deriv]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg,abs_of_nonneg (half_pos Real.pi_pos).le]
    have hA: Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ)+1)| * 
        |Real.cos (Real.pi/2*Real.smoothTransition (t-(j:ℝ)+1))| * 
        |Real.cos (Real.pi/2*Real.smoothTransition (t-(j:ℝ)))|≤Real.pi/2*D:=by
      calc
        _≤Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ)+1)| * 
          |Real.cos (Real.pi/2*Real.smoothTransition (t-(j:ℝ)+1))|:=
          mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _≤Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ)+1)|:=
          mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _≤_:=mul_le_mul_of_nonneg_left (hST _) (by positivity)
    have hB: |Real.sin (Real.pi/2*Real.smoothTransition (t-(j:ℝ)+1))| * 
        (|Real.sin (Real.pi/2*Real.smoothTransition (t-(j:ℝ)))| * 
        (Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ))|))≤Real.pi/2*D:=by
      calc
        _≤|Real.sin (Real.pi/2*Real.smoothTransition (t-(j:ℝ)))| * 
          (Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ))|):=
          mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
        _≤Real.pi/2*|deriv Real.smoothTransition (t-(j:ℝ))|:=
          mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
        _≤_:=mul_le_mul_of_nonneg_left (hST _) (by positivity)
    dsimp [C]
    linarith [hA,hB]
  · rw [actualDyadicWide_deriv]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have hA:2*|deriv Real.smoothTransition (2*(t-(j:ℝ)+2))| * 
        Real.smoothTransition (2*((j:ℝ)+2-t))≤2*D:=
      (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans
        (mul_le_mul_of_nonneg_left (hST _) (by norm_num))
    have hB:Real.smoothTransition (2*(t-(j:ℝ)+2))*
        (2*|deriv Real.smoothTransition (2*((j:ℝ)+2-t))|)≤2*D:=
      (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
        (mul_le_mul_of_nonneg_left (hST _) (by norm_num))
    dsimp [C]
    nlinarith [hA,hB,mul_pos Real.pi_pos hD]

theorem actualDyadicRho_deriv_zero {j:ℤ} {t:ℝ} (h:actualDyadicRho j t=0) :
    deriv (actualDyadicRho j) t=0 := by
  exact (show IsLocalMin (actualDyadicRho j) t from Filter.Eventually.of_forall (fun y=>by
    rw [h];exact (actualDyadicRho_range j y).1)).deriv_eq_zero

theorem actualDyadicWide_deriv_zero {j:ℤ} {t:ℝ} (h:actualDyadicWide j t=0) :
    deriv (actualDyadicWide j) t=0 := by
  exact (show IsLocalMin (actualDyadicWide j) t from Filter.Eventually.of_forall (fun y=>by
    rw [h];exact (actualDyadicWide_range j y).1)).deriv_eq_zero

/-- Uniform square derivative sums, including zero derivative at a
vanishing factor. The bound does not depend on the number of scales. -/
theorem actualDyadic_deriv_square_sums :
    ∃ C:ℝ,0<C ∧ ∀(I:Finset ℤ)(t:ℝ),
      (∑ j∈I,deriv (actualDyadicRho j) t^2)≤C ∧
      (∑ j∈I,deriv (actualDyadicWide j) t^2)≤C := by
  obtain ⟨D,hD,hDeriv⟩:=actualDyadic_deriv_uniform
  refine ⟨4*D^2,by positivity,?_⟩
  intro I t
  classical
  let J:=I.filter (fun j=>actualDyadicWide j t≠0)
  have hJ:J.card≤4:=actualDyadicWide_overlap I t
  have hz (j:ℤ) (hj:j∈I) (h:j∉J) : actualDyadicWide j t=0 := by
    by_contra he
    exact h (mem_filter.mpr ⟨hj,he⟩)
  constructor
  · have hz' (j:ℤ) (hj:j∈I) (h:j∉J):actualDyadicRho j t=0:=by
      by_contra he
      have h1:(j:ℝ)-1<t:=lt_of_not_ge (fun h'=>he (actualDyadicRho_zero (Or.inl h')))
      have h2:t<(j:ℝ)+1:=lt_of_not_ge (fun h'=>he (actualDyadicRho_zero (Or.inr h')))
      have hWide:=actualDyadicWide_one (j:=j) (t:=t) (by linarith) (by linarith)
      rw [hz j hj h] at hWide
      norm_num at hWide
    rw [←sum_subset (filter_subset _ _) (fun j hj h=>by
      rw [actualDyadicRho_deriv_zero (hz' j hj h),zero_pow (by norm_num : 2≠0)])]
    change (∑ j∈J,_)≤_
    calc
      _≤∑ _j∈J,D^2:=sum_le_sum (fun j _=>by
        rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hDeriv j t).1 2)
      _=(J.card:ℝ)*D^2:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (sq_nonneg _)
  · rw [←sum_subset (filter_subset _ _) (fun j hj h=>by
      rw [actualDyadicWide_deriv_zero (hz j hj h),zero_pow (by norm_num : 2≠0)])]
    change (∑ j∈J,_)≤_
    calc
      _≤∑ _j∈J,D^2:=sum_le_sum (fun j _=>by
        rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hDeriv j t).2 2)
      _=(J.card:ℝ)*D^2:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (sq_nonneg _)

end YauGap.Sampling
