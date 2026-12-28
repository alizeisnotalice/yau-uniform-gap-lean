module

public import YauGap.Limit.SupportedCompetitor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.Order.Floor.Defs

/-! # A genuine smooth quadratic dyadic partition in logarithmic radius -/

@[expose] public noncomputable section
open Filter Function Finset Set
open scoped BigOperators ContDiff Topology
namespace YauGap.Sampling

def actualDyadicRho (j:ℤ) (t:ℝ) : ℝ :=
  Real.sin ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ)+1))*
    Real.cos ((Real.pi/2)*Real.smoothTransition (t-(j:ℝ)))

def actualDyadicWide (j:ℤ) (t:ℝ) : ℝ :=
  Real.smoothTransition (2*(t-(j:ℝ)+2))*
    Real.smoothTransition (2*((j:ℝ)+2-t))

theorem actualDyadicRho_smooth (j:ℤ) : ContDiff ℝ ∞ (actualDyadicRho j) := by
  unfold actualDyadicRho
  fun_prop

theorem actualDyadicWide_smooth (j:ℤ) : ContDiff ℝ ∞ (actualDyadicWide j) := by
  unfold actualDyadicWide
  fun_prop

theorem actualDyadicRho_range (j:ℤ) (t:ℝ) : 0≤actualDyadicRho j t ∧ actualDyadicRho j t≤1 := by
  let u:=(Real.pi/2)*Real.smoothTransition (t-(j:ℝ)+1)
  let v:=(Real.pi/2)*Real.smoothTransition (t-(j:ℝ))
  have hπ:=Real.pi_pos
  have h0u:0≤u:=by dsimp [u];exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have h0v:0≤v:=by dsimp [v];exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hu:u≤Real.pi/2:=by dsimp [u];exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have hv:v≤Real.pi/2:=by dsimp [v];exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi h0u (by linarith)
  have hc:=Real.cos_nonneg_of_mem_Icc ⟨by linarith,hv⟩
  change 0≤Real.sin u*Real.cos v ∧ Real.sin u*Real.cos v≤1
  exact ⟨mul_nonneg hs hc,(mul_le_of_le_one_right hs (Real.cos_le_one _)).trans (Real.sin_le_one _)⟩

theorem actualDyadicWide_range (j:ℤ) (t:ℝ) : 0≤actualDyadicWide j t ∧ actualDyadicWide j t≤1 := by
  unfold actualDyadicWide
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem actualDyadicRho_zero {j:ℤ} {t:ℝ} (h:t≤(j:ℝ)-1 ∨ (j:ℝ)+1≤t) : actualDyadicRho j t=0 := by
  unfold actualDyadicRho
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t-(j:ℝ)+1≤0),mul_zero,Real.sin_zero,zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤t-(j:ℝ)),mul_one,Real.cos_pi_div_two,mul_zero]

theorem actualDyadicWide_zero {j:ℤ} {t:ℝ} (h:t≤(j:ℝ)-2 ∨ (j:ℝ)+2≤t) : actualDyadicWide j t=0 := by
  unfold actualDyadicWide
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*(t-(j:ℝ)+2)≤0),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*((j:ℝ)+2-t)≤0),mul_zero]

theorem actualDyadicWide_one {j:ℤ} {t:ℝ} (h₁:(j:ℝ)-3/2≤t) (h₂:t≤(j:ℝ)+3/2) :
    actualDyadicWide j t=1 := by
  unfold actualDyadicWide
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤2*(t-(j:ℝ)+2)),
    Real.smoothTransition.one_of_one_le (by linarith : 1≤2*((j:ℝ)+2-t)),one_mul]

theorem actualDyadicRho_pair {k:ℤ} {t:ℝ} (hk:(k:ℝ)≤t) (hkt:t≤(k:ℝ)+1) :
    actualDyadicRho k t^2+actualDyadicRho (k+1) t^2=1 := by
  unfold actualDyadicRho
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤t-(k:ℝ)+1),mul_one,Real.sin_pi_div_two,one_mul,
    Real.smoothTransition.zero_of_nonpos (by linarith : t-((k:ℝ)+1)≤0),mul_zero,Real.cos_zero,mul_one]
  rw [show t-((k:ℝ)+1)+1=t-(k:ℝ) by ring]
  exact Real.cos_sq_add_sin_sq _

theorem actualDyadicRho_nonzero_floor {j:ℤ} {t:ℝ} (h:actualDyadicRho j t≠0) :
    j=⌊t⌋ ∨ j=⌊t⌋+1 := by
  have h₁ : (j:ℝ)-1<t:=lt_of_not_ge (fun h' => h (actualDyadicRho_zero (Or.inl h')))
  have h₂ : t<(j:ℝ)+1:=lt_of_not_ge (fun h'=>h (actualDyadicRho_zero (Or.inr h')))
  have hfl:=Int.floor_le t
  have hfu:=Int.lt_floor_add_one t
  have hL : ⌊t⌋≤j:=by
    by_contra! he
    have he' : (j:ℝ)+1≤(⌊t⌋:ℝ):=by exact_mod_cast (show j+1≤⌊t⌋ by omega)
    linarith
  have hU : j≤⌊t⌋+1:=by
    by_contra! he
    have he' : (⌊t⌋:ℝ)+2≤(j:ℝ):=by exact_mod_cast (show ⌊t⌋+2≤j by omega)
    linarith
  omega

theorem actualDyadicWide_nonzero_floor {j:ℤ} {t:ℝ} (h:actualDyadicWide j t≠0) :
    j∈({⌊t⌋-1,⌊t⌋,⌊t⌋+1,⌊t⌋+2}:Finset ℤ) := by
  have h₁ : (j:ℝ)-2<t:=lt_of_not_ge (fun h' => h (actualDyadicWide_zero (Or.inl h')))
  have h₂ : t<(j:ℝ)+2:=lt_of_not_ge (fun h'=>h (actualDyadicWide_zero (Or.inr h')))
  have hfl:=Int.floor_le t
  have hfu:=Int.lt_floor_add_one t
  have hL : ⌊t⌋-1≤j:=by
    by_contra! he
    have he' : (j:ℝ)+2≤(⌊t⌋:ℝ):=by exact_mod_cast (show j+2≤⌊t⌋ by omega)
    linarith
  have hU : j≤⌊t⌋+2:=by
    by_contra! he
    have he' : (⌊t⌋:ℝ)+3≤(j:ℝ):=by exact_mod_cast (show ⌊t⌋+3≤j by omega)
    linarith
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem actualDyadicRho_square_sum (I:Finset ℤ) (t:ℝ) :
    ∑ j∈I,actualDyadicRho j t^2≤1 := by
  let k:=⌊t⌋
  let J:Finset ℤ:={k,k+1}
  have hzero (j:ℤ) (hj:j∉J) : actualDyadicRho j t^2=0 := by
    have hϕ:actualDyadicRho j t=0:=by
      by_contra he
      exact hj (by simpa [J,k] using actualDyadicRho_nonzero_floor he)
    simp [hϕ]
  have hp : ∑ j∈J,actualDyadicRho j t^2=1 := by
    simp only [J,sum_insert (show k∉({k+1}:Finset ℤ) by simp),sum_singleton]
    exact actualDyadicRho_pair (Int.floor_le t) (Int.lt_floor_add_one t).le
  calc
    _≤∑ j∈I∪J,actualDyadicRho j t^2:=sum_le_sum_of_subset_of_nonneg subset_union_left (fun j _ _=>sq_nonneg _)
    _=∑ j∈J,actualDyadicRho j t^2:= (sum_subset subset_union_right (fun j _ hj=>hzero j hj)).symm
    _=1:=hp

theorem actualDyadicRho_square_sum_eq (I:Finset ℤ) (t:ℝ)
    (h₁:⌊t⌋∈I) (h₂:⌊t⌋+1∈I) : ∑ j∈I,actualDyadicRho j t^2=1 := by
  let k:=⌊t⌋
  let J:Finset ℤ:={k,k+1}
  have hJI : J⊆I:=by intro j hj; simp only [J,Finset.mem_insert,Finset.mem_singleton] at hj;rcases hj with h|h <;> subst j <;> assumption
  have hp : ∑ j∈J,actualDyadicRho j t^2=1 := by
    simp only [J,sum_insert (show k∉({k+1}:Finset ℤ) by simp),sum_singleton]
    exact actualDyadicRho_pair (Int.floor_le t) (Int.lt_floor_add_one t).le
  refine le_antisymm (actualDyadicRho_square_sum I t) ?_
  rw [←hp]
  exact sum_le_sum_of_subset_of_nonneg hJI (fun j _ _=>sq_nonneg _)

theorem actualDyadicWide_overlap (I:Finset ℤ) (t:ℝ) :
    (I.filter (fun j=>actualDyadicWide j t≠0)).card≤4 := by
  classical
  let J:Finset ℤ:={⌊t⌋-1,⌊t⌋,⌊t⌋+1,⌊t⌋+2}
  have hSub:(I.filter (fun j=>actualDyadicWide j t≠0))⊆J:=by
    intro j hj;exact actualDyadicWide_nonzero_floor (mem_filter.mp hj).2
  exact (Finset.card_le_card hSub).trans (by
    dsimp [J]
    have h₁:=card_insert_le (a:=⌊t⌋-1) (s:=({⌊t⌋,⌊t⌋+1,⌊t⌋+2}:Finset ℤ))
    have h₂:=card_insert_le (a:=⌊t⌋) (s:=({⌊t⌋+1,⌊t⌋+2}:Finset ℤ))
    have h₃:=card_insert_le (a:=⌊t⌋+1) (s:=({⌊t⌋+2}:Finset ℤ))
    simp only [Finset.card_singleton] at h₃
    omega)

end YauGap.Sampling
