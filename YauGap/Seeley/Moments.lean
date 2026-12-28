module

public import YauGap.Seeley.Row
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # A signed sum on the negative axis representing evaluation at one on polynomials -/

@[expose] public noncomputable section

open Filter Finset
open scoped Topology

namespace YauGap.Seeley

/-- All moments after the first n corrections. -/
def moments : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun m => moments n m + (row n (1 - moments n n)).moment m

def block (n : ℕ) : Row n := row n (1 - moments n n)

theorem moments_eq (N m : ℕ) :
    ∑ n ∈ range N, (block n).moment m = moments N m := by
  induction N with
  | zero => simp [moments]
  | succ n ih => rw [sum_range_succ, ih]; rfl

theorem moments_one (m N : ℕ) (hm : m < N) : moments N m = 1 := by
  induction N with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ n ih =>
    have h := Nat.le_of_lt_succ hm
    simp only [moments, row_moment _ h]
    split_ifs with he
    · subst m
      ring
    · rw [add_zero, ih (lt_of_le_of_ne h (Ne.symm he))]

abbrev Index := Σ n : ℕ, Fin (n+1)

def scale (j : Index) : ℝ := (block j.1).scale j.2

theorem scale_neg (j : Index) : scale j < 0 := (block j.1).neg j.2

def coeff (m : ℕ) (j : Index) : ℝ := (block j.1).term m j.2

theorem coeff_succ (m : ℕ) (j : Index) : coeff (m+1) j = coeff m j * scale j := by
  simp only [coeff, Row.term, scale, pow_succ, mul_assoc]

theorem coeff_summable (m : ℕ) : Summable (coeff m) := by
  apply Summable.of_norm
  refine (summable_sigma_of_nonneg (fun j : Index => norm_nonneg (coeff m j))).mpr
    ⟨fun _ => Summable.of_finite, ?_⟩
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)) ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  rw [tsum_fintype, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  simp only [Real.norm_eq_abs]
  exact row_small (1 - moments n n) hn

theorem coeff_tsum (m : ℕ) : ∑' j, coeff m j = 1 := by
  have h := coeff_summable m
  rw [h.tsum_sigma]
  apply tendsto_nhds_unique h.sigma.hasSum.tendsto_sum_nat
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop m] with N hN
  simp only [tsum_fintype]
  exact ((moments_eq N m).trans (moments_one m N hN)).symm

theorem coeff_hasSum (m : ℕ) : HasSum (coeff m) 1 :=
  (coeff_tsum m) ▸ (coeff_summable m).hasSum

end YauGap.Seeley
