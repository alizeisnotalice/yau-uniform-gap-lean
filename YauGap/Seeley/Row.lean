module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Finite moment corrections for a smooth half-space extension

A row indexed by n modifies the n-th moment arbitrarily, leaves the
lower moments unchanged, and has small total variation at those orders.
-/

@[expose] public noncomputable section

open Finset Matrix Function

namespace YauGap.Seeley

variable {n m : ℕ}

def node (k : Fin (n+1)) : ℝ := (k.val : ℝ) + 1

theorem node_ge (k : Fin (n+1)) : 1 ≤ node k := by
  unfold node
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem node_injective (n : ℕ) : Injective (node (n := n)) := by
  intro j k h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

/-- Row of an inverse Vandermonde isolating order n. -/
def weight (k : Fin (n+1)) : ℝ := (vandermonde node)⁻¹ (Fin.last n) k

theorem weight_sum (hm : m ≤ n) :
    ∑ k : Fin (n+1), weight k * node k ^ m = if n = m then 1 else 0 := by
  have h : IsUnit (vandermonde (node (n := n))).det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (node_injective n))
  let j : Fin (n+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => A (Fin.last n) j)
    ((vandermonde node).nonsing_inv_mul h)
  simpa only [Matrix.mul_apply, vandermonde_apply, Matrix.one_apply, weight, Fin.ext_iff,
    Fin.val_last, j] using he

structure Row (n : ℕ) where
  coeff : Fin (n+1) → ℝ
  scale : Fin (n+1) → ℝ
  neg : ∀ k, scale k < 0

def Row.term (r : Row n) (m : ℕ) (k : Fin (n+1)) : ℝ :=
  r.coeff k * r.scale k ^ m

def Row.moment (r : Row n) (m : ℕ) : ℝ := ∑ k, r.term m k

def correction (n : ℕ) (t R : ℝ) (hr : 1 ≤ R) : Row n where
  coeff k := t * weight k / (-R)^n
  scale k := -R * node k
  neg k := mul_neg_of_neg_of_pos (by linarith) (lt_of_lt_of_le zero_lt_one (node_ge k))

theorem term_correction (t R : ℝ) (hr : 1 ≤ R) (hm : m ≤ n) (k : Fin (n+1)) :
    (correction n t R hr).term m k = t * weight k * node k ^ m / (-R)^(n-m) := by
  have h : -R ≠ 0 := by linarith
  simp only [Row.term, correction, mul_pow, pow_sub₀ _ h hm]
  field_simp

theorem moment_correction (t R : ℝ) (hr : 1 ≤ R) (hm : m ≤ n) :
    (correction n t R hr).moment m = if n = m then t else 0 := by
  simp only [Row.moment, term_correction t R hr hm, mul_assoc, ← Finset.sum_div,
    ← Finset.mul_sum, weight_sum hm]
  split_ifs with h
  · subst m
    simp
  · simp

def budget (n : ℕ) (t : ℝ) := ∑ k : Fin (n+1), |t * weight k| * node k ^ n

theorem row_bound (t R : ℝ) (hr : 1 ≤ R) (hm : m < n) :
    ∑ k, |(correction n t R hr).term m k| ≤ budget n t / R := by
  unfold budget
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  have hp := node_ge k
  have hr' := lt_of_lt_of_le zero_lt_one hr
  rw [term_correction t R hr hm.le, abs_div, abs_mul, abs_pow, abs_of_pos
    (lt_of_lt_of_le zero_lt_one hp), abs_pow, abs_neg, abs_of_pos hr']
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hm.le) (abs_nonneg _))
    (pow_nonneg hr'.le _)).trans
  exact div_le_div_of_nonneg_left (by positivity) hr' (le_self_pow₀ hr (Nat.sub_ne_zero_of_lt hm))

theorem exists_row (n : ℕ) (t : ℝ) :
    ∃ r : Row n, (∀ m ≤ n, r.moment m = if n = m then t else 0) ∧
      ∀ m < n, ∑ k, |r.term m k| ≤ (1/2 : ℝ)^n := by
  let R := max 1 (budget n t / (1/2 : ℝ)^n)
  have hr : 1 ≤ R := le_max_left _ _
  refine ⟨correction n t R hr, fun _ hm => moment_correction t R hr hm, fun _ hm => ?_⟩
  apply (row_bound t R hr hm).trans
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hr), mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (1/2 : ℝ)^n)).mp (le_max_right _ _)

def row (n : ℕ) (t : ℝ) := (exists_row n t).choose

theorem row_moment (t : ℝ) (hm : m ≤ n) :
    (row n t).moment m = if n = m then t else 0 :=
  (exists_row n t).choose_spec.1 m hm

theorem row_small (t : ℝ) (hm : m < n) :
    ∑ k, |(row n t).term m k| ≤ (1/2 : ℝ)^n :=
  (exists_row n t).choose_spec.2 m hm

end YauGap.Seeley
