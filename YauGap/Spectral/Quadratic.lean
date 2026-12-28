module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Spectral

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The defect of a vector for a real bilinear form. -/
def defect (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (u : H) : ℝ := B u u

theorem defect_nonneg (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hB : ∀ u, 0 ≤ B u u) (u : H) : 0 ≤ defect B u := hB u

theorem defect_smul (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (c : ℝ) (u : H) :
    defect B (c • u) = c ^ 2 * defect B u := by
  simp [defect, pow_two, mul_assoc]

theorem defect_add (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u) (u v : H) :
    defect B (u + v) = defect B u + defect B v + 2 * B u v := by
  simp only [defect, map_add, LinearMap.add_apply]
  rw [hSymm v u]
  ring

theorem resolvent_defect_split (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u) (P R : H →ₗ[ℝ] H)
    (hSplit : ∀ u, P u + R u = u) (u : H) :
    defect B u = defect B (P u) + defect B (R u) + 2 * B (P u) (R u) := by
  rw [← defect_add B hSymm, hSplit]

/-- Reilly's nonnegative cross term makes both factors contract the defect. -/
theorem resolvent_defect_contract (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u) (hB : ∀ u, 0 ≤ B u u)
    (P R : H →ₗ[ℝ] H) (hSplit : ∀ u, P u + R u = u)
    (hCross : ∀ u, 0 ≤ B (P u) (R u)) (u : H) :
    defect B (P u) ≤ defect B u ∧ defect B (R u) ≤ defect B u := by
  have hP := defect_nonneg B hB (P u)
  have hR := defect_nonneg B hB (R u)
  have hCross := hCross u
  have hEq := resolvent_defect_split B hSymm P R hSplit u
  constructor <;> linarith

theorem resolvent_commute (P R : H →ₗ[ℝ] H) (hSplit : ∀ u, P u + R u = u) (u : H) :
    P (R u) = R (P u) := by
  apply add_left_cancel (a := P (P u))
  rw [hSplit]
  rw [← map_add, hSplit]

theorem resolvent_log_derivative_lower_bound (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (P R : H →ₗ[ℝ] H) (hSplit : ∀ u, P u + R u = u)
    (hCross : ∀ u, 0 ≤ B (P u) (R u)) (u : H) :
    2 * defect B (R (P u)) ≤ 2 * B (P u) (R (P u)) := by
  have h := hCross (P u)
  calc
    2 * defect B (R (P u)) ≤ 2 * (B (P (P u)) (R (P u)) + B (R (P u)) (R (P u))) := by
      unfold defect
      linarith
    _ = 2 * B (P u) (R (P u)) := by
      rw [← LinearMap.add_apply, ← map_add, hSplit]

theorem iterate_defect_contract (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (P : H → H)
    (hP : ∀ u, defect B (P u) ≤ defect B u) (k : ℕ) (u : H) :
    defect B (P^[k] u) ≤ defect B u := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hP _).trans ih

/-- The normalized filters have a pointwise defect bound by the single mixed
factor. Integration of that mixed factor is a separate estimate. -/
theorem filtered_defect_bound (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (P R : H →ₗ[ℝ] H) (hP : ∀ u, defect B (P u) ≤ defect B u)
    (hR : ∀ u, defect B (R u) ≤ defect B u) (p : ℕ) (u : H) :
    defect B ((4 : ℝ)^p • ((P : H → H)^[p-1] ((R : H → H)^[p-1] (P (R u))))) ≤
      (16 : ℝ)^p * defect B (P (R u)) ∧
    defect B ((4 : ℝ)^p • ((P : H → H)^[p-2] ((R : H → H)^[p] (P (R u))))) ≤
      (16 : ℝ)^p * defect B (P (R u)) := by
  have hc : ((4 : ℝ) ^ p) ^ 2 = (16 : ℝ) ^ p := by
    rw [pow_right_comm]
    norm_num
  constructor
  all_goals
    rw [defect_smul, hc]
    exact mul_le_mul_of_nonneg_left
      ((iterate_defect_contract B P hP _ _).trans (iterate_defect_contract B R hR _ _))
      (by positivity)


private theorem filter_factorization (P R : H →ₗ[ℝ] H)
    (hSplit : ∀ u, P u + R u = u) (a b : ℕ) (u : H) :
    (P : H → H)^[a+1] ((R : H → H)^[b+1] u) =
      (P : H → H)^[a] ((R : H → H)^[b] (P (R u))) := by
  have hComm : Function.Commute (P : H → H) (R : H → H) :=
    resolvent_commute P R hSplit
  simp only [Function.iterate_succ_apply]
  rw [(hComm.iterate_right b) (R u)]

/-- Both filters from Lemma 2.1 are bounded in defect by the single mixed
factor, with exactly the squared amplitude of (4^p). -/
theorem normal_filters_defect_bound (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u) (hB : ∀ u, 0 ≤ B u u)
    (P R : H →ₗ[ℝ] H) (hSplit : ∀ u, P u + R u = u)
    (hCross : ∀ u, 0 ≤ B (P u) (R u)) (p : ℕ) (hp : 2 ≤ p) (u : H) :
    defect B ((4 : ℝ)^p • ((P : H → H)^[p] ((R : H → H)^[p] u))) ≤
      (16 : ℝ)^p * defect B (P (R u)) ∧
    defect B ((4 : ℝ)^p • ((P : H → H)^[p-1] ((R : H → H)^[p+1] u))) ≤
      (16 : ℝ)^p * defect B (P (R u)) := by
  have hcontract := resolvent_defect_contract B hSymm hB P R hSplit hCross
  have bounds := filtered_defect_bound B P R
    (fun x => (hcontract x).1) (fun x => (hcontract x).2) p u
  have hg := filter_factorization P R hSplit (p-1) (p-1) u
  have hq := filter_factorization P R hSplit (p-2) p u
  have hp₁ : p-1+1 = p := by omega
  have hp₂ : p-2+1 = p-1 := by omega
  rw [hp₁] at hg
  rw [hp₂] at hq
  rwa [← hg, ← hq] at bounds

end YauGap.Spectral
