module

public import YauGap.Frequency.PhysicalFilters
public import Mathlib.Tactic.Module

/-! # Quantitative filtered norm error without a total L² mass bound -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def doubledIter (T : V →L[ℝ] V) (k : ℕ) (x : V) : V :=
  (2:ℝ)^k • T^[k] x

theorem doubledIter_zero (T : V →L[ℝ] V) (x : V) :
    doubledIter T 0 x=x := by simp [doubledIter]

theorem doubledIter_succ (T : V →L[ℝ] V) (k : ℕ) (x : V) :
    doubledIter T (k+1) x=(2:ℝ) • T (doubledIter T k x) := by
  rw [doubledIter,doubledIter,Function.iterate_succ_apply',pow_succ,map_smul,smul_smul,
    mul_comm (2:ℝ) ((2:ℝ)^k)]

theorem linear_iterate_smul (T : V →L[ℝ] V) (k : ℕ) (a : ℝ) (x : V) :
    T^[k] (a • x)=a • T^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_smul,Function.iterate_succ_apply']

theorem doubledIter_lipschitz (T : V →L[ℝ] V) (hT : ∀ x,‖T x‖≤‖x‖)
    (k : ℕ) (x y : V) :
    ‖doubledIter T k x-doubledIter T k y‖≤(2:ℝ)^k*‖x-y‖ := by
  induction k with
  | zero => simp [doubledIter]
  | succ k ih =>
    rw [doubledIter_succ,doubledIter_succ,←smul_sub,←map_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),pow_succ]
    calc
      _ ≤ 2*‖doubledIter T k x-doubledIter T k y‖ :=
        mul_le_mul_of_nonneg_left (hT _) (by norm_num)
      _ ≤ 2*(2^k*‖x-y‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

theorem doubledIter_error (T : V →L[ℝ] V) (hT : ∀ x,‖T x‖≤‖x‖)
    (k : ℕ) (x : V) :
    ‖doubledIter T k x-x‖≤((2:ℝ)^k-1)*‖(2:ℝ) • T x-x‖ := by
  induction k with
  | zero => simp [doubledIter]
  | succ k ih =>
    have hh : doubledIter T (k+1) x-x =
        ((2:ℝ) • T (doubledIter T k x)-(2:ℝ) • T x)+((2:ℝ) • T x-x) := by
      rw [doubledIter_succ]
      abel
    rw [hh,pow_succ]
    calc
      _ ≤ ‖(2:ℝ) • T (doubledIter T k x)-(2:ℝ) • T x‖ + ‖(2:ℝ) • T x-x‖ :=
        norm_add_le _ _
      _ ≤ 2*‖doubledIter T k x-x‖ + ‖(2:ℝ) • T x-x‖ := by
        rw [←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left (hT _) (by norm_num)) le_rfl
      _ ≤ 2*(((2:ℝ)^k-1)*‖(2:ℝ) • T x-x‖)+‖(2:ℝ) • T x-x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
      _ = _ := by ring

end Abstract

variable {n : ℕ} {M : Set (E (n+2))}

theorem fullR_contraction (hM : Hypersurface M) {t : ℝ} (ht : 0<t) (x : ScalarL2 M) :
    ‖fullR hM t x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (full_norm_split hM ht x)

theorem reflection_as_residual (hM : Hypersurface M) (t : ℝ) (x : ScalarL2 M) :
    (2:ℝ) • fullR hM t x-x = -(reflection hM t x) := by
  have hSplit := full_split hM t x
  change (2:ℝ) • fullR hM t x-x = -((2:ℝ) • fullP hM t x-x)
  have hR : fullR hM t x = x-fullP hM t x := eq_sub_of_add_eq ((add_comm _ _).trans hSplit)
  rw [hR]
  module

theorem physicalFilterVec_eq_doubledIter (hM : Hypersurface M) (t : ℝ)
    {p a b : ℕ} (hab : a+b=2*p) (x : ScalarL2 M) :
    physicalFilterVec hM t p a b x=
      doubledIter (fullP hM t) a (doubledIter (fullR hM t) b x) := by
  unfold physicalFilterVec doubledIter
  rw [linear_iterate_smul,smul_smul,←pow_add,hab,pow_mul]
  norm_num

/-- Uniform polynomial filter closeness to the original trace, controlled
by the reflection residual rather than the original trace norm. -/
theorem physicalFilterVec_error (hM : Hypersurface M) {t : ℝ}
    (ht : 0<t) {p a b : ℕ} (hab : a+b=2*p) (x : ScalarL2 M) :
    ‖physicalFilterVec hM t p a b x-x‖ ≤ ((4:ℝ)^p-1)*‖reflection hM t x‖ := by
  let P := fullP hM t
  let R := fullR hM t
  let A := doubledIter P a
  let B := doubledIter R b
  have hp := doubledIter_error P (fullP_contract hM ht) a x
  have hr := doubledIter_error R (fullR_contraction hM ht) b x
  change ‖A x-x‖≤((2:ℝ)^a-1)*‖reflection hM t x‖ at hp
  change ‖B x-x‖≤((2:ℝ)^b-1)*‖(2:ℝ) • fullR hM t x-x‖ at hr
  rw [reflection_as_residual,norm_neg] at hr
  rw [physicalFilterVec_eq_doubledIter hM t hab]
  change ‖A (B x)-x‖≤_
  rw [show A (B x)-x = (A (B x)-A x)+(A x-x) by abel]
  calc
    _ ≤ ‖A (B x)-A x‖+‖A x-x‖:=norm_add_le _ _
    _ ≤ (2:ℝ)^a*‖B x-x‖+((2:ℝ)^a-1)*‖reflection hM t x‖ :=
      add_le_add (doubledIter_lipschitz P (fullP_contract hM ht) a (B x) x) hp
    _ ≤ (2:ℝ)^a*(((2:ℝ)^b-1)*‖reflection hM t x‖)+
        ((2:ℝ)^a-1)*‖reflection hM t x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) le_rfl
    _ = (((2:ℝ)^a*(2:ℝ)^b)-1)*‖reflection hM t x‖ := by ring
    _ = _ := by rw [←pow_add,hab,pow_mul]; norm_num

/-- The same quantitative estimate in actual area L² for the smooth traces. -/
theorem physicalFilter_actual_L2_error (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) {p a b : ℕ} (hab : a+b=2*p)
    (u : SmoothPhysicalTrace n) :
    ‖(physicalFilter hM hn ht p a b u).vec hM-u.vec hM‖≤
      ((4:ℝ)^p-1)*‖reflection hM t (u.vec hM)‖ := by
  rw [physicalFilter_vec]
  exact physicalFilterVec_error hM ht hab _

end YauGap.Frequency
