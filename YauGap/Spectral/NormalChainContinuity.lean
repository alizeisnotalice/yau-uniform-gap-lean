module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace YauGap.Spectral

/-- Sum the increasing dyadic increments in a subcritical window, keeping
the full geometric contribution. -/
theorem dyadic_mean_growth_geometric (A : ℕ → ℝ) {r C H : ℝ}
    (hr : 1 < r) (hA₀ : |A 0| ≤ H)
    (hStep : ∀ k, dist (A (k + 1)) (A k) ≤ C * r^k) (k : ℕ) :
    |A k| ≤ H + C * (r^k - 1) / (r - 1) := by
  induction k with
  | zero => simpa using hA₀
  | succ k ih =>
      have hD : |A (k + 1)| ≤ dist (A (k + 1)) (A k) + |A k| := by
        simp only [← Real.dist_0_eq_abs]
        exact dist_triangle _ _ _
      have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
      have hincr : C * r^k + (H + C * (r^k - 1) / (r - 1)) =
          H + C * (r^(k + 1) - 1) / (r - 1) := by
        rw [pow_succ]
        field_simp [hr']
        ring
      exact (hD.trans (add_le_add (hStep k) ih)).trans_eq hincr

/-- The borderline increments sum linearly in the dyadic index, i.e. with
a logarithmic bound in the radius. -/
theorem dyadic_mean_growth_borderline (A : ℕ → ℝ) {C H : ℝ}
    (hA₀ : |A 0| ≤ H) (hStep : ∀ k, dist (A (k + 1)) (A k) ≤ C)
    (k : ℕ) : |A k| ≤ H + C * (k : ℝ) := by
  induction k with
  | zero => simpa using hA₀
  | succ k ih =>
      have hD : |A (k + 1)| ≤ dist (A (k + 1)) (A k) + |A k| := by
        simp only [← Real.dist_0_eq_abs]
        exact dist_triangle _ _ _
      push_cast
      linarith [hStep k]

/-- A dyadic comparison at the terminal exponent gives a bounded continuous
representative and the original local (1/2)-Hölder estimate.

The two estimates on the means are the analytic inputs, respectively from
same-center nesting and comparing with a larger ball at nearby centers. -/
theorem normal_chain_dyadic_holder {X : Type*} [MetricSpace X]
    (A : X → ℕ → ℝ) {C D H : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hInit : ∀ x, |A x 0| ≤ H)
    (hStep : ∀ x k, dist (A x k) (A x (k + 1)) ≤ C * (Real.sqrt (1 / 2))^k)
    (hCompare : ∀ x y k, dist x y ≤ ((1 : ℝ) / 2)^k →
      dist (A x k) (A y k) ≤ D * (Real.sqrt (1 / 2))^k) :
    ∃ W : X → ℝ, Continuous W ∧
      (∀ x, Tendsto (A x) atTop (𝓝 (W x))) ∧
      (∀ x, |W x| ≤ H + C / (1 - Real.sqrt (1 / 2))) ∧
      (∀ x y, dist x y ≤ 1 → dist (W x) (W y) ≤
        (2 * C / (1 - Real.sqrt (1 / 2)) + D) * Real.sqrt 2 * Real.sqrt (dist x y)) := by
  let r := Real.sqrt (1 / 2)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r < 1 := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : 0 < 1 - r := sub_pos.mpr hr
  have hEx (x : X) : ∃ w, Tendsto (A x) atTop (𝓝 w) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr (hStep x))
  choose W hW using hEx
  have hTail (x : X) (k : ℕ) : dist (A x k) (W x) ≤ C * r^k / (1 - r) :=
    dist_le_of_le_geometric_of_tendsto r C hr (hStep x) (hW x) k
  let L := 2 * C / (1 - r) + D
  have hL : 0 ≤ L := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hr1.le) hD
  have hpair (x y : X) (k : ℕ) (hk : dist x y ≤ ((1 : ℝ) / 2)^k) :
      dist (W x) (W y) ≤ L * r^k := by
    have hTr₁ := dist_triangle (W x) (A x k) (W y)
    have hTr₂ := dist_triangle (A x k) (A y k) (W y)
    have hx : dist (W x) (A x k) ≤ C * r^k / (1 - r) := by
      rw [dist_comm]
      exact hTail x k
    have hM : dist (A x k) (A y k) ≤ D * r^k := hCompare x y k hk
    have hy := hTail y k
    have hsum : C * r^k / (1 - r) + (D * r^k + C * r^k / (1 - r)) = L * r^k := by
      dsimp [L]
      field_simp [hr1.ne']
      ring
    calc
      _ ≤ dist (W x) (A x k) + (dist (A x k) (A y k) + dist (A y k) (W y)) := by linarith
      _ ≤ C * r^k / (1 - r) + (D * r^k + C * r^k / (1 - r)) :=
        add_le_add hx (add_le_add hM hy)
      _ = _ := hsum
  refine ⟨W, ?_, hW, ?_, ?_⟩
  · refine Metric.continuous_iff.mpr ?_
    intro x ε hε
    have hlim : Tendsto (fun k : ℕ => L * r^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := L)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr)
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact ⟨((1 : ℝ) / 2)^k, pow_pos (by norm_num) _, fun y hy => (hpair y x k hy.le).trans_lt hk⟩
  · intro x
    have h0 := hTail x 0
    rw [pow_zero, mul_one, dist_comm (A x 0) (W x)] at h0
    have hx := hInit x
    rw [← Real.dist_0_eq_abs] at hx ⊢
    exact (dist_triangle (W x) (A x 0) 0).trans ((add_le_add h0 hx).trans_eq (add_comm _ _))
  · intro x y hxy
    by_cases h0 : x = y
    · subst y
      simp
    let δ := dist x y
    have hδ : 0 < δ := dist_pos.mpr h0
    have hδ₁ : δ ≤ 1 := hxy
    have hex : ∃ j : ℕ, ((1 : ℝ) / 2)^j < δ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).eventually (gt_mem_nhds hδ)).exists
    let j := Nat.find hex
    have hj : 0 < j := by
      by_contra! hj'
      have hzero : j = 0 := by omega
      have hbad := Nat.find_spec hex
      change ((1 : ℝ) / 2)^j < δ at hbad
      rw [hzero, pow_zero] at hbad
      linarith
    let k := j - 1
    have hkj : k + 1 = j := by dsimp [k]; omega
    have hδk : δ ≤ ((1 : ℝ) / 2)^k :=
      le_of_not_gt (Nat.find_min hex (show k < j by omega))
    have hδs : ((1 : ℝ) / 2)^(k + 1) < δ := by
      rw [hkj]
      exact Nat.find_spec hex
    have hrSq : r^2 = (1 : ℝ) / 2 := Real.sq_sqrt (by norm_num)
    have hsqrt : r^k ≤ Real.sqrt 2 * Real.sqrt δ := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply (Real.le_sqrt (pow_nonneg hr₀ _) (by positivity)).mpr
      rw [pow_right_comm, hrSq]
      rw [pow_succ] at hδs
      linarith
    exact (hpair x y k hδk).trans <| (mul_le_mul_of_nonneg_left hsqrt hL).trans_eq
      (mul_assoc _ _ _).symm

end YauGap.Spectral
