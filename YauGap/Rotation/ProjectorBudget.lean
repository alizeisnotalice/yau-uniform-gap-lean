module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

namespace YauGap.Rotation

open Finset

/-- The exact scale of the pair-integral cost of a discarded ball.

The variance threshold is `η * (σ / r) * r^n` and the pair integral is weighted
by `(σ * r^(n+1))⁻¹`. Writing the output power as `r^n / r^3`
also covers `n = 2`. -/
theorem bad_patch_scale_cost (n : ℕ) {σ r η K pair : ℝ}
    (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K)
    (hpair : (η * (σ / r) * r ^ n) ^ 2 / (2 * K ^ 2) ≤ pair) :
    (η ^ 2 / (2 * K ^ 2)) * (σ * r ^ n / r ^ 3) ≤ pair / (σ * r ^ (n + 1)) := by
  have hden : 0 < σ * r ^ (n + 1) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right hpair hden.le)
  apply le_of_eq
  rw [pow_succ, mul_pow, mul_pow, div_pow]
  field_simp
  ring

/-- Summing the discarded-ball costs preserves the exponent `n-3` uniformly over the scales. -/
theorem sum_bad_patch_scale_cost {ι : Type*} (I : Finset ι) (n : ℕ)
    {σ η K C : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hK : 0 < K)
    {r pair : ι → ℝ} (hr : ∀ i ∈ I, 0 < r i)
    (hpair : ∀ i ∈ I, (η * (σ / r i) * r i ^ n) ^ 2 / (2 * K ^ 2) ≤ pair i)
    (hbudget : ∑ i ∈ I, pair i / (σ * r i ^ (n + 1)) ≤ C) :
    ∑ i ∈ I, σ * r i ^ n / r i ^ 3 ≤ (2 * K ^ 2 / η ^ 2) * C := by
  have hs := Finset.sum_le_sum (fun i hi ↦ bad_patch_scale_cost n hσ (hr i hi) hK (hpair i hi))
  rw [← Finset.mul_sum] at hs
  have h := hs.trans hbudget
  have hc : 0 < η ^ 2 / (2 * K ^ 2) := by positivity
  calc
    _ ≤ C / (η ^ 2 / (2 * K ^ 2)) := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h)
    _ = _ := by field_simp

/-- Enlarged discarded patches carry an extra factor `rMax^2` in their total mass. -/
theorem sum_discarded_patch_mass {ι : Type*} (I : Finset ι) (n : ℕ)
    {σ rMax C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    {r mass : ι → ℝ} (hr : ∀ i ∈ I, 0 < r i) (hrMax : ∀ i ∈ I, r i ≤ rMax)
    (hmass : ∀ i ∈ I, mass i ≤ C * (σ * r i ^ n / r i)) :
    ∑ i ∈ I, mass i ≤ C * rMax ^ 2 * ∑ i ∈ I, σ * r i ^ n / r i ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ (hmass i hi).trans ?_
  have heq : σ * r i ^ n / r i = r i ^ 2 * (σ * r i ^ n / r i ^ 3) := by
    field_simp
  rw [heq, mul_assoc]
  have hri := hr i hi
  have hp := pow_le_pow_left₀ hri.le (hrMax i hi) 2
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) hC

/-- Sum of squared projector replacement errors from the patch variance bound and the
bound on the sum of squared smoothed-test suprema. -/
theorem projector_replacement_factor {ι : Type*} (I : Finset ι) (n : ℕ)
    {η σ r C : ℝ} (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hr : 0 < r)
    {err supSq : ι → ℝ} (hsup : ∀ i ∈ I, 0 ≤ supSq i)
    (herr : ∀ i ∈ I, err i ≤ η * (σ / r) * r ^ n)
    (hsum : r ^ (n + 1) * ∑ i ∈ I, supSq i ≤ C * r ^ 2) :
    ∑ i ∈ I, err i * supSq i ≤ C * η * σ := by
  have hsum' : ∑ i ∈ I, supSq i ≤ C * r ^ 2 / r ^ (n + 1) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  calc
    _ ≤ ∑ i ∈ I, (η * (σ / r) * r ^ n) * supSq i :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (herr i hi) (hsup i hi)
    _ = (η * (σ / r) * r ^ n) * ∑ i ∈ I, supSq i := (Finset.mul_sum ..).symm
    _ ≤ (η * (σ / r) * r ^ n) * (C * r ^ 2 / r ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

end YauGap.Rotation
