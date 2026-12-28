module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace YauGap.Rotation

/-- Duality of the finite list of tests, as used for the lower-order distributional
pairings in Lemma 5.2. -/
theorem sum_sq_pairings_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (Y : ι → E) (L : E →ₗ[ℝ] ℝ) {ε : ℝ}
    (hL : ∀ c : ι → ℝ, (∑ i ∈ I, c i ^ 2) ≤ 1 →
      |L (∑ i ∈ I, c i • Y i)| ≤ ε) :
    ∑ i ∈ I, (L (Y i)) ^ 2 ≤ ε ^ 2 := by
  let S := ∑ i ∈ I, (L (Y i)) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS.eq_or_lt with hzero | hpos
  · change S ≤ _
    rw [← hzero]
    exact sq_nonneg _
  have hs : 0 < √S := Real.sqrt_pos_of_pos hpos
  let c (i : ι) := (√S)⁻¹ * L (Y i)
  have hc : (∑ i ∈ I, c i ^ 2) = 1 := by
    simp only [c, mul_pow, ← Finset.mul_sum]
    change ((√S)⁻¹) ^ 2 * S = 1
    rw [inv_pow, Real.sq_sqrt hS, inv_mul_cancel₀ hpos.ne']
  have hpair : L (∑ i ∈ I, c i • Y i) = √S := by
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_assoc, ← pow_two, ← Finset.mul_sum]
    change (√S)⁻¹ * S = √S
    calc
      _ = (√S)⁻¹ * (√S) ^ 2 := congrArg _ (Real.sq_sqrt hS).symm
      _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have htest := hL c hc.le
  rw [hpair, abs_of_pos hs] at htest
  have hsq := pow_le_pow_left₀ hs.le htest 2
  rwa [Real.sq_sqrt hS] at hsq

/-- Sum the Cauchy--Schwarz replacement estimate over the dyadic radii. -/
theorem sum_sq_projector_replacement {ι : Type*} {β : ι → Type*}
    (I : Finset ι) (patches : ∀ i, Finset (β i)) (f g err : ∀ i, β i → ℝ)
    {E C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ i ∈ I, ∀ B ∈ patches i, |err i B| ≤ f i B * g i B)
    (hEnergy : ∑ i ∈ I, ∑ B ∈ patches i, (f i B) ^ 2 ≤ E)
    (hTest : ∀ i ∈ I, ∑ B ∈ patches i, (g i B) ^ 2 ≤ C) :
    ∑ i ∈ I, (∑ B ∈ patches i, err i B) ^ 2 ≤ E * C := by
  calc
    _ ≤ ∑ i ∈ I, (∑ B ∈ patches i, (f i B) ^ 2) * C := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have habs : |∑ B ∈ patches i, err i B| ≤ ∑ B ∈ patches i, f i B * g i B := by
        have hnorm := norm_sum_le (patches i) (err i)
        simp only [Real.norm_eq_abs] at hnorm
        exact hnorm.trans (Finset.sum_le_sum fun B hB ↦ herr i hi B hB)
      calc
        _ ≤ (∑ B ∈ patches i, f i B * g i B) ^ 2 := by
          rw [← sq_abs (∑ B ∈ patches i, err i B)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs _
        _ ≤ (∑ B ∈ patches i, (f i B) ^ 2) * (∑ B ∈ patches i, (g i B) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (patches i) (f i) (g i)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hTest i hi) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑ i ∈ I, ∑ B ∈ patches i, (f i B) ^ 2) * C := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hEnergy hC

end YauGap.Rotation
