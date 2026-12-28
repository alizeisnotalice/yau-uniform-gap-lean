module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open scoped ENNReal

/-- The ambient (L^p) norm contributes the opposite radius power to the
annular Hölder estimate, leaving a single factor of the radius. -/
theorem volume_holder_shell_radius_cancel (n : ℕ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (ρ : ℝ≥0∞) (hρ : ρ ≠ 0) (hρfinite : ρ ≠ ∞) :
    (ρ ^ ((n : ℝ) + 1)) ^ (1 / p) *
      (((ρ ^ (-(n : ℝ))) ^ (q - 1)) * ρ) ^ (1 / q) = ρ := by
  have hpower :
      ((n : ℝ) + 1) * (1 / p) + (-(n : ℝ) * (q - 1) + 1) * (1 / q) = 1 := by
    calc
      ((n : ℝ) + 1) * (1 / p) + (-(n : ℝ) * (q - 1) + 1) * (1 / q) =
          ((n : ℝ) + 1) * (p⁻¹ + q⁻¹) - n := by
        field_simp [hpq.pos.ne', hpq.symm.pos.ne']
        ring
      _ = 1 := by rw [hpq.inv_add_inv_eq_one]; ring
  calc
    (ρ ^ ((n : ℝ) + 1)) ^ (1 / p) * (((ρ ^ (-(n : ℝ))) ^ (q - 1)) * ρ) ^ (1 / q) =
        ρ ^ (((n : ℝ) + 1) * (1 / p)) * (ρ ^ (-(n : ℝ) * (q - 1) + 1)) ^ (1 / q) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.rpow_add _ _ hρ hρfinite,
        ENNReal.rpow_one]
    _ = ρ ^ (((n : ℝ) + 1) * (1 / p) + (-(n : ℝ) * (q - 1) + 1) * (1 / q)) := by
      rw [ENNReal.rpow_add (((n : ℝ) + 1) * (1 / p)) ((-(n : ℝ) * (q - 1) + 1) * (1 / q))
        hρ hρfinite, ENNReal.rpow_mul ρ (-(n : ℝ) * (q - 1) + 1) (1 / q)]
    _ = ρ := by rw [hpower, ENNReal.rpow_one]

/-- Inserting a maximal-function upper bound for the local gradient
integral yields the radius times the square root of the maximal term. -/
theorem volume_holder_shell_insert_maximal (n : ℕ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (ρ : ℝ≥0∞) (hρ : ρ ≠ 0) (hρfinite : ρ ≠ ∞)
    (ambient trace volumeConstant G : ℝ≥0∞) :
    (ambient * (ρ ^ ((n : ℝ) + 1)) * G ^ (p / 2)) ^ (1 / p) *
        (((trace * ρ ^ (-(n : ℝ))) ^ (q - 1)) * (volumeConstant * ρ)) ^ (1 / q) =
      (ambient ^ (1 / p) * (trace ^ (q - 1) * volumeConstant) ^ (1 / q)) *
        ρ * G ^ (1 / 2 : ℝ) := by
  have hp : 0 < p := hpq.pos
  have hqpos : 0 < q := hpq.symm.pos
  have hp₁ : 0 ≤ (1 / p : ℝ) := by positivity
  have hq₁ : 0 ≤ (1 / q : ℝ) := by positivity
  have hq₂ : 0 ≤ q - 1 := sub_nonneg.2 hq
  have hG : (G ^ (p / 2)) ^ (1 / p) = G ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp [hpq.pos.ne']
  have hprod :
      ((trace * ρ ^ (-(n : ℝ))) ^ (q - 1)) * (volumeConstant * ρ) =
        (trace ^ (q - 1) * volumeConstant) * (((ρ ^ (-(n : ℝ))) ^ (q - 1)) * ρ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₂]
    ac_rfl
  calc
    (ambient * (ρ ^ ((n : ℝ) + 1)) * G ^ (p / 2)) ^ (1 / p) *
        (((trace * ρ ^ (-(n : ℝ))) ^ (q - 1)) * (volumeConstant * ρ)) ^ (1 / q) =
      (ambient ^ (1 / p) * (trace ^ (q - 1) * volumeConstant) ^ (1 / q)) *
        ((ρ ^ ((n : ℝ) + 1)) ^ (1 / p) *
          (((ρ ^ (-(n : ℝ))) ^ (q - 1)) * ρ) ^ (1 / q)) * G ^ (1 / 2 : ℝ) := by
      rw [hprod, ENNReal.mul_rpow_of_nonneg _ _ hq₁,
        ENNReal.mul_rpow_of_nonneg _ _ hp₁, ENNReal.mul_rpow_of_nonneg _ _ hp₁, hG]
      ac_rfl
    _ = _ := by rw [volume_holder_shell_radius_cancel n hpq ρ hρ hρfinite]

end YauGap.Sampling
