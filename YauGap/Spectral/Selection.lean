module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace YauGap.Spectral

/-- Choose a point of positive weight whose defect-to-weight ratio is at most
twice the normalized integral of the defect. Includes zero mean. -/
theorem exists_defect_ratio_le_twice_mean {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (D W : T → ℝ)
    (hD : Integrable D μ) (hW : Integrable W μ)
    (hD₀ : ∀ x, 0 ≤ D x) (hW₀ : ∀ x, 0 ≤ W x)
    (hWpos : 0 < ∫ x, W x ∂μ) :
    ∃ x, 0 < W x ∧ D x / W x ≤ 2 * ((∫ x, D x ∂μ) / (∫ x, W x ∂μ)) := by
  let d := ∫ x, D x ∂μ
  let w := ∫ x, W x ∂μ
  have hd : 0 ≤ d := integral_nonneg hD₀
  rcases hd.eq_or_lt with hd | hd
  · have hzero : D =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hD₀ hD).mp hd.symm
    have hsupport : μ (Function.support W) ≠ 0 :=
      ne_of_gt ((integral_pos_iff_support_of_nonneg hW₀ hW).mp hWpos)
    have hexists : ∃ x, 0 < W x ∧ D x = 0 := by
      by_contra h
      apply hsupport
      have hae : ∀ᵐ x ∂μ, W x = 0 := by
        filter_upwards [hzero] with x hx
        by_contra hxW
        exact h ⟨x, lt_of_le_of_ne (hW₀ x) (Ne.symm hxW), hx⟩
      exact ae_iff.mp hae
    obtain ⟨x, hxW, hxD⟩ := hexists
    refine ⟨x, hxW, ?_⟩
    rw [hxD, zero_div]
    exact mul_nonneg (by norm_num) (div_nonneg (integral_nonneg hD₀) hWpos.le)
  · by_contra h
    let c := 2 * (d / w)
    have hpoint (x : T) : c * W x ≤ D x := by
      rcases (hW₀ x).eq_or_lt with hx | hx
      · simpa [← hx] using hD₀ x
      · have hx' : c < D x / W x := lt_of_not_ge fun hc => h ⟨x, hx, hc⟩
        exact ((lt_div_iff₀ hx).mp hx').le
    have hi := integral_mono (hW.const_mul c) hD hpoint
    rw [integral_const_mul] at hi
    change c * w ≤ d at hi
    have hcw : c * w = 2 * d := by
      dsimp [c]
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hWpos)]
    rw [hcw] at hi
    linarith

/-- At nonnegative normal frequency, the bounded resolvent error is controlled
by the difference of the unbounded normal multiplier from one. -/
theorem one_sub_div_le_normal_error {z : ℝ} (hz : 0 ≤ z) :
    |(1 - z) / (1 + z)| ≤ |1 - z| := by
  have hden : 0 < 1 + z := by linarith
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  rw [mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg (1 - z)) hz)

/-- On the retained intrinsic band, the squared spectral residual is bounded
by the gap times the first-order defect. -/
theorem retained_band_square_bound {freq ℓ ρ : ℝ} (hlower : ℓ ≤ freq) (hupper : freq ≤ ℓ + ρ) :
    (freq - ℓ)^2 ≤ ρ * (freq - ℓ) := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlower)

/-- Above the upper endpoint of the intrinsic band, the defect controls the
weight of the squared first-order Sobolev norm. -/
theorem removed_band_sobolev_bound {freq ℓ ρ : ℝ}
    (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hfreq : ℓ + ρ ≤ freq) :
    (ρ / (1 + ℓ + ρ)) * (1 + freq) ≤ freq - ℓ := by
  have hden : 0 < 1 + ℓ + ρ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hprod := mul_nonneg (show 0 ≤ freq - (ℓ + ρ) by linarith)
    (show 0 ≤ 1 + ℓ by linarith)
  nlinarith only [hprod]

end YauGap.Spectral
