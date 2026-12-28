module

public import YauGap.Limit.RescaledSphere
public import Mathlib.Tactic.Module

/-! # Comparison between chart balls and spherical chord balls -/

@[expose] public noncomputable section

namespace YauGap.Limit

open scoped InnerProductSpace

variable {n m : ℕ}

/-- In the stereographic chart scaled to be isometric at the center, the
squared chord radius has a rational expression in squared coordinate
radius. -/
theorem sphericalCoordinateChart_chord_sq {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (x : YauGap.E n) :
    ‖sphericalCoordinateChart p A x - p‖ ^ 2 = 4 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 4) := by
  let t := ‖x‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hd : 0 < t + 4 := by positivity
  have he : sphericalCoordinateChart p A x - p =
      (t + 4)⁻¹ • ((4 : ℝ) • A x + (-2 * t) • p) := by
    simp only [sphericalCoordinateChart, stereoInvFunAux_apply, LinearIsometry.norm_map]
    rw [show ‖x‖ ^ 2 = t by rfl]
    match_scalars
    all_goals field_simp
    ring
  have hperp : ⟪(4 : ℝ) • A x, (-2 * t) • p⟫_ℝ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm p (A x),
      hA x, mul_zero]
  rw [he, norm_smul, mul_pow, norm_add_sq_real, hperp]
  simp only [norm_smul, LinearIsometry.norm_map, hp, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [show ‖x‖ ^ 2 = t by rfl]
  field_simp
  ring

/-- A small fivefold chord ball lies inside the sixfold rescaled
coordinate ball. The estimate leaves room for the compact cutoff in
Section 6.5. -/
theorem sphericalCoordinateChart_rescaled_chord_five_to_six
    {p : YauGap.E m} (hp : ‖p‖ = 1) {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m}
    (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hsmall : (5 * θ * r) ^ 2 ≤ 1) {x : YauGap.E n}
    (hx : ‖sphericalCoordinateChart p A (r • x) - p‖ ≤ 5 * θ * r) :
    ‖x‖ < 6 * θ := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [sphericalCoordinateChart_chord_sq hp hA, norm_smul, Real.norm_of_nonneg hr.le] at hs
  have h₁ := (div_le_iff₀ (by positivity : 0 < (r * ‖x‖) ^ 2 + 4)).mp hs
  have h₂ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (r * ‖x‖))
  have h₃ : 3 * (r * ‖x‖) ^ 2 ≤ 4 * (5 * θ * r) ^ 2 := by linarith
  have h₄ : 3 * ‖x‖ ^ 2 ≤ 100 * θ ^ 2 := by
    apply le_of_mul_le_mul_left ?_ (by positivity : 0 < r ^ 2)
    nlinarith only [h₃]
  by_contra! h
  have h₅ := pow_le_pow_left₀ (by positivity : 0 ≤ 6 * θ) h 2
  nlinarith only [h₄, h₅, sq_pos_of_pos hθ]

end YauGap.Limit
