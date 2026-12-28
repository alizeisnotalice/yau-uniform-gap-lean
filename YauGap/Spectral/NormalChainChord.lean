module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Metric Set
open scoped InnerProductSpace

namespace YauGap.Spectral

/-- The Besicovitch covering property passes to metric subspaces through
the same satellite-configuration bound. -/
theorem normal_chain_besicovitch_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [HasBesicovitchCovering Y] (f : X → Y) (hf : Isometry f) : HasBesicovitchCovering X := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (X := Y)
  refine ⟨⟨N, τ, hτ, ⟨fun p => hN.false ?_⟩⟩⟩
  exact ⟨fun i => f (p.c i), p.r, p.rpos,
    fun i j hij => by simpa only [hf.dist_eq] using p.h hij,
    fun i hi => by simpa only [hf.dist_eq] using p.hlast i hi,
    fun i hi => by simpa only [hf.dist_eq] using p.inter i hi⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unit sphere equipped with the chord metric has Besicovitch
covering in every finite-dimensional real ambient space. -/
theorem normal_chain_chord_sphere_besicovitch [FiniteDimensional ℝ H] :
    HasBesicovitchCovering (sphere (0 : H) 1) :=
  normal_chain_besicovitch_of_isometry Subtype.val isometry_subtypeVal

/-- Exact conversion between the chord and angular radii on the sphere. -/
theorem normal_chain_chord_distance (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y = 2 * Real.sin (Real.arccos ⟪x, y⟫_ℝ / 2) := by
  let u : ℝ := ⟪x, y⟫_ℝ
  let θ := Real.arccos u
  have hU : |u| ≤ 1 := by
    simpa only [u, hx, hy, one_mul] using abs_real_inner_le_norm x y
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hSin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hθ (by norm_num)) (by linarith [Real.pi_pos])
  have hCos : Real.cos θ = u := Real.cos_arccos (abs_le.mp hU).1 (abs_le.mp hU).2
  have hHalf := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, hCos] at hHalf
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) hSin)).mp
  rw [dist_eq_norm, norm_sub_sq_real, hx, hy]
  change (1 : ℝ)^2 - 2 * u + 1^2 = (2 * Real.sin (θ / 2))^2
  nlinarith only [hHalf]

theorem normal_chain_chord_distance_bounds (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let θ := Real.arccos ⟪x, y⟫_ℝ
    2 / Real.pi * θ ≤ dist x y ∧ dist x y ≤ θ := by
  let θ := Real.arccos ⟪x, y⟫_ℝ
  change 2 / Real.pi * θ ≤ dist x y ∧ dist x y ≤ θ
  have hLo : 0 ≤ θ / 2 := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hHi : θ / 2 ≤ Real.pi / 2 := by linarith [Real.arccos_le_pi ⟪x, y⟫_ℝ]
  rw [normal_chain_chord_distance x y hx hy]
  change 2 / Real.pi * θ ≤ 2 * Real.sin (θ / 2) ∧ 2 * Real.sin (θ / 2) ≤ θ
  refine ⟨?_, by linarith [Real.sin_le hLo]⟩
  calc
    _ = 2 * (2 / Real.pi * (θ / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin hLo hHi) (by norm_num)

/-- Open angular balls coincide with the chord balls to which the finite
Besicovitch covering estimate applies. The radius conversion is exact. -/
theorem normal_chain_angular_ball_eq_chord_ball (x : sphere (0 : H) 1)
    (r : ℝ) (hr : 0 ≤ r) (hπ : r ≤ Real.pi) :
    {y : sphere (0 : H) 1 | Real.arccos ⟪(x : H), (y : H)⟫_ℝ < r} =
      ball x (2 * Real.sin (r / 2)) := by
  ext y
  have hx : ‖(x : H)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
  have hy : ‖(y : H)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using y.property
  let θ := Real.arccos ⟪(x : H), (y : H)⟫_ℝ
  have hθ : θ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hLo : 0 ≤ θ := Real.arccos_nonneg _
    have hHi : θ ≤ Real.pi := Real.arccos_le_pi _
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hR : r / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  change θ < r ↔ dist (y : H) (x : H) < 2 * Real.sin (r / 2)
  rw [dist_comm (y : H) (x : H), normal_chain_chord_distance _ _ hx hy]
  change θ < r ↔ 2 * Real.sin (θ / 2) < 2 * Real.sin (r / 2)
  rw [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), Real.strictMonoOn_sin.lt_iff_lt hθ hR]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).symm

end YauGap.Spectral
