module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Metric
open scoped Topology ContDiff

namespace YauGap.Spectral

/-- Construct the smooth compactly supported cubic and its continuous
quotient used in the two nonlinear tests of the finite normal chain.
The matching identities hold on an open neighborhood of the full
prescribed bounded range. -/
theorem exists_normal_chain_cubic_cutoff (R : ℝ) (hR : 0 ≤ R) :
    ∃ F Q : ℝ → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ Continuous Q ∧ HasCompactSupport Q ∧
      Continuous (deriv F) ∧ HasCompactSupport (deriv F) ∧
      (∀ x, F x = x * Q x) ∧ (∀ x ≠ 0, F x / x = Q x) ∧
      (∀ x, |x| < R + 1 → F x = x^3 ∧ deriv F x = 3 * x^2 ∧ Q x = x^2) ∧
      (∃ C : ℝ, ∀ x, |deriv F x| ≤ C) ∧ (∃ C : ℝ, ∀ x, |Q x| ≤ C) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let F (x : ℝ) := ψ x * x^3
  let Q (x : ℝ) := ψ x * x^2
  have hF : ContDiff ℝ ∞ F := ψ.contDiff.mul (contDiff_id.pow 3)
  have hFcompact : HasCompactSupport F := ψ.hasCompactSupport.mul_right
  have hQ : Continuous Q := ψ.continuous.mul (continuous_id.pow 2)
  have hQcompact : HasCompactSupport Q := ψ.hasCompactSupport.mul_right
  have hD : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hDcompact : HasCompactSupport (deriv F) := hFcompact.deriv
  have hFactor (x : ℝ) : F x = x * Q x := by dsimp [F, Q]; ring
  have hNear (x : ℝ) (hx : |x| < R + 1) : ψ x = 1 := by
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_0_eq_abs]
    exact hx.le
  refine ⟨F, Q, hF, hFcompact, hQ, hQcompact, hD, hDcompact, hFactor, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hFactor, mul_comm, mul_div_cancel_right₀ _ hx]
  · intro x hx
    have hxf : F x = x^3 := by dsimp [F]; rw [hNear x hx, one_mul]
    have hxq : Q x = x^2 := by dsimp [Q]; rw [hNear x hx, one_mul]
    refine ⟨hxf, ?_, hxq⟩
    have hmem : x ∈ ball (0 : ℝ) (R + 1) := by
      rw [mem_ball, Real.dist_0_eq_abs]
      exact hx
    have hEv : F =ᶠ[𝓝 x] (fun y => y^3) := by
      filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
      have hy' : |y| < R + 1 := by simpa only [mem_ball, Real.dist_0_eq_abs] using hy
      dsimp [F]
      rw [hNear y hy', one_mul]
    have hp : HasDerivAt (fun y : ℝ => y^3) (3 * x^2) x := by
      simpa using (hasDerivAt_id x).fun_pow 3
    exact (hp.congr_of_eventuallyEq hEv).deriv
  · simpa only [Real.norm_eq_abs] using hD.bounded_above_of_compact_support hDcompact
  · simpa only [Real.norm_eq_abs] using hQ.bounded_above_of_compact_support hQcompact

end YauGap.Spectral
