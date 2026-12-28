module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Sampling a concave limit against a singular measure (Section 6.5)

Concavity propagates a small oscillation on one ball to a two-sided slope
bound throughout the smaller concentric ball. This gives a direct proof of
differentiability at the sampled points, without using ambient volume. -/

@[expose] public section

namespace YauGap.Limit

open Filter MeasureTheory Set Metric Asymptotics
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {w : E → ℝ} {x : E} {r ε : ℝ}

/-- Bound the lower secant slope by using a point at distance r. -/
theorem lower_slope (hc : ConcaveOn ℝ s w) (hr : 0 < r)
    (hs : closedBall x r ⊆ s)
    (ho : ∀ y ∈ closedBall x r, w x - w y ≤ ε * r)
    (h : E) (hh : ‖h‖ ≤ r) : w x - w (x + h) ≤ ε * ‖h‖ := by
  by_cases h0 : h = 0
  · simp [h0]
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
  let t := ‖h‖ / r
  let z := x + (r / ‖h‖) • h
  have ht : 0 ≤ t := (div_pos hn hr).le
  have ht' : t ≤ 1 := (div_le_one hr).mpr hh
  have hz : z ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm]
    unfold z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr hn).le,
      div_mul_cancel₀ _ hn.ne']
  have hx : x ∈ s := hs (mem_closedBall_self hr.le)
  have he : (1 - t) • x + t • z = x + h := by
    have hmul : t * (r / ‖h‖) = 1 := by
      unfold t
      field_simp
    unfold z
    rw [smul_add, smul_smul, hmul, one_smul, ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
  have hconc := hc.2 hx (hs hz) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  rw [he, smul_eq_mul, smul_eq_mul] at hconc
  have heq : t * r = ‖h‖ := div_mul_cancel₀ _ hr.ne'
  nlinarith only [hconc, mul_le_mul_of_nonneg_left (ho z hz) ht,
    congrArg (fun v : ℝ => ε * v) heq]

/-- Both signs are controlled because x is the midpoint of x+h and x-h. -/
theorem slope_bound (hc : ConcaveOn ℝ s w) (hr : 0 < r)
    (hs : closedBall x r ⊆ s)
    (ho : ∀ y ∈ closedBall x r, w x - w y ≤ ε * r)
    (h : E) (hh : ‖h‖ ≤ r) : ‖w (x + h) - w x‖ ≤ ε * ‖h‖ := by
  have hm : ‖-h‖ ≤ r := by simpa using hh
  have plus : x + h ∈ s := hs (by simpa [mem_closedBall, dist_eq_norm] using hh)
  have minus : x + -h ∈ s := hs (by simpa [mem_closedBall, dist_eq_norm] using hm)
  have hmid := hc.2 plus minus (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x + -h) = x := by module
  rw [he, smul_eq_mul, smul_eq_mul] at hmid
  have hminus := lower_slope hc hr hs ho (-h) hm
  rw [norm_neg] at hminus
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [lower_slope hc hr hs ho h hh]
  · linarith only [hmid, hminus]

/-- For every tolerance one good radius suffices. -/
theorem flat_of_good_balls (hc : ConcaveOn ℝ s w)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ s ∧
      ∀ y ∈ closedBall x r, w x - w y ≤ ε * r) :
    HasFDerivAt w (0 : E →L[ℝ] ℝ) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  obtain ⟨t, ht, htS, htO⟩ := hgood ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) ht] with h hh
  change ‖w (x + h) - w x - 0‖ ≤ ε * ‖h‖
  rw [sub_zero]
  exact slope_bound hc ht htS htO h (by simpa using (Metric.mem_ball.mp hh).le)

/-- Borel–Cantelli followed by the concavity argument. The exceptional sets may
be arbitrary sets. The bound is required only off the corresponding exception. -/
theorem ae_flat_of_sampling [MeasurableSpace E] (μ : Measure E)
    (hc : ConcaveOn ℝ s w) (F : ℕ → Set E) (r e : ℕ → ℝ)
    (hF : (∑' k, μ (F k)) ≠ ∞) (hr : ∀ᶠ k in atTop, 0 < r k)
    (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, closedBall x (r k) ⊆ s)
    (hosc : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ F k →
      ∀ y ∈ closedBall x (r k), w x - w y ≤ e k * r k) :
    ∀ᵐ x ∂μ, HasFDerivAt w (0 : E →L[ℝ] ℝ) x := by
  filter_upwards [ae_eventually_notMem hF, hs, hosc] with x hx hxS ho
  apply flat_of_good_balls hc
  intro ε hε
  obtain ⟨k, hk, hkS, hkF, hko, hke⟩ :=
    (hr.and (hxS.and (hx.and (ho.and (he.eventually (gt_mem_nhds hε)))))).exists
  refine ⟨r k, hk, hkS, fun y hy => ?_⟩
  exact (hko hkF y hy).trans
    (mul_le_mul_of_nonneg_right hke.le hk.le)

end YauGap.Limit
