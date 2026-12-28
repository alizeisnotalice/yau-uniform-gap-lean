module

public import YauGap.Limit.MovingExceptions
public import YauGap.Limit.Oscillation
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing the sampling estimate to the weak limit

Strict oscillation is expressed using two point witnesses in an open ball.
The centers vary in U, and the two witnesses lie in a larger fixed region D.
Weak convergence is used in its local open-set formulation. All estimates for
the approximating functions are required only at almost every moving center. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace YauGap.Limit

variable {E : Type*} [NormedAddCommGroup E]
  {D U : Set E} {w : E → ℝ} {r a : ℝ}

/-- An oscillation strictly above a threshold on the indicated ball. -/
def Exc (U D : Set E) (w : E → ℝ) (r a : ℝ) : Set E :=
  {x | x ∈ U ∧ ∃ p ∈ D, ∃ q ∈ D,
     p ∈ ball x r ∧ q ∈ ball x r ∧ a < w p - w q}

theorem isOpen_exc (hU : IsOpen U) : IsOpen (Exc U D w r a) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, p, hp, q, hq, hpx, hqx, hdiff⟩
  have hxp : x ∈ ball p r := mem_ball_comm.mp hpx
  have hxq : x ∈ ball q r := mem_ball_comm.mp hqx
  filter_upwards [hU.mem_nhds hx, isOpen_ball.mem_nhds hxp, isOpen_ball.mem_nhds hxq]
    with y hy hyp hyq
  exact ⟨hy, p, hp, q, hq, mem_ball_comm.mp hyp,
    mem_ball_comm.mp hyq, hdiff⟩

/-- A factor two in the threshold leaves room for uniform convergence.
No regularity of the approximating measures is used in this step. -/
theorem exc_stable {wi : ℕ → E → ℝ} (hw : TendstoUniformlyOn wi w atTop D)
    (ha : 0 < a) : ∀ᶠ i in atTop, Exc U D w r (2 * a) ⊆ Exc U D (wi i) r a := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw (a/2) (half_pos ha)] with i hi
  rintro x ⟨hx, p, hp, q, hq, hpx, hqx, hdiff⟩
  refine ⟨hx, p, hp, q, hq, hpx, hqx, ?_⟩
  have h1 := hi p hp
  have h2 := hi q hq
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith only [h1.2, h2.1, hdiff]

theorem bound_off_exc {x : E} (hx : x ∈ U) (hUD : U ⊆ D)
    (hr : 0 < r) (hball : closedBall x (r / 2) ⊆ D)
    (hout : x ∉ Exc U D w r a) (y : E) (hy : y ∈ closedBall x (r / 2)) :
    w x - w y ≤ a := by
  apply le_of_not_gt
  exact fun h => hout ⟨hx, x, hUD hx, y, hball hy, mem_ball_self hr,
    mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (half_lt_self hr)), h⟩

variable [NormedSpace ℝ E] [MeasurableSpace E] [LocallyCompactSpace E]

/-- Section 6.5, from the normalized finite-row estimates to flatness almost
everywhere for the possibly singular limit. Here r is the test radius and e is
the allowed oscillation divided by r. -/
theorem flat_of_moving_sampling
    {μ : Measure E} [Measure.Regular μ] {μi : ℕ → Measure E}
    (hU : IsOpen U) (hUm : MeasurableSet U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hweak : ∀ W K : Set E, IsOpen W → W ⊆ K → IsCompact K → K ⊆ D →
      μ W ≤ liminf (fun i => μi i W) atTop)
    (hc : ConcaveOn ℝ D w) (wi : ℕ → E → ℝ) (hw : TendstoUniformlyOn wi w atTop D)
    (r e : ℕ → ℝ) (hr : ∀ k, 0 < r k) (he : ∀ k, 0 < e k)
    (hr0 : Tendsto r atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (A : ℕ → ℕ → Set E)
    (hbad : ∀ k, ∀ᶠ i in atTop, Exc U D (wi i) (r k) (e k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C : ℝ≥0∞) (hfin : C ≠ ∞)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C) :
    ∀ᵐ x ∂μ.restrict U, HasFDerivAt w (0 : E →L[ℝ] ℝ) x := by
  let G (k : ℕ) := Exc U D w (r k) (2 * (e k * r k))
  have hsub (k : ℕ) : G k ⊆ D := fun _ hx => hUD hx.1
  have hcap (k : ℕ) (K : Set E) (hK : K ⊆ G k) (_ : IsCompact K) :
      ∀ᶠ i in atTop, μi i K ≤ μi i (A i k) := by
    filter_upwards [exc_stable (U := U) (r := r k) hw (mul_pos (he k) (hr k)), hbad k]
      with i hi hbi
    exact (measure_mono (hK.trans hi)).trans (measure_mono_ae hbi)
  have hsum := moving_tsum_le D G (fun _ => isOpen_exc hU) hsub hweak A hcap N hN C hC
  have hrest : (∑' k, (μ.restrict U) (G k)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin ((tsum_le_tsum fun k =>
      Measure.restrict_le_self (s := U) (μ := μ) (G k)).trans hsum)
  have hs (x : E) (hx : x ∈ U) : ∀ᶠ k in atTop, closedBall x (r k / 2) ⊆ D := by
    obtain ⟨δ, hδ, hsub'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds (hUD hx))
    filter_upwards [hr0.eventually (gt_mem_nhds hδ)] with k hk
    exact (closedBall_subset_closedBall ((half_lt_self (hr k)).trans hk).le).trans hsub'
  refine ae_flat_of_sampling _ hc G (fun k => r k / 2) (fun k => 4 * e k) hrest
    (Eventually.of_forall fun k => half_pos (hr k)) ?_
    (ae_restrict_of_forall_mem hUm hs) (ae_restrict_of_forall_mem hUm ?_)
  · simpa using he0.const_mul (4 : ℝ)
  · intro x hx
    filter_upwards [hs x hx] with k hk
    intro hout y hy
    have h := bound_off_exc hx hUD (hr k) hk hout y hy
    exact h.trans_eq (by ring)

end YauGap.Limit
