module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Filter Metric Set
open scoped Topology ContDiff

/-- A fixed smooth cutoff of the normal collar coordinate. -/
noncomputable def volumeCollarBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise function in a flat product chart. -/
noncomputable def volumePiecewiseTrace (a b : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  if 0 ≤ p.2 then a p else b p

/-- Smooth the piecewise function by making it constant in the normal
coordinate near the common trace and leaving it unchanged off the collar. -/
noncomputable def volumeCollarApprox (a b : E × ℝ → ℝ) (ε : ℝ) (p : E × ℝ) : ℝ :=
  let w := volumeCollarBump (p.2 / ε)
  w * a (p.1, 0) + (1 - w) * volumePiecewiseTrace a b p

/-- The approximant is exactly the common trace on the zero section. -/
@[simp] theorem volumeCollarApprox_at_trace (a b : E × ℝ → ℝ) (ε : ℝ) (x : E) :
    volumeCollarApprox a b ε (x, 0) = a (x, 0) := by
  have h_one : volumeCollarBump 0 = 1 := volumeCollarBump.one_of_mem_closedBall
    (mem_closedBall_self (by norm_num [volumeCollarBump]))
  simp [volumeCollarApprox, h_one]

/-- Around the trace the cutoff is constant. Off the trace, the branch
is locally fixed. This produces a smooth ambient approximation with
no gluing condition on the normal derivatives. -/
theorem contDiff_volumeCollarApprox (a b : E × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (volumeCollarApprox a b ε) := by
  let w (p : E × ℝ) := volumeCollarBump (p.2 / ε)
  let a₀ (p : E × ℝ) := a (p.1, 0)
  have h_w : ContDiff ℝ ∞ w := volumeCollarBump.contDiff.comp
    (contDiff_snd.div_const _)
  have h_a₀ : ContDiff ℝ ∞ a₀ := ha.comp (contDiff_fst.prodMk contDiff_const)
  have h_pos : ContDiff ℝ ∞ (fun p => w p * a₀ p + (1 - w p) * a p) :=
    (h_w.mul h_a₀).add ((contDiff_const.sub h_w).mul ha)
  have h_neg : ContDiff ℝ ∞ (fun p => w p * a₀ p + (1 - w p) * b p) :=
    (h_w.mul h_a₀).add ((contDiff_const.sub h_w).mul hb)
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_trichotomy p.2 0 with h_lt | h_eq | h_gt
  · apply h_neg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h_lt] with q hq
    have hq' : ¬ 0 ≤ q.2 := not_le_of_gt hq
    simp only [volumeCollarApprox, volumePiecewiseTrace, hq', if_false, w, a₀]
  · apply h_a₀.contDiffAt.congr_of_eventuallyEq
    have h_open : IsOpen {q : E × ℝ | |q.2 / ε| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.div_const _)) continuous_const
    have h_mem : p ∈ {q : E × ℝ | |q.2 / ε| < 1} := by simp [h_eq]
    filter_upwards [h_open.mem_nhds h_mem] with q hq
    have h_one : w q = 1 := volumeCollarBump.one_of_mem_closedBall (by
      change dist (q.2 / ε) 0 ≤ 1
      rw [Real.dist_eq, sub_zero]
      exact le_of_lt hq)
    change w q * a₀ q + (1 - w q) * volumePiecewiseTrace a b q = a₀ q
    rw [h_one, one_mul, sub_self, zero_mul, add_zero]
  · apply h_pos.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h_gt] with q hq
    have hq' : 0 ≤ q.2 := le_of_lt hq
    simp only [volumeCollarApprox, volumePiecewiseTrace, hq', if_true, w, a₀]

/-- The approximation is unchanged outside the stated collar width. -/
theorem volumeCollarApprox_eq_outside (a b : E × ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : E × ℝ) (hp : 2 * ε ≤ |p.2|) :
    volumeCollarApprox a b ε p = volumePiecewiseTrace a b p := by
  have h_width : 2 ≤ |p.2 / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    exact hp
  have h_zero : volumeCollarBump (p.2 / ε) = 0 := volumeCollarBump.zero_of_le_dist (by
    change 2 ≤ dist (p.2 / ε) 0
    rwa [Real.dist_eq, sub_zero])
  simp [volumeCollarApprox, h_zero]

/-- Common-trace normal Lipschitz bounds imply uniform convergence of
the collar approximation, with an explicit width times slope bound. -/
theorem volumeCollarApprox_abs_sub_le (a b : E × ℝ → ℝ) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (p : E × ℝ)
    (ha : |a p - a (p.1, 0)| ≤ L * |p.2|)
    (hb : |b p - a (p.1, 0)| ≤ L * |p.2|) :
    |volumeCollarApprox a b ε p - volumePiecewiseTrace a b p| ≤ 2 * L * ε := by
  by_cases hp : 2 * ε ≤ |p.2|
  · rw [volumeCollarApprox_eq_outside a b hε p hp, sub_self, abs_zero]
    positivity
  · let w := volumeCollarBump (p.2 / ε)
    have hw : 0 ≤ w := volumeCollarBump.nonneg
    have hw1 : w ≤ 1 := volumeCollarBump.le_one
    have h_piece : |volumePiecewiseTrace a b p - a (p.1, 0)| ≤ L * |p.2| := by
      unfold volumePiecewiseTrace
      split <;> assumption
    have h_eq : volumeCollarApprox a b ε p - volumePiecewiseTrace a b p =
        w * (a (p.1, 0) - volumePiecewiseTrace a b p) := by
      change w * a (p.1, 0) + (1 - w) * volumePiecewiseTrace a b p - volumePiecewiseTrace a b p = _
      ring
    rw [h_eq, abs_mul, abs_of_nonneg hw, abs_sub_comm]
    calc
      _ ≤ 1 * (L * |p.2|) := mul_le_mul hw1 h_piece (abs_nonneg _) zero_le_one
      _ ≤ L * (2 * ε) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left (le_of_not_ge hp) hL
      _ = _ := by ring

/-- The ambient differentials agree pointwise outside the closed
collar, since the two functions agree in a whole neighborhood there. -/
theorem fderiv_volumeCollarApprox_eq_outside (a b : E × ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : E × ℝ) (hp : 2 * ε < |p.2|) :
    fderiv ℝ (volumeCollarApprox a b ε) p = fderiv ℝ (volumePiecewiseTrace a b) p := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds hp]
    with q hq
  exact volumeCollarApprox_eq_outside a b hε q (le_of_lt hq)

end YauGap.Sampling
