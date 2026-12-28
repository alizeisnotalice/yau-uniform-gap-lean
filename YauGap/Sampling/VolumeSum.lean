module

public import YauGap.Sampling.VolumeDyadic
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace YauGap.Sampling

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

/-- The trace term retains its shell-localized windows and is counted with
their linear-in-shell-index overlap. The heat errors use the global bound
at each scale and are summed with squared dyadic radii. -/
theorem volume_trace_and_heat_sum_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W : ℕ → ℕ → Set X) (g : X → ℝ≥0∞) (e : ℕ → X → ℝ≥0∞)
    (R : ℝ) (M p : ℕ) (E : ℝ≥0∞) (hW : ∀ j k, MeasurableSet (W j k))
    (hg : Measurable g)
    (hwindow : ∀ k x (s : Finset ℕ),
      (s.filter (fun j => x ∈ W j k)).card ≤ M + (k + 1) * p + 1)
    (herror : ∀ j, (∫⁻ x, e j x ∂μ) ≤ E * ENNReal.ofReal (volumeDyadicRadius R j ^ 2)) :
    (∑' k : ℕ, ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ∫⁻ x in W j k, (g x + e j x) ∂μ) ≤
      (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * p + 1 : ℕ) : ℝ≥0∞)) *
        (∫⁻ x, g x ∂μ) +
      (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) *
        (E * ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius R j ^ 2)) := by
  let w (k : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ k
  let L (k : ℕ) : ℝ≥0∞ := ((M + (k + 1) * p + 1 : ℕ) : ℝ≥0∞)
  let G := ∫⁻ x, g x ∂μ
  let H := E * ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius R j ^ 2)
  have hG (k : ℕ) : (∑' j, ∫⁻ x in W j k, g x ∂μ) ≤ L k * G :=
    tsum_setLIntegral_le_of_card_overlap μ (fun j => W j k) g (fun j => hW j k) hg _
      (hwindow k)
  have hH (k : ℕ) : (∑' j, ∫⁻ x in W j k, e j x ∂μ) ≤ H := by
    dsimp [H]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro j
    exact (setLIntegral_le_lintegral (W j k) (e j)).trans (herror j)
  change (∑' k : ℕ, ∑' j : ℕ, w k * ∫⁻ x in W j k, (g x + e j x) ∂μ) ≤
    (∑' k : ℕ, w k * L k) * G + (∑' k : ℕ, w k) * H
  calc
    (∑' k : ℕ, ∑' j : ℕ, w k * ∫⁻ x in W j k, (g x + e j x) ∂μ) =
        ∑' k : ℕ, w k * ((∑' j : ℕ, ∫⁻ x in W j k, g x ∂μ) +
          ∑' j : ℕ, ∫⁻ x in W j k, e j x ∂μ) := by
      apply tsum_congr
      intro k
      rw [ENNReal.tsum_mul_left, ← tsum_add]
      simp_rw [lintegral_add_left hg]
    _ ≤ ∑' k : ℕ, w k * (L k * G + H) := by
      apply tsum_le_tsum
      intro k
      change w k * ((∑' j : ℕ, ∫⁻ x in W j k, g x ∂μ) +
        ∑' j : ℕ, ∫⁻ x in W j k, e j x ∂μ) ≤ w k * (L k * G + H)
      gcongr
      · exact hG k
      · exact hH k
    _ = (∑' k : ℕ, w k * L k) * G + (∑' k : ℕ, w k) * H := by
      simp_rw [mul_add, ← mul_assoc (w _) (L _) G]
      rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]

/-- Both constants of the summation are finite at every fixed largest
radius. In particular, the trace term needs no global lower density. -/
theorem volume_trace_and_heat_constants_ne_top (R : ℝ) (M p : ℕ) :
    ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * p + 1 : ℕ) : ℝ≥0∞)) ≠ ∞) ∧
    ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) *
      (∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius R j ^ 2)) ≠ ∞) := by
  refine ⟨volumeShell_weighted_overlap_tsum_ne_top M p, ENNReal.mul_ne_top ?_ ?_⟩
  · rw [ENNReal.tsum_geometric]
    finiteness [(tsub_pos_iff_lt.2 (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)).ne']
  · exact volumeDyadic_squared_tsum_ne_top R

end YauGap.Sampling
