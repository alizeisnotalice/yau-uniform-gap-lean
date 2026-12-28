module

public import YauGap.Normal.Scale
public import YauGap.Spectral.NormalChainBulkPair

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Normal

variable {n : ℕ} {M : Set (E (n+2))}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem normal_chain_filter_norm (T : PositiveCompact H) {s : ℝ} (hs : 0 < s)
    (x : H) : ‖T.P s x‖ ≤ ‖x‖ ∧ ‖T.R s x‖ ≤ ‖x‖ := by
  have h := T.norm_split hs x
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) (norm_nonneg _),
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (norm_nonneg _)⟩

/-- The true finite normal-frequency chain produced from a selected
smooth surface trace. The central vector differs from the selected
trace by at most a fixed multiple of its normal midpoint defect. -/
theorem normal_chain_actual_scale_filters (hM : Hypersurface M) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (p : ℕ) (x : testSpace hM) :
    let A (j : ℤ) := scaleFilter hM hn p j x r
    (∀ j, -(p : ℤ) ≤ j → j < p →
      IsNormalPair hM (embed hM (A j)).val (r • (embed hM (A (j+1))).val)) ∧
    (∀ j, ‖embed hM (A j)‖ ≤ (4 : ℝ)^p * ‖embed hM x‖) ∧
    (∀ j, B hM (A j) (A j) ≤ (16 : ℝ)^p * B hM x x) ∧
    ‖embed hM (A 0) - embed hM x‖ ≤ ((4 : ℝ)^(p+1)-1) *
      ‖(2 : ℝ) • (inverseNormal hM).P r⁻¹ (embed hM x) - embed hM x‖ := by
  let T := inverseNormal hM
  let s := r⁻¹
  have hs : 0 < s := inv_pos.mpr hr
  have hS (y : centered hM) := normal_chain_filter_norm T hs y
  let A (j : ℤ) := scaleFilter hM hn p j x r
  refine ⟨fun j hj₁ hj₂ => scaleFilter_graph hM hn p j x hr hj₁ hj₂, ?_, ?_, ?_⟩
  · intro j
    change ‖embed hM (A j)‖ ≤ _
    rw [embed_scaleFilter hM hn p j x hr]
    exact (normal_chain_resolvent_bounds T hs 0 (fun _ _ => by simp) (fun _ => by simp)
      (fun _ => by simp) p j (embed hM x)).1
  · intro j
    let P := Normal.P hM hn (Real.exp (-(Real.log r)))
    let R := Normal.R hM hn (Real.exp (-(Real.log r)))
    have hpos := Real.exp_pos (-(Real.log r))
    have h₁ (y : testSpace hM) := H1_contract hM hn hpos y
    have hB (y : testSpace hM) := B_contract hM hn hpos y
    exact (normal_chain_balanced_bounds (B hM).toBilinForm P R
      (fun y => (h₁ y).1) (fun y => (h₁ y).2)
      (fun y => (hB y).1) (fun y => (hB y).2)
      p ((p : ℤ)-j).toNat ((p : ℤ)+j).toNat x).2
  · change ‖embed hM (A 0) - embed hM x‖ ≤ _
    rw [embed_scaleFilter hM hn p 0 x hr]
    simpa only [normalChainResolventFilter, Int.toNat_natCast, sub_zero, add_zero, T, s,
      ContinuousLinearMap.coe_coe] using
      normal_chain_balanced_midpoint_error (T.P s).toLinearMap (T.R s).toLinearMap (T.split hs)
        (fun y => (hS y).1) (fun y => (hS y).2) p (embed hM x)

end YauGap.Spectral
