module
public import YauGap.RootGapSamplingReduction
public import YauGap.Frequency.Selection
public import YauGap.Limit.Blowup
public import YauGap.Contacts

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap

/-- The all-index comparison statement is a logical consequence of the
proved gap; a nonempty low band is independently established on the
common tail by Frequency.selection_tail, not asserted at early indices. -/
theorem root_selection_from_gap {n:ℕ}(hgap:Gap n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (l : ℕ → ℝ) (hl : ∀ i, IsLeast (positiveSpectrum (M i)) (l i))
    (hlim : Tendsto l atTop (𝓝 ((n:ℝ)/2))) : Frequency.Selected M := by
  exact False.elim (((gap_iff_no_threshold_sequence n).mp hgap).2
    ⟨M,l,fun i=>⟨hM i,hl i⟩,hlim⟩)

end YauGap
