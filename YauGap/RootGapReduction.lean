module

public import YauGap.ChoiWang
public import YauGap.Normalization.PhysicalSelectionFinal

/-! # Fixed-dimension gap assembly

An actual approaching sequence produces the selected normalized physical
configuration. This is a reduction, not yet a proof that such a configuration
is impossible. The latter must be supplied by the physical sampling and
rotation argument on the same configuration. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace YauGap

open Normalization

/-- No hypothesis on the sequence beyond actual hypersurfaces and actual
first positive eigenvalues approaching the threshold. -/
theorem approachesThreshold_selectedPhysical {n : ℕ} (hn : 2 ≤ n)
    (h : ApproachesThreshold n) :
    ∃ (M : ℕ → Set (E (n + 2))) (hM : ∀ i, Hypersurface (M i)),
      Nonempty (SelectedPhysicalData M hM) := by
  obtain ⟨M, l, hM, ht⟩ := h
  let hSurf : ∀ i, Hypersurface (M i) := fun i => (hM i).1
  have hn' : 0 < n := by omega
  have hRayleigh : Tendsto (fun i => firstRayleighValue (M i)) atTop
      (𝓝 ((n : ℝ) / 2)) := by
    exact ht.congr fun i => (hM i).2.unique (firstRayleighValue_isLeast (hSurf i) hn')
  exact ⟨M, hSurf, exists_actual_selected_physical_data hn' M hSurf hRayleigh⟩

/-- The final assembly consumes a genuine contradiction for *every* selected
physical configuration. The parameter in `Gap` is chosen before the surface. -/
theorem gap_of_no_selectedPhysical {n : ℕ} (hn : 2 ≤ n)
    (hexclude : ∀ (M : ℕ → Set (E (n + 2))) (hM : ∀ i, Hypersurface (M i)),
      SelectedPhysicalData M hM → False) : Gap n := by
  have hn' : 0 < n := by omega
  apply (gap_iff_no_approach hn').2
  intro h
  obtain ⟨M, hM, ⟨P⟩⟩ := approachesThreshold_selectedPhysical hn h
  exact hexclude M hM P

end YauGap
