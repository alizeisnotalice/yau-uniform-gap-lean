module

public import YauGap.RayleighHilbertWeak
public import YauGap.Rellich.Compact

@[expose] public noncomputable section

open scoped MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))}

/-- A compact positive-dimensional hypersurface has a normalized weak Rayleigh pair.
Both components are strong (L^2) limits of the same normalized minimizing sequence. -/
theorem exists_weakRayleighPair (hM : Hypersurface M) (hn : 0 < n) :
    ∃ (s : RayleighMinSequence M) (u : Lp ℝ 2 (surfaceMeasure M))
      (v : Lp (E (n + 2)) 2 (surfaceMeasure M)),
      Tendsto (s.valuesL2 hM) atTop (𝓝 u) ∧ Tendsto (s.gradientsL2 hM) atTop (𝓝 v) ∧
        IsWeakRayleighPair hM u v := by
  obtain ⟨s⟩ := exists_rayleighMinSequence hM hn
  obtain ⟨B, hB⟩ := s.exists_energy_bound
  obtain ⟨u, k, hk, hu⟩ := Rellich.exists_surfaceL2_subsequence hM s.toFun s.smooth
    (fun j => (s.mass_one j).le) hB
  let t := s.reindex k hk.tendsto_atTop
  have ht : Tendsto (t.valuesL2 hM) atTop (𝓝 u) := hu
  obtain ⟨v, hv, hweak⟩ := exists_weakRayleighPair_of_values_tendsto hM t ht
  exact ⟨t, u, v, ht, hv, hweak⟩

end YauGap
