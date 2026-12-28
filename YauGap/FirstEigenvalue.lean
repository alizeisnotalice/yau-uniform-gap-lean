module

public import YauGap.Regularity.Interior
public import YauGap.Green.WeakLimit
public import YauGap.UniformGap

/-! # The Rayleigh infimum is the first classical positive eigenvalue -/

@[expose] public noncomputable section

namespace YauGap

open MeasureTheory Filter Set
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))}

/-- The infimum over nonzero smooth mean-zero functions is attained in
the positive classical spectrum defined by the induced metric in all charts. -/
theorem firstRayleighValue_isLeast (hM : Hypersurface M) (hn : 0 < n) :
    IsLeast (positiveSpectrum M) (firstRayleighValue M) := by
  obtain ⟨s, u, v, hu, hv, hw⟩ := exists_weakRayleighPair hM hn
  let w : Regularity.WeakSolution hM (firstRayleighValue M) u v :=
    ⟨s.toFun, s.smooth, hu, hv, hw.weak_equation⟩
  obtain ⟨F, hF, hFu⟩ := w.smooth_representative hn
  rw [← hFu] at hu
  exact Green.least_of_smooth_limit hM hn s hF hu hv

theorem firstRayleighValue_attained (hM : Hypersurface M) (hn : 0 < n) :
    ∃ f, RayleighTest M f ∧ rayleighQuotient M f = firstRayleighValue M :=
  (Green.least_iff_attained hM hn).mp (firstRayleighValue_isLeast hM hn)

/-- The sequential obstruction can use the Rayleigh infima without any
spectral existence hypotheses. -/
theorem approachesThreshold_iff (hn : 0 < n) :
    ApproachesThreshold n ↔
      ∃ M : ℕ → Set (E (n+2)), (∀ j, Hypersurface (M j)) ∧
        Tendsto (fun j => firstRayleighValue (M j)) atTop (𝓝 ((n : ℝ) / 2)) := by
  constructor
  · rintro ⟨M, l, hM, hl⟩
    exact ⟨M, fun j => (hM j).1,
      hl.congr fun j => (hM j).2.unique (firstRayleighValue_isLeast (hM j).1 hn)⟩
  · rintro ⟨M, hM, hl⟩
    exact ⟨M, fun j => firstRayleighValue (M j),
      fun j => ⟨hM j, firstRayleighValue_isLeast (hM j) hn⟩, hl⟩

theorem gap_iff_rayleigh (hn : 0 < n) :
    Gap n ↔ ∃ c : ℝ, 0 < c ∧ ∀ M : Set (E (n+2)), Hypersurface M →
      (n : ℝ) / 2 + c ≤ firstRayleighValue M := by
  constructor
  · rintro ⟨c, hc, hh⟩
    refine ⟨c, hc, fun M hM => ?_⟩
    obtain ⟨l, hl, hle⟩ := hh M hM
    exact hle.trans_eq (hl.unique (firstRayleighValue_isLeast hM hn))
  · rintro ⟨c, hc, hh⟩
    exact ⟨c, hc, fun M hM =>
      ⟨firstRayleighValue M, firstRayleighValue_isLeast hM hn, hh M hM⟩⟩

end YauGap
