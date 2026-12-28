module
public import YauGap.Limit.ActualSamplingFinal
public import YauGap.RootGapChallengeBridge

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap

theorem uniform_gap :
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ M : Set (E (n + 2)),
      Hypersurface M → ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧
        (n : ℝ) / 2 + c ≤ l := by
  intro n hn
  exact gap_of_no_selectedPhysical hn (fun _ _ P=>Limit.no_selected_physical_data P hn)

namespace Frequency

variable {n : ℕ}

theorem selection (hn : 2 ≤ n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (l : ℕ → ℝ) (hl : ∀ i, IsLeast (positiveSpectrum (M i)) (l i))
    (hlim : Tendsto l atTop (𝓝 ((n:ℝ)/2))) : Selected M :=
  root_selection_from_gap (uniform_gap n hn) M hM l hl hlim

end Frequency
end YauGap
