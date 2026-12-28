module

public import YauGap.Geometry.ReillyVariational
public import YauGap.FirstEigenvalue

@[expose] public section

open scoped ContDiff MeasureTheory
open MeasureTheory

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Given smooth scalar representatives of the actual Dirichlet extensions of
smooth data, the Choi–Wang inequality holds for the induced positive spectrum. -/
theorem positiveSpectrum_gt_half_of_side_regularities
    (hn : 0 < n) (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    (hRep : ∀ (s : Bool) (a : LocalAmbient n → ℝ) (ha : ContDiff ℝ ∞ a),
      ∃ F : LocalAmbient n → ℝ, ∃ _ : ContDiff ℝ ∞ F,
        ∀ᵐ q ∂Harmonic.sideMeasure (Separation.region M c s),
          Regularity.valueSlot (Harmonic.harmonicSideJet (Separation.region M c s) a ha q) = F q)
    {l : ℝ} (hl : l ∈ positiveSpectrum M) :
    (n : ℝ) / 2 < l := by
  obtain ⟨a, ha, hne, he⟩ := Green.eigenfunction_of_mem hM hl
  simp only [← neg_mul] at he
  exact variational_eigenvalue_gt_half_of_ae_valueSlot hn hM hc ha hl.1 hne he
    (fun s => hRep s a ha)

/-- The bound applies in particular to the attained smooth Rayleigh infimum. -/
theorem firstRayleighValue_gt_half_of_side_regularities
    (hn : 0 < n) (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    (hRep : ∀ (s : Bool) (a : LocalAmbient n → ℝ) (ha : ContDiff ℝ ∞ a),
      ∃ F : LocalAmbient n → ℝ, ∃ _ : ContDiff ℝ ∞ F,
        ∀ᵐ q ∂Harmonic.sideMeasure (Separation.region M c s),
          Regularity.valueSlot (Harmonic.harmonicSideJet (Separation.region M c s) a ha q) = F q) :
    (n : ℝ) / 2 < firstRayleighValue M :=
  positiveSpectrum_gt_half_of_side_regularities hn hM hc hRep (firstRayleighValue_isLeast hM hn).1

end

end YauGap.Geometry
