module

public import YauGap.Frequency.PhysicalFilters
public import YauGap.Limit.GluedGreenDistribution
public import YauGap.Limit.AccessibleTruncatedSequence

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent Limit Harmonic Separation Intrinsic Geometry Hodge

variable {n : ℕ}

/-- The actual chosen filtered physical sequence, with both potentials
formed from the one specified smooth normalized input at each index. -/
def filteredPhysicalSequence (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ → SmoothPhysicalTrace n) (κ σ : ℕ → ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i) :
    PhysicalNormalSequence n :=
  let j i := filterJ (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
  let f i := filterF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
  physicalSequenceOfNormal hn M hM (fun i=> (j i).value) (fun i=> (f i).value)
    (fun i=> (j i).smooth) (fun i=> (f i).smooth)
    κ σ (fun i=>(hκ i).le) hσ
    (fun i=>(filtered_adjacent_pairs (hM i) hn (hκ i) (hσ i) (u i)).2.1)

theorem filteredPhysicalSequence_distribution_w (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ → SmoothPhysicalTrace n) (κ σ : ℕ → ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i) (i : ℕ)
    {φ : E (n+2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
    (∫ q,(P.A i).value q * roundLaplacian φ q ∂sphereVolume n) =
      -((σ i)⁻¹ * (∫ q,P.f i q * φ q ∂P.area i)) := by
  let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
  exact actual_normalPair_distribution_centered (P.hM i) (P.hc i) (P.ha i) (P.hf i)
    (P.A i) (P.hκ i) (P.hσ i) (P.pair i) hφ

theorem filteredPhysicalSequence_distribution_V (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ → SmoothPhysicalTrace n) (κ σ : ℕ → ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i) (i : ℕ)
    {φ : E (n+2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
    let xf := filterXF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
    (∫ q,(P.B i).value q * roundLaplacian φ q ∂sphereVolume n) =
      -((σ i)⁻¹ * (∫ q,xf.value q * φ q ∂P.area i)) := by
  let P := filteredPhysicalSequence hn M hM u κ σ hκ hσ
  let xf := filterXF (hM i) hn (div_pos (hσ i) (hκ i)) (u i)
  have hp := (filtered_adjacent_pairs (hM i) hn (hκ i) (hσ i) (u i)).2.2.1
  exact actual_normalPair_distribution_centered (P.hM i) (P.hc i) (P.hf i)
    xf.smooth (P.B i) (P.hκ i) (P.hσ i) hp hφ

/-- Exact contradiction receiver for the real selected sequence. The
estimates on the input data still have to be produced by §§3–6; they are
not encoded as a replacement for the uniform-gap statement. -/
theorem no_accessible_filtered_physical_sequence (hn : 0<n)
    {θ : ℝ} (hθ : 0<θ) (hθsmall : 20*θ≤1/4) (L : NNReal)
    (hLθ : 40*θ*(L:ℝ)≤1/4) :
    ∃ δ₀ : ℝ, 0<δ₀ ∧ δ₀≤1/3 ∧ ∀ δ : ℝ, 0<δ → δ≤δ₀ →
      ∀ (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
      (u : ℕ → SmoothPhysicalTrace n) (κ σ : ℕ → ℝ)
      (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i),
      AccessibleTruncatedPhysicalData (filteredPhysicalSequence hn M hM u κ σ hκ hσ) δ θ L →
      False := by
  obtain ⟨δ₀,hδ₀,hδupper,H⟩ := no_accessible_truncated_physical_normalPair_sequence hn hθ hθsmall L hLθ
  exact ⟨δ₀,hδ₀,hδupper,fun δ hd hdd M hM u κ σ hκ hσ T =>
    H δ hd hdd (filteredPhysicalSequence hn M hM u κ σ hκ hσ) T⟩

end YauGap.Frequency
