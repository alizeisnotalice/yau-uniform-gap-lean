module

public import YauGap.Spectral.NormalChainResolvent

@[expose] public section

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An exact reciprocal graph pair satisfies the manuscript's
midpoint-defect bound. This follows directly from the inverse and
its Hilbert contraction. -/
theorem normal_chain_midpoint_of_reciprocal (T : Normal.PositiveCompact H)
    {s : ℝ} (hs : 0 < s) (g q : H) (hGraph : T.op q = s • g) :
    (2 : ℝ) • T.P s g - g = T.P s (g-q) ∧
      ‖(2 : ℝ) • T.P s g - g‖ ≤ ‖q-g‖ := by
  have hInv : T.flux s (g+q) = s⁻¹ • q := by
    apply (T.flux_iff hs _ _).2
    rw [map_smul, hGraph, inv_smul_smul₀ hs.ne', smul_inv_smul₀ hs.ne']
  have hMass : T.R s (g+q) = q := by
    change s • T.flux s (g+q) = q
    rw [hInv, smul_inv_smul₀ hs.ne']
  have hSum : T.P s g + T.P s q = g := by
    have h := T.split hs (g+q)
    rw [map_add, hMass] at h
    exact add_right_cancel h
  have hVec : (2 : ℝ) • T.P s g - g = T.P s (g-q) := by
    calc
      _ = (2 : ℝ) • T.P s g - (T.P s g + T.P s q) :=
        congrArg (fun x => (2 : ℝ) • T.P s g - x) hSum.symm
      _ = _ := by rw [map_sub, two_smul]; abel
  refine ⟨hVec, ?_⟩
  rw [hVec, ← norm_sub_rev g q]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h := T.norm_split hs (g-q)
  linarith only [h, sq_nonneg ‖T.R s (g-q)‖]

end YauGap.Spectral
