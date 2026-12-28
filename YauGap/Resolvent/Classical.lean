module

public import YauGap.Resolvent.Closability
public import YauGap.Resolvent.Discrete
public import YauGap.Regularity.Interior

/-! # Smooth representatives of all modes of the compact surface resolvent -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

theorem IsWeakEigenvector.smooth (hM : Hypersurface M) (hn : 0 < n)
    {a : ℝ} {p : graphClosure hM} (hp : IsWeakEigenvector hM a p) :
    ∃ (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f),
      smoothGraphVector hM f hf = p ∧ Green.IsLaplacian M f (fun x => -(a * f x)) := by
  obtain ⟨s, hs, hu, hv⟩ := graph_approximation hM p
  let w : Regularity.WeakSolution hM a (Jambient hM p) p.val.snd :=
    ⟨s, hs, hu, hv, hp.test hM⟩
  obtain ⟨f, hf, hrep⟩ := w.smooth_representative hn
  have he : smoothGraphVector hM f hf = p := injective_Jambient hM hrep
  refine ⟨f, hf, he, Green.eigenfunction_of_weak hM hf ?_⟩
  intro g hg
  rw [← inner_surfaceGradientL2 hM (hf.of_le (by simp)) (hg.of_le (by simp)),
    ← inner_surfaceL2 hM hf.continuous hg.continuous]
  rw [← he] at hp
  exact hp.test hM g hg

/-- The inverse resolvent eigenvalue minus one is the eigenvalue of
the negative Laplace–Beltrami operator. -/
def eigenvalue {hM : Hypersurface M} (i : SpectralIndex hM) : ℝ := i.1⁻¹ - 1

theorem eigenvalue_nonneg (hM : Hypersurface M) (i : SpectralIndex hM) :
    0 ≤ eigenvalue i := by
  obtain ⟨p, _, hp⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  exact hp.nonneg hM

theorem classical_basis (hM : Hypersurface M) (hn : 0 < n) (i : SpectralIndex hM) :
    ∃ (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f),
      surfaceL2 hM f hf.continuous = fullSpectralBasis hM i ∧
      Green.IsLaplacian M f (fun x => -(eigenvalue i * f x)) := by
  obtain ⟨p, he, hp⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  obtain ⟨f, hf, rfl, hl⟩ := hp.smooth hM hn
  exact ⟨f, hf, he, hl⟩

theorem finite_bounded_modes (hM : Hypersurface M) (B : ℝ) :
    {i : SpectralIndex hM | eigenvalue i ≤ B}.Finite :=
  finite_weak_indices_below hM B

end YauGap.Resolvent
