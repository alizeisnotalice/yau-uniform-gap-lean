module

public import YauGap.Sampling.VolumeFiniteCutoffs
public import YauGap.Sampling.VolumeCollarPatch
public import YauGap.Definitions

@[expose] public section

namespace YauGap.Sampling

open Filter Function Metric Set
open scoped BigOperators ContDiff Topology

/-- A continuous piecewise-smooth sphere profile given by the collar
patches has a smooth ambient representative of its common trace.
Only the trace is extended by this construction. -/
theorem exists_smooth_volumeTraceRepresentative
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {ι : Type*} {n : ℕ} {M : Set (E (n + 2))} (hM : Hypersurface M)
    (z : sphere (0 : E (n + 2)) 1 → ℝ)
    (O : ι → Set (E (n + 2))) (hO : ∀ i, IsOpen (O i)) (h_cover : M ⊆ ⋃ i, O i)
    (Y : ι → E (n + 2) → E' × ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
    (a b : ι → E' × ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h_common : ∀ i u, a i (u, 0) = b i (u, 0))
    (h_repr : ∀ i (x : sphere (0 : E (n + 2)) 1), x.1 ∈ M → x.1 ∈ O i →
      z x = volumePiecewiseTrace (a i) (b i) (Y i x.1))
    (h_interface : ∀ i x, x ∈ M → x ∈ O i → (Y i x).2 = 0) :
    ∃ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x : sphere (0 : E (n + 2)) 1, x.1 ∈ M → f x.1 = z x := by
  classical
  obtain ⟨I, ψ, hψ, _, h_sum⟩ := exists_finite_smooth_cutoffs_of_isCompact
    hM.1 O hO h_cover
  let f (x : E (n + 2)) := ∑ i : I, ψ i x * a i.1 (Y i.1 x)
  have h_local (i : I) : ContDiff ℝ ∞ (fun x => ψ i x * a i.1 (Y i.1 x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (ψ i)
    · exact (hψ i).1.contDiffAt.mul ((ha i.1).contDiffAt.comp x
        ((hY i.1).contDiffAt ((hO i.1).mem_nhds ((hψ i).2.2 hx))))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ψ i)).isOpen_compl.mem_nhds hx] with y hy
      have h0 : ψ i y = 0 := notMem_support.1 (fun h => hy (subset_closure h))
      rw [h0, zero_mul]
  refine ⟨f, ContDiff.sum (fun i _ => h_local i), ?_⟩
  intro x hx
  calc
    _ = ∑ i : I, ψ i x.1 * z x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ψ i x.1 = 0
      · simp [hi]
      · have h_mem : x.1 ∈ O i.1 := (hψ i).2.2 (subset_closure hi)
        have h_normal := h_interface i.1 x.1 hx h_mem
        have h_eq := h_repr i.1 x hx h_mem
        rw [volumePiecewiseTrace] at h_eq
        have h_side : 0 ≤ (Y i.1 x.1).2 := h_normal.symm ▸ le_rfl
        rw [if_pos h_side] at h_eq
        rw [h_eq]
    _ = _ := by rw [← Finset.sum_mul, h_sum x.1 hx, one_mul]

end YauGap.Sampling
