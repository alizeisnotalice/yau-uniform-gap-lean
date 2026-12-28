module

public import YauGap.Resolvent.FullL2
public import YauGap.Green.WeakLimit

/-! # Closability of the surface gradient -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

theorem graph_approximation (hM : Hypersurface M) (p : graphClosure hM) :
    ∃ (s : ℕ → E (n+2) → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j)),
      Tendsto (fun j => surfaceL2 hM (s j) (hs j).continuous) atTop (𝓝 (Jambient hM p)) ∧
      Tendsto (fun j => surfaceGradientL2 hM (s j) ((hs j).of_le (by simp))) atTop
        (𝓝 p.val.snd) := by
  have hp : p.val ∈ closure (smoothGraph hM : Set (PairL2 M)) := p.property
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff_seq_limit.mp hp
  change ∀ j, ∃ (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f), q j = smoothPair hM f hf at hq
  choose s hs hseq using hq
  have ht : Tendsto (fun j => smoothPair hM (s j) (hs j)) atTop (𝓝 p.val) := hq'.congr hseq
  exact ⟨s, hs, ((fstL M).continuous.tendsto _).comp ht,
    ((WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.tendsto _).comp ht⟩

theorem graph_green (hM : Hypersurface M) (p : graphClosure hM) {g L : E (n+2) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hL : ContDiff ℝ ∞ L) (hΔ : Green.IsLaplacian M g L) :
    ⟪p.val.snd, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
      -⟪Jambient hM p, surfaceL2 hM L hL.continuous⟫_ℝ := by
  obtain ⟨s, hs, hu, hv⟩ := graph_approximation hM p
  have hd := hv.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceGradientL2 hM g (hg.of_le (by simp))))
  have ha := (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := surfaceL2 hM L hL.continuous))).neg
  exact tendsto_nhds_unique hd (ha.congr fun j =>
    (Green.inner_gradient_eq_laplacian hM (hs j) hg hL hΔ).symm)

/-- A graph vector with zero scalar component has zero gradient.
Green's identity is tested against the vector's own approximants. -/
theorem snd_eq_zero_of_Jambient_eq_zero (hM : Hypersurface M) {p : graphClosure hM}
    (hp : Jambient hM p = 0) : p.val.snd = 0 := by
  obtain ⟨s, hs, _, hv⟩ := graph_approximation hM p
  have hz (j : ℕ) : ⟪p.val.snd, surfaceGradientL2 hM (s j) ((hs j).of_le (by simp))⟫_ℝ = 0 := by
    obtain ⟨L, hL, hΔ⟩ := Green.exists_smooth_laplacian hM (hs j)
    rw [graph_green hM p (hs j) hL hΔ, hp, inner_zero_left, neg_zero]
  have ht := (tendsto_const_nhds (x := p.val.snd)).inner (𝕜 := ℝ) hv
  exact inner_self_eq_zero.mp
    (tendsto_nhds_unique (ht.congr hz) (tendsto_const_nhds (x := (0 : ℝ))))

theorem injective_Jambient (hM : Hypersurface M) : Function.Injective (Jambient hM) := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext hp (snd_eq_zero_of_Jambient_eq_zero hM hp)

end YauGap.Resolvent
