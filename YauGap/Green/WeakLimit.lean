module

public import YauGap.Green.Strong
public import YauGap.RayleighHilbertExistence

/-! # Recovering a classical eigenfunction from a smooth scalar limit -/

@[expose] public noncomputable section

namespace YauGap.Green

open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))} {f g : E (n+2) → ℝ}

/-- Green's identity expressed against a fixed Laplacian. -/
theorem inner_gradient_eq_laplacian (hM : Hypersurface M)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {L : E (n+2) → ℝ}
    (hL : ContDiff ℝ ∞ L) (hΔ : IsLaplacian M g L) :
    ⟪surfaceGradientL2 hM f (hf.of_le (by simp)), surfaceGradientL2 hM g
      (hg.of_le (by simp))⟫_ℝ = -⟪surfaceL2 hM f hf.continuous, surfaceL2 hM L hL.continuous⟫_ℝ := by
  rw [real_inner_comm, inner_surfaceGradientL2, inner_surfaceL2]
  exact green_first hM hg hL.continuous.continuousOn hΔ hf

/-- Scalar smoothness is enough. Testing the limiting gradient against smooth
gradients uses only convergence in the two Hilbert spaces. -/
theorem gradient_test_of_smooth_limit (hM : Hypersurface M) (s : RayleighMinSequence M)
    {v : Lp (E (n+2)) 2 (surfaceMeasure M)} (hf : ContDiff ℝ ∞ f)
    (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 (surfaceL2 hM f hf.continuous)))
    (hv : Tendsto (s.gradientsL2 hM) atTop (𝓝 v)) (hg : ContDiff ℝ ∞ g) :
    ⟪v, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ = dirichletForm M f g := by
  obtain ⟨L, hL, hΔ⟩ := exists_smooth_laplacian hM hg
  have hleft := hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := surfaceGradientL2 hM g (hg.of_le (by simp))))
  have hright := (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := surfaceL2 hM L hL.continuous))).neg
  rw [← inner_surfaceGradientL2 hM (hf.of_le (by simp)) (hg.of_le (by simp)),
    inner_gradient_eq_laplacian hM hf hg hL hΔ]
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun j =>
    (inner_gradient_eq_laplacian hM (s.smooth j) hg hL hΔ).symm))


/-- A smooth representative of the scalar limit gives the first positive
eigenvalue with the unmodified coordinate definition. -/
theorem least_of_smooth_limit (hM : Hypersurface M) (hn : 0 < n) (s : RayleighMinSequence M)
    {v : Lp (E (n+2)) 2 (surfaceMeasure M)} (hf : ContDiff ℝ ∞ f)
    (hu : Tendsto (s.valuesL2 hM) atTop (𝓝 (surfaceL2 hM f hf.continuous)))
    (hv : Tendsto (s.gradientsL2 hM) atTop (𝓝 v)) :
    IsLeast (positiveSpectrum M) (firstRayleighValue M) := by
  have hp := isWeakRayleighPair_of_tendsto hM s hu hv
  have hm := hp.mass_one
  rw [surfaceL2_norm_sq] at hm
  refine ⟨mem_of_smooth_weak hM (firstRayleighValue_pos hM hn) hf
    (by rw [hm]; norm_num) ?_, fun _ ha => firstRayleighValue_le_of_mem hM ha⟩
  intro g hg
  rw [← gradient_test_of_smooth_limit hM s hf hu hv hg, hp.weak_equation g hg,
    inner_surfaceL2]

end YauGap.Green
