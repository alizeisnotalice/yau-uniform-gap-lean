module

public import YauGap.Sampling.VolumeSpectralHeat
public import YauGap.Resolvent.Closability

@[expose] public section

namespace YauGap.Sampling

open YauGap.Resolvent
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The graph weak generator on full surface L². Its sign follows the
intrinsic Laplace operator. -/
def VolumeWeakHeatGenerator (hM : Hypersurface M) (u v : ScalarL2 M) : Prop :=
  ∃ p : graphClosure hM, Jambient hM p = u ∧
    ∀ q : graphClosure hM, ⟪p.val.snd, q.val.snd⟫_ℝ = -⟪v, Jambient hM q⟫_ℝ

/-- The graph generator acts by the negative intrinsic eigenvalue on
each actual surface coefficient. -/
theorem VolumeWeakHeatGenerator.coefficient
    {hM : Hypersurface M} {u v : ScalarL2 M} (h : VolumeWeakHeatGenerator hM u v)
    (i : SpectralIndex hM) :
    (fullSpectralBasis hM).repr v i =
      -(i.1⁻¹ - 1) * (fullSpectralBasis hM).repr u i := by
  obtain ⟨p, hp, h_gen⟩ := h
  obtain ⟨q, hq, h_eigen⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  have h1 := h_gen q
  have h2 := h_eigen.2 p
  change ⟪q.val.snd, p.val.snd⟫_ℝ = (i.1⁻¹ - 1) * ⟪Jambient hM q, Jambient hM p⟫_ℝ at h2
  rw [hp, hq] at h2
  rw [hq, real_inner_comm q.val.snd p.val.snd, real_inner_comm (fullSpectralBasis hM i) v] at h1
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  linarith only [h1, h2]

/-- Smooth ambient representatives with their true intrinsic
Laplacian supply the graph generator without any separate domain
assumption. -/
theorem volumeWeakHeatGenerator_of_smooth
    (hM : Hypersurface M) (f L : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) (hL : ContDiff ℝ ∞ L)
    (hΔ : Green.IsLaplacian M f L) :
    VolumeWeakHeatGenerator hM (surfaceL2 hM f hf.continuous) (surfaceL2 hM L hL.continuous) := by
  refine ⟨smoothGraphVector hM f hf, rfl, fun q => ?_⟩
  have h := graph_green hM q hf hL hΔ
  rw [real_inner_comm (surfaceGradientL2 hM f _) q.val.snd,
    real_inner_comm (surfaceL2 hM L hL.continuous) (Jambient hM q)] at h
  exact h

end YauGap.Sampling
