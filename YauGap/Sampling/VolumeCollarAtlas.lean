module

public import YauGap.Sampling.VolumeCollarGlue
public import YauGap.Sampling.VolumeCollarPatch

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A uniform ambient derivative bound gives a uniform bound for the
sphere gradient. -/
theorem norm_sphereVolumeGradient_le_two_norm_fderiv (z : F → ℝ) (x : F) (hx : ‖x‖ = 1) :
    ‖sphereVolumeGradient z x‖ ≤ 2 * ‖fderiv ℝ z x‖ := by
  have h_eq : ‖gradient z x‖ = ‖fderiv ℝ z x‖ := by simp [gradient]
  have h_inner : |⟪gradient z x, x⟫_ℝ| ≤ ‖gradient z x‖ := by
    simpa only [hx, mul_one] using abs_real_inner_le_norm (gradient z x) x
  unfold sphereVolumeGradient
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hx, mul_one]
  linarith only [h_eq, h_inner]

variable [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι]

/-- Construct the trace-preserving smooth approximants and their
ambient Dirichlet limit from a finite family of actual collar patches.
The local chart conditions concern only the supplied cutoffs and their
coordinate neighborhoods. -/
theorem exists_sphereSmoothApprox_of_collar_patches
    (ν μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure ν]
    (ψ : ι → F → ℝ) (Y : ι → F → E × ℝ) (a b : ι → E × ℝ → ℝ)
    (O : ι → Set F) (hO : ∀ i, IsOpen (O i)) (hsupp : ∀ i, tsupport (ψ i) ⊆ O i)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hε_lim : Tendsto ε atTop (𝓝 0))
    (L Kψ Kd KY Kz : ι → ℝ)
    (h_constants : ∀ i, 0 ≤ L i ∧ 0 ≤ Kψ i ∧ 0 ≤ Kd i ∧ 0 ≤ KY i ∧ 0 ≤ Kz i)
    (h_data : ∀ i (x : sphere (0 : F) 1), x.1 ∈ tsupport (ψ i) →
      |ψ i x.1| ≤ Kψ i ∧ ‖fderiv ℝ (ψ i) x.1‖ ≤ Kd i ∧ ‖fderiv ℝ (Y i) x.1‖ ≤ KY i ∧
      |a i ((Y i x.1).1, 0)| ≤ Kz i ∧ |a i (Y i x.1)| ≤ Kz i ∧ |b i (Y i x.1)| ≤ Kz i ∧
      ‖fderiv ℝ (fun p : E × ℝ => a i (p.1, 0)) (Y i x.1)‖ ≤ L i ∧
      ‖fderiv ℝ (a i) (Y i x.1)‖ ≤ L i ∧ ‖fderiv ℝ (b i) (Y i x.1)‖ ≤ L i ∧
      |a i (Y i x.1) - a i ((Y i x.1).1, 0)| ≤ L i * |(Y i x.1).2| ∧
      |b i (Y i x.1) - a i ((Y i x.1).1, 0)| ≤ L i * |(Y i x.1).2|)
    (h_trace : ∀ i, ∀ᵐ x : sphere (0 : F) 1 ∂μ, ψ i x.1 = 0 ∨ (Y i x.1).2 = 0)
    (h_away : ∀ i, ∀ᵐ x : sphere (0 : F) 1 ∂ν, x.1 ∉ tsupport (ψ i) ∨ (Y i x.1).2 ≠ 0) :
    let z (x : F) := ∑ i, volumeCollarPatch (ψ i) (Y i) (a i) (b i) x
    ∃ Z : ℕ → F → ℝ,
      (∀ j, ContDiff ℝ 1 (Z j)) ∧
      (∀ j, (fun x : sphere (0 : F) 1 => Z j x.1) =ᵐ[μ] fun x => z x.1) ∧
      (∀ᵐ x ∂ν, Tendsto (fun j => Z j x.1) atTop (𝓝 (z x.1))) ∧
      (∀ᵐ x ∂ν, DifferentiableAt ℝ z x.1) ∧
      Integrable (fun x => ‖sphereVolumeGradient z x.1‖ ^ 2) ν ∧
      Tendsto (fun j => ∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient (Z j) x.1‖) ^ (2 : ℕ) ∂ν)
        atTop (𝓝 (∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient z x.1‖) ^ (2 : ℕ) ∂ν)) := by
  classical
  obtain ⟨M, hM, h_bump⟩ := exists_volumeCollarBump_fderiv_bound
  let U (i : ι) (j : ℕ) := volumeCollarPatchApprox (ψ i) (Y i) (a i) (b i) (ε j)
  let W (i : ι) := 2 * (Kψ i * ((3 * L i + 2 * L i * M) * KY i) + Kz i * Kd i)
  have h_smooth (i : ι) (j : ℕ) : ContDiff ℝ 1 (U i j) :=
    (contDiff_volumeCollarPatchApprox (ψ i) (Y i) (a i) (b i) (hψ i) (ha i) (hb i)
      (hO i) (hY i) (hsupp i) (hε j)).of_le (by simp)
  have h_W (i : ι) : 0 ≤ W i := by
    obtain ⟨hL, hψb, hdb, hYb, hzb⟩ := h_constants i
    dsimp only [W]
    positivity
  have h_grad (i : ι) (j : ℕ) (x : sphere (0 : F) 1) :
      ‖sphereVolumeGradient (U i j) x.1‖ ≤ W i := by
    have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
    obtain ⟨hL, hψb, hdb, hYb, hzb⟩ := h_constants i
    exact (norm_sphereVolumeGradient_le_two_norm_fderiv (U i j) x.1 hx).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_volumeCollarPatchApprox_le (ψ i) (Y i) (a i) (b i)
        (hψ i) (ha i) (hb i) (hO i) (hY i) (hsupp i) (hε j) hL hM hψb hdb hYb hzb x.1
        (h_data i x) h_bump) (by norm_num))
  refine exists_sphereSmoothApprox_of_finite_local_blends ν μ
    (fun i => volumeCollarPatch (ψ i) (Y i) (a i) (b i)) U h_smooth W h_W ?_ ?_ h_grad
  · intro i j
    exact (h_trace i).mono (fun x hx =>
      volumeCollarPatchApprox_eq_of_transverse_zero (ψ i) (Y i) (a i) (b i) (ε j) x.1 hx)
  · intro i
    exact (h_away i).mono (fun x hx => volumeCollarPatchApprox_eventuallyEq (ψ i) (Y i) (a i) (b i)
      hε hε_lim x.1 (fun h => (hY i).continuousOn.continuousAt ((hO i).mem_nhds (hsupp i h))) hx)

end YauGap.Sampling
