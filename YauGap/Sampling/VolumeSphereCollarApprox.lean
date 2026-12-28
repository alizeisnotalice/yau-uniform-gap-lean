module

public import YauGap.Sampling.VolumeCollarCompact
public import YauGap.Sampling.VolumeFiniteCutoffs
public import YauGap.Sampling.VolumeInterfaceNull

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Topology

/-- A smooth trace-preserving approximation of a sphere function
specified by local smooth pieces with a common trace in collar
coordinates. Compactness picks finitely many charts and cutoff
functions, and the actual hypersurface is null for spherical volume. -/
theorem exists_sphereSmoothApprox_of_collar_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} {n : ℕ} {M : Set (YauGap.E (n + 2))} (hM : YauGap.Hypersurface M)
    (μ : Measure (sphere (0 : YauGap.E (n + 2)) 1))
    (h_μsupport : ∀ᵐ x ∂μ, x.1 ∈ M)
    (z : sphere (0 : YauGap.E (n + 2)) 1 → ℝ)
    (O : ι → Set (YauGap.E (n + 2))) (hO : ∀ i, IsOpen (O i))
    (h_cover : sphere (0 : YauGap.E (n + 2)) 1 ⊆ ⋃ i, O i)
    (Y : ι → YauGap.E (n + 2) → E × ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
    (a b : ι → E × ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (h_trace : ∀ i u, a i (u, 0) = b i (u, 0))
    (h_repr : ∀ i (x : sphere (0 : YauGap.E (n + 2)) 1), x.1 ∈ O i →
      z x = volumePiecewiseTrace (a i) (b i) (Y i x.1))
    (h_interface : ∀ i (x : sphere (0 : YauGap.E (n + 2)) 1), x.1 ∈ O i →
      (x.1 ∈ M ↔ (Y i x.1).2 = 0)) :
    ∃ (Z₀ : YauGap.E (n + 2) → ℝ) (Z : ℕ → YauGap.E (n + 2) → ℝ),
      (∀ x : sphere (0 : YauGap.E (n + 2)) 1, Z₀ x.1 = z x) ∧
      (∀ j, ContDiff ℝ 1 (Z j)) ∧
      (∀ j, (fun x : sphere (0 : YauGap.E (n + 2)) 1 => Z j x.1) =ᵐ[μ] z) ∧
      (∀ᵐ x ∂samplingSphereVolume (n + 1), Tendsto (fun j => Z j x.1) atTop (𝓝 (z x))) ∧
      (∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ Z₀ x.1) ∧
      Integrable (fun x => ‖sphereVolumeGradient Z₀ x.1‖ ^ 2) (samplingSphereVolume (n + 1)) ∧
      Tendsto (fun j => ∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient (Z j) x.1‖) ^ (2 : ℕ)
        ∂samplingSphereVolume (n + 1)) atTop
      (𝓝 (∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient Z₀ x.1‖) ^ (2 : ℕ) ∂samplingSphereVolume (n + 1))) := by
  classical
  let F := YauGap.E (n + 2)
  let S := sphere (0 : F) 1
  let ν : Measure S := samplingSphereVolume (n + 1)
  have h_dim : Module.finrank ℝ F = n + 1 + 1 := by simp [F, Nat.add_assoc]
  letI : IsFiniteMeasure ν := samplingSphereVolume_isFiniteMeasure (n + 1) h_dim
  obtain ⟨I, ψ, hψ, h_pos, h_sum⟩ := exists_finite_smooth_cutoffs_of_isCompact
    (isCompact_sphere (0 : F) 1) O hO h_cover
  let Z₀ (x : F) := ∑ i : I, volumeCollarPatch (ψ i) (Y i.1) (a i.1) (b i.1) x
  have h_restrict (x : S) : Z₀ x.1 = z x := by
    calc
      _ = ∑ i : I, ψ i x.1 * z x := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hx : ψ i x.1 = 0
        · simp [volumeCollarPatch, hx]
        · have hi : x.1 ∈ O i.1 := (hψ i).2.2 (subset_closure hx)
          simp only [volumeCollarPatch, ← h_repr i.1 x hi]
      _ = _ := by rw [← Finset.sum_mul, h_sum x.1 x.2, one_mul]
  have h_choose (i : I) := exists_volumeCollarData_of_compact (ψ i) (Y i.1) (a i.1) (b i.1)
    (hψ i).1 (ha i.1) (hb i.1) (hO i.1) (hψ i).2.1 (hψ i).2.2 (hY i.1) (h_trace i.1)
  choose L hL h_data using h_choose
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h_trace_cutoff (i : I) : ∀ᵐ x : S ∂μ, ψ i x.1 = 0 ∨ (Y i.1 x.1).2 = 0 := by
    filter_upwards [h_μsupport] with x hx
    by_cases hp : ψ i x.1 = 0
    · exact Or.inl hp
    · exact Or.inr ((h_interface i.1 x ((hψ i).2.2 (subset_closure hp))).1 hx)
  have h_null : ∀ᵐ x : S ∂ν, x.1 ∉ M := ae_iff.2 (by
    push_neg
    exact samplingSphereVolume_hypersurface_preimage_eq_zero hM)
  have h_away (i : I) : ∀ᵐ x : S ∂ν, x.1 ∉ tsupport (ψ i) ∨ (Y i.1 x.1).2 ≠ 0 := by
    filter_upwards [h_null] with x hx
    by_cases h_supp : x.1 ∈ tsupport (ψ i)
    · exact Or.inr (mt ((h_interface i.1 x ((hψ i).2.2 h_supp)).2) hx)
    · exact Or.inl h_supp
  obtain ⟨Z, hZ, h_exact, h_point, h_diff, h_int, h_E⟩ := exists_sphereSmoothApprox_of_collar_patches ν μ
    ψ (fun i : I => Y i.1) (fun i => a i.1) (fun i => b i.1) (fun i => O i.1)
    (fun i => hO i.1) (fun i => (hψ i).2.2) (fun i => (hψ i).1) (fun i => hY i.1)
    (fun i => ha i.1) (fun i => hb i.1) hε hε_lim L L L L L
    (fun i => ⟨hL i, hL i, hL i, hL i, hL i⟩) (fun i x hx => h_data i x.1 hx)
    h_trace_cutoff h_away
  refine ⟨Z₀, Z, h_restrict, hZ, ?_, ?_, h_diff, h_int, h_E⟩
  · intro j
    exact (h_exact j).mono (fun x hx => hx.trans (h_restrict x))
  · refine h_point.mono (fun x hx => ?_)
    change Tendsto (fun j => Z j x.1) atTop (𝓝 (Z₀ x.1)) at hx
    exact (congrArg (fun t : ℝ => Tendsto (fun j => Z j x.1) atTop (𝓝 t))
      (h_restrict x)).mp hx

end YauGap.Sampling
