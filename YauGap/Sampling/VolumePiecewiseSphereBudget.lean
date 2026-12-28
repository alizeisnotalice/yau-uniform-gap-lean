module

public import YauGap.Sampling.VolumeSphereCollarApprox
public import YauGap.Sampling.VolumeSphereReal

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal ProbabilityTheory

/-- The real weighted volume estimate for a common-trace piecewise
smooth sphere function given by its collar cover. Its dimensional
constant is independent of the normalized trace area, density
threshold, function, spectral coefficients, and collar cover. -/
theorem exists_piecewise_weighted_sphere_volume_cost {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n M₀ : ℕ) (hn : 0 < n)
    {d₀ A a C Θ p q : ℝ} (hd₀ : 0 < d₀) (hd_small : d₀ ≤ 1 / 3)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 1 ≤ A)
    (hM₀ : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M₀)
    (hC : 0 < C) (hΘ : 0 ≤ Θ) (hpq : p.HolderConjugate q) (hq : 1 ≤ q) (hp2 : p < 2)
    (hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2) (h_small : 24 * C * (d₀ / 4) ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type*} {M : Set (YauGap.E (n + 2))} (hM : YauGap.Hypersurface M)
      (μ : Measure (sphere (0 : YauGap.E (n + 2)) 1)) [IsFiniteMeasure μ]
      (h_μsupport : ∀ᵐ x ∂μ, x.1 ∈ M) (σ : ℝ) (hσ : 0 < σ) (hmon : RadialMassGrowth μ n d₀ A)
      (κ : ℕ → Kernel (sphere (0 : YauGap.E (n + 2)) 1) (sphere (0 : YauGap.E (n + 2)) 1))
      [∀ j, IsMarkovKernel (κ j)]
      (z : sphere (0 : YauGap.E (n + 2)) 1 → ℝ) (hz : Measurable z)
      (eig b : ι → ℝ) (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i)
      (hsum : Summable b) (henergy : Summable (fun i => eig i * b i))
      (htrace : Integrable (fun x => z x ^ 2) μ),
      (∀ j w ρ, 0 < ρ → ∀ᵐ y ∂μ, κ j y (ball w ρ) ≤
        ENNReal.ofReal (Θ * (ρ / volumeDyadicRadius (d₀ / 4) j) ^ n)) →
      (∀ j x, ∀ᵐ y ∂μ, (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ j y) ≤
        ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * volumeDyadicRadius (d₀ / 4) j ^ 2)) →
      (∀ j, κ j ∘ₘ μ = μ) →
      ((∫ x, z x ^ 2 ∂μ) = ∑' i, b i) →
      (∀ j, (∫ x, z x * (∫ y, z y ∂κ j x) ∂μ) =
        ∑' i, Real.exp (-(volumeDyadicRadius (d₀ / 4) j ^ 2 * eig i)) * b i) →
      ∀ {ι' : Type*} (O : ι' → Set (YauGap.E (n + 2))) (hO : ∀ i, IsOpen (O i))
      (h_cover : sphere (0 : YauGap.E (n + 2)) 1 ⊆ ⋃ i, O i)
      (Y : ι' → YauGap.E (n + 2) → E × ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
      (a' b' : ι' → E × ℝ → ℝ) (ha' : ∀ i, ContDiff ℝ ∞ (a' i)) (hb' : ∀ i, ContDiff ℝ ∞ (b' i))
      (h_common : ∀ i u, a' i (u, 0) = b' i (u, 0))
      (h_repr : ∀ i (x : sphere (0 : YauGap.E (n + 2)) 1), x.1 ∈ O i →
        z x = volumePiecewiseTrace (a' i) (b' i) (Y i x.1))
      (h_interface : ∀ i (x : sphere (0 : YauGap.E (n + 2)) 1), x.1 ∈ O i →
        (x.1 ∈ M ↔ (Y i x.1).2 = 0)),
      ∃ Z₀ : YauGap.E (n + 2) → ℝ, (∀ x : sphere (0 : YauGap.E (n + 2)) 1, Z₀ x.1 = z x) ∧
      (∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ Z₀ x.1) ∧
      IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ d₀ x ^ 2)
        {x | densityRadius μ n σ d₀ x < d₀ / 4} (samplingSphereVolume (n + 1)) ∧
      σ * (∫ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
        z x ^ 2 / densityRadius μ n σ d₀ x ^ 2 ∂samplingSphereVolume (n + 1)) ≤
      K * (σ * (∫ x, ‖sphereVolumeGradient Z₀ x.1‖ ^ 2 ∂samplingSphereVolume (n + 1)) +
        (∫ x, z x ^ 2 ∂μ) + ∑' i, eig i * b i) := by
  let F := YauGap.E (n + 2)
  let S := sphere (0 : F) 1
  let ν : Measure S := samplingSphereVolume (n + 1)
  have h_dim : Module.finrank ℝ F = n + 1 + 1 := by simp [F, Nat.add_assoc]
  obtain ⟨K, hK, h_budget⟩ := exists_weighted_sphere_volume_from_trace_preserving_approx
    n M₀ hn h_dim hd₀ hd_small ha ha₁ hA hM₀ hC hΘ hpq hq hp2 hChoose h_small
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ι M hM μ instμ h_μsupport σ hσ hmon κ instκ z hz eig b heig hb hsum henergy htrace
    hgrowth hspread hstat hnorm hcross ι' O hO h_cover Y hY a' b' ha' hb' h_common h_repr h_interface
  obtain ⟨Z₀, Z, hZ₀, hZ, h_trace, h_point, h_diff, h_ambient, h_E⟩ := exists_sphereSmoothApprox_of_collar_cover
    hM μ h_μsupport z O hO h_cover Y hY a' b' ha' hb' h_common h_repr h_interface
  let Eambient := ∫⁻ x, ENNReal.ofReal ‖sphereVolumeGradient Z₀ x.1‖ ^ (2 : ℕ) ∂ν
  have h := h_budget μ σ hσ hmon κ z Z hZ Eambient eig b heig hb hsum henergy
    hgrowth hspread hstat hnorm hcross h_trace h_point h_E
  refine ⟨Z₀, hZ₀, h_diff, ?_⟩
  apply real_weighted_sphere_volume_cost_of_lintegral n hn μ hσ hd₀ (zero_le_one.trans hA) hmon
    z (fun x => ‖sphereVolumeGradient Z₀ x.1‖) hz h_ambient htrace _
    (tsum_nonneg (fun i => mul_nonneg (heig i) (hb i))) K hK
  simpa only [Eambient, ENNReal.ofReal_pow (norm_nonneg _)] using h

end YauGap.Sampling
