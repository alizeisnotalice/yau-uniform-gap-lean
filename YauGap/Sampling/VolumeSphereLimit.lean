module

public import YauGap.Sampling.VolumeSphereSmoothBudget
public import YauGap.Sampling.VolumeSmoothLimit

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The weighted sphere estimate extends from smooth ambient functions
to a limit of smooth approximants having the same trace and converging
in ambient Dirichlet cost. The actual heat quadratic form is invariant
under the almost-everywhere trace replacement. -/
theorem exists_weighted_sphere_volume_from_trace_preserving_approx
    (n M : ℕ) (hn : 0 < n) (h_dim : Module.finrank ℝ F = n + 1 + 1)
    {d₀ A a C Θ p q : ℝ} (hd₀ : 0 < d₀) (hd_small : d₀ ≤ 1 / 3)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 1 ≤ A)
    (hM : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M)
    (hC : 0 < C) (hΘ : 0 ≤ Θ) (hpq : p.HolderConjugate q) (hq : 1 ≤ q) (hp2 : p < 2)
    (hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2) (h_small : 24 * C * (d₀ / 4) ≤ 1 / 2) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {ι : Type*} (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ]
      (σ : ℝ) (hσ : 0 < σ) (hmon : RadialMassGrowth μ n d₀ A)
      (κ : ℕ → Kernel (sphere (0 : F) 1) (sphere (0 : F) 1)) [∀ j, IsMarkovKernel (κ j)]
      (z : sphere (0 : F) 1 → ℝ) (Z : ℕ → F → ℝ) (hZ : ∀ j, ContDiff ℝ 1 (Z j))
      (Eambient : ℝ≥0∞)
      (eig b : ι → ℝ) (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i)
      (hsum : Summable b) (henergy : Summable (fun i => eig i * b i)),
      (∀ j w ρ, 0 < ρ → ∀ᵐ y ∂μ, κ j y (ball w ρ) ≤
        ENNReal.ofReal (Θ * (ρ / volumeDyadicRadius (d₀ / 4) j) ^ n)) →
      (∀ j x, ∀ᵐ y ∂μ, (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ j y) ≤
        ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * volumeDyadicRadius (d₀ / 4) j ^ 2)) →
      (∀ j, κ j ∘ₘ μ = μ) →
      ((∫ x, z x ^ 2 ∂μ) = ∑' i, b i) →
      (∀ j, (∫ x, z x * (∫ y, z y ∂κ j x) ∂μ) =
        ∑' i, Real.exp (-(volumeDyadicRadius (d₀ / 4) j ^ 2 * eig i)) * b i) →
      (∀ j, (fun x : sphere (0 : F) 1 => Z j x.1) =ᵐ[μ] z) →
      (∀ᵐ x ∂samplingSphereVolume (n + 1), Tendsto (fun j => Z j x.1) atTop (𝓝 (z x))) →
      Tendsto (fun j => ∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient (Z j) x.1‖) ^ (2 : ℕ)
        ∂samplingSphereVolume (n + 1)) atTop (𝓝 Eambient) →
      (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
        ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * ENNReal.ofReal (z x ^ 2)
        ∂samplingSphereVolume (n + 1)) ≤
        K * (ENNReal.ofReal σ * Eambient + (∫⁻ x, ENNReal.ofReal (z x ^ 2) ∂μ) +
          ENNReal.ofReal (∑' i, eig i * b i)) := by
  obtain ⟨K, hK, h_smooth⟩ := exists_weighted_sphere_smooth_from_intrinsic_heat
    n M hn h_dim hd₀ hd_small ha ha₁ hA hM hC hΘ hpq hq hp2 hChoose h_small
  refine ⟨K, hK, ?_⟩
  intro ι μ instμ σ hσ hmon κ instκ z Z hZ Eambient eig b heig hb hsum henergy
    hgrowth hspread hstat hnorm hcross htrace hP hE
  let S := {x | densityRadius μ n σ d₀ x < d₀ / 4}
  let w (x : sphere (0 : F) 1) := ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2)
  let ν := samplingSphereVolume (F := F) (n + 1)
  have h_m (j : ℕ) : Measurable (fun x : sphere (0 : F) 1 => Z j x.1) :=
    ((hZ j).continuous.comp continuous_subtypeVal).measurable
  obtain ⟨ε, hε, h_min⟩ := densityRadius_uniform_pos_of_radial_growth μ hn hσ hd₀ (by linarith) hmon
  have hρ := measurable_densityRadius_for_volume μ n hσ.le hd₀.le hε h_min
  have hw : Measurable w := (measurable_const.div (hρ.pow_const _)).ennreal_ofReal
  have h_trace : ∀ j, (fun x : sphere (0 : F) 1 => Z j x.1) =ᵐ[μ] z := htrace
  have h_approx (j : ℕ) := h_smooth μ σ hσ hmon κ (Z j) (hZ j) eig b heig hb hsum henergy
    hgrowth hspread hstat (show (∫ x, Z j x.1 ^ 2 ∂μ) = ∑' i, b i from
      (integral_congr_ae ((h_trace j).mono (fun _ hx => congrArg (fun u : ℝ => u ^ 2) hx))).trans hnorm)
    (fun i => (stationary_heat_quadratic_congr_ae μ (κ i) (hstat i) (h_trace j)).trans (hcross i))
  exact weighted_volume_cost_le_of_trace_preserving_approx ν μ S w hw
    (fun _ => ENNReal.ofReal_ne_top) K hK σ z (fun j x => Z j x.1) h_m h_trace
    (ae_restrict_of_ae hP) _ Eambient (ENNReal.ofReal (∑' i, eig i * b i)) hE h_approx

end YauGap.Sampling
