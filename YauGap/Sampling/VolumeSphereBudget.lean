module

public import YauGap.Sampling.VolumeSphereMaximal

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Bound the reverse-incidence volume for the actual spherical measure,
at every dyadic scale used by the density-radius argument. -/
theorem samplingSphereVolume_volumeCostCell_growth (n : ℕ)
    (h_dim : Module.finrank ℝ F = n + 1 + 1) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (h_small : d₀ ≤ 1 / 3) (j : ℕ) (y : sphere (0 : F) 1) :
    samplingSphereVolume (n + 1) (closedBall y (3 * volumeDyadicRadius (d₀ / 4) j)) ≤
      ENNReal.ofReal ((12 : ℝ) ^ (n + 1) * (volumeChartUnitBall (n + 1)).toReal *
        volumeDyadicRadius (d₀ / 4) j ^ (n + 1)) := by
  let r := volumeDyadicRadius (d₀ / 4) j
  have hr : 0 < r := volumeDyadicRadius_pos (by positivity) j
  have h_bound : r ≤ d₀ / 4 := volumeDyadicRadius_le_start (by positivity) j
  have h := samplingSphereVolume_closedBall_growth (n + 1) h_dim y
    (by positivity : 0 < 3 * r) (by linarith : 2 * (3 * r) ≤ 1 / 2)
  refine h.trans_eq ?_
  change ENNReal.ofReal ((4 : ℝ) ^ (n + 1) * (volumeChartUnitBall (n + 1)).toReal *
    (3 * r) ^ (n + 1)) = ENNReal.ofReal ((12 : ℝ) ^ (n + 1) *
      (volumeChartUnitBall (n + 1)).toReal * r ^ (n + 1))
  rw [mul_pow, show (12 : ℝ) = 4 * 3 by norm_num, mul_pow]
  congr 1
  ring

/-- Weighted volume on the actual unit sphere. The dimensional ambient
volume and maximal estimates are supplied internally. The trace input
retains the radial growth, pointwise heat estimate and spectral budget. -/
theorem weighted_sphere_volume_cost_from_local_heat
    (n M : ℕ) (h_dim : Module.finrank ℝ F = n + 1 + 1)
    (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ]
    {σ d₀ A a : ℝ} (C₁ C₂ E : ℝ≥0∞)
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (h_small : d₀ ≤ 1 / 3)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 1 ≤ A) (hC₂ : C₂ ≠ ∞)
    (hM : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M)
    (hmon : RadialMassGrowth μ n d₀ A)
    (radius : ℕ → ℝ) (hr : ∀ j, 0 < radius j ∧ 4 * radius j ≤ 1 / 2)
    (g : sphere (0 : F) 1 → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hgL : ∀ x, g x ≤ L) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (value trace : sphere (0 : F) 1 → ℝ≥0∞) (heat : ℕ → sphere (0 : F) 1 → ℝ≥0∞)
    (htrace : Measurable trace) (hheat : ∀ j, Measurable (heat j))
    (hpoint : ∀ j k x, x ∈ volumeCostCell μ n σ d₀ a (j, k) →
      let r := volumeDyadicRadius (d₀ / 4) j
      let B := closedBall x (volumeShellRadius r k)
      value x ≤ C₁ * ENNReal.ofReal (r ^ 2) *
        (centeredVolumeMaximal (samplingSphereVolume (n + 1)) radius (fun y => g y ^ p) x ^ (2 / p)) +
        C₂ * ENNReal.ofReal (1 / μ.real B) * (∫⁻ y in B, trace y + heat j y ∂μ))
    (herror : ∀ j, (∫⁻ x, heat j x ∂μ) ≤ E * ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2)) :
    (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ∂samplingSphereVolume (n + 1)) ≤
        (C₁ * ENNReal.ofReal σ) *
          ((ENNReal.ofReal ((2 : ℝ) ^ (2 / p) * (2 / p)) * (16 : ℝ≥0∞) ^ (n + 1) *
            ENNReal.ofReal (1 / (2 / p - 1))) * (∫⁻ x, g x ^ (2 : ℕ) ∂samplingSphereVolume (n + 1))) +
        (C₂ * ENNReal.ofReal ((12 : ℝ) ^ (n + 1) * (volumeChartUnitBall (n + 1)).toReal / a)) *
          ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * (n + 1) + 1 : ℕ) : ℝ≥0∞)) *
            (∫⁻ y, trace y ∂μ) +
          (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) *
            (E * ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2))) := by
  let ν : Measure (sphere (0 : F) 1) := samplingSphereVolume (n + 1)
  letI : IsFiniteMeasure ν := samplingSphereVolume_isFiniteMeasure (n + 1) h_dim
  let V := (12 : ℝ) ^ (n + 1) * (volumeChartUnitBall (n + 1)).toReal
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine weighted_volume_cost_from_local_heat_with_ambient_energy ν μ n M (V := V) C₁ C₂ E
    hn hσ hd₀ ha ha₁ hA hV hC₂ hM hmon radius (1 / 2) (fun j => ⟨(hr j).1, by linarith [(hr j).2]⟩)
    (fun x j => (samplingSphereVolume_ball_pos (n + 1) h_dim x (hr j).1 (by linarith [(hr j).2])).ne')
    ((16 : ℝ≥0∞) ^ (n + 1)) (fun x j => samplingSphereVolume_fourBall_le (n + 1) h_dim x (hr j).1 (hr j).2)
    g hg L hL hgL hp hp2 value trace heat htrace hheat
    (samplingSphereVolume_volumeCostCell_growth n h_dim hd₀ h_small) hpoint herror

end YauGap.Sampling
