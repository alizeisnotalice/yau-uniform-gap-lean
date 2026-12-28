module

public import YauGap.Sampling.VolumeBudget
public import YauGap.Sampling.VolumeMaximalStrong

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- At the exponent `2/p` used in the weighted volume estimate, the
strong maximal bound pays precisely the quadratic ambient gradient
energy, with a finite constant for every `1 < p < 2`. -/
theorem lintegral_volumeMaximal_rpow_two_div_le_gradient_energy
    (ν : Measure X) [IsFiniteMeasure ν]
    (radius : ℕ → ℝ) (R : ℝ) (hr : ∀ j, 0 < radius j ∧ radius j ≤ R)
    (hvol : ∀ x j, ν (ball x (radius j)) ≠ 0) (D : ℝ≥0∞)
    (hdoubling : ∀ x j, ν (ball x (4 * radius j)) ≤ D * ν (ball x (radius j)))
    (g : X → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hgL : ∀ x, g x ≤ L) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ x, centeredVolumeMaximal ν radius (fun y => g y ^ p) x ^ (2 / p) ∂ν) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (2 / p) * (2 / p)) * D * ENNReal.ofReal (1 / (2 / p - 1))) *
        (∫⁻ x, g x ^ (2 : ℕ) ∂ν) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < (2 / p : ℝ) := (lt_div_iff₀ hp0).2 (by simpa using hp2)
  have hL' : L ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le hL
  have h := centeredVolumeMaximal_strong ν radius R hr hvol D hdoubling
    (fun y => g y ^ p) (hg.pow_const _) (L ^ p) hL'
    (fun x => ENNReal.rpow_le_rpow (hgL x) hp0.le) hq
  have h_exponent (x : X) : (g x ^ p) ^ (2 / p : ℝ) = g x ^ (2 : ℕ) := by
    rw [← ENNReal.rpow_mul, show p * (2 / p) = (2 : ℝ) by field_simp [hp0.ne']]
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast (g x) 2
  simpa only [h_exponent] using h

/-- The weighted density-radius estimate with the maximal input fully
summed. Geometric pointwise heat estimates remain explicit inputs, but
the right side already has the ambient quadratic gradient energy and
both trace terms from the original formula. -/
theorem weighted_volume_cost_from_local_heat_with_ambient_energy (ν μ : Measure X)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (n M : ℕ)
    {σ d₀ A a V : ℝ} (C₁ C₂ E : ℝ≥0∞)
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hA : 1 ≤ A) (hV : 0 ≤ V) (hC₂ : C₂ ≠ ∞)
    (hM : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M)
    (hmon : RadialMassGrowth μ n d₀ A)
    (radius : ℕ → ℝ) (R : ℝ) (hr : ∀ j, 0 < radius j ∧ radius j ≤ R)
    (hball : ∀ x j, ν (ball x (radius j)) ≠ 0) (D : ℝ≥0∞)
    (hdoubling : ∀ x j, ν (ball x (4 * radius j)) ≤ D * ν (ball x (radius j)))
    (g : X → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hgL : ∀ x, g x ≤ L) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (value trace : X → ℝ≥0∞) (heat : ℕ → X → ℝ≥0∞)
    (htrace : Measurable trace) (hheat : ∀ j, Measurable (heat j))
    (hvol : ∀ j y, ν (closedBall y (3 * volumeDyadicRadius (d₀ / 4) j)) ≤
      ENNReal.ofReal (V * volumeDyadicRadius (d₀ / 4) j ^ (n + 1)))
    (hpoint : ∀ j k x, x ∈ volumeCostCell μ n σ d₀ a (j, k) →
      let r := volumeDyadicRadius (d₀ / 4) j
      let B := closedBall x (volumeShellRadius r k)
      value x ≤ C₁ * ENNReal.ofReal (r ^ 2) *
        (centeredVolumeMaximal ν radius (fun y => g y ^ p) x ^ (2 / p)) +
        C₂ * ENNReal.ofReal (1 / μ.real B) * (∫⁻ y in B, trace y + heat j y ∂μ))
    (herror : ∀ j, (∫⁻ x, heat j x ∂μ) ≤ E * ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2)) :
    (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ∂ν) ≤
        (C₁ * ENNReal.ofReal σ) *
          (((ENNReal.ofReal ((2 : ℝ) ^ (2 / p) * (2 / p)) * D * ENNReal.ofReal (1 / (2 / p - 1))) *
            (∫⁻ x, g x ^ (2 : ℕ) ∂ν))) +
        (C₂ * ENNReal.ofReal (V / a)) *
          ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * (n + 1) + 1 : ℕ) : ℝ≥0∞)) *
            (∫⁻ y, trace y ∂μ) +
          (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) *
            (E * ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2))) := by
  let maximal (x : X) := centeredVolumeMaximal ν radius (fun y => g y ^ p) x ^ (2 / p)
  have hm : Measurable maximal :=
    (measurable_centeredVolumeMaximal ν radius (fun y => g y ^ p) (hg.pow_const _)).pow_const _
  have h_cost := weighted_volume_cost_from_local_heat_estimates ν μ n M C₁ C₂ E
    hn hσ hd₀ ha ha₁ hA hV hC₂ hM hmon maximal value trace heat hm htrace hheat hvol hpoint herror
  refine h_cost.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_right (lintegral_volumeMaximal_rpow_two_div_le_gradient_energy ν radius R hr
    hball D hdoubling g hg L hL hgL hp hp2) _

end YauGap.Sampling
