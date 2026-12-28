module

public import YauGap.Sampling.VolumeSphereLimit
public import YauGap.Sampling.VolumeReal

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Convert the nonnegative weighted estimate on the actual sphere to
the original real integral, and obtain the required integrability. -/
theorem real_weighted_sphere_volume_cost_of_lintegral
    (n : ℕ) (hn : 0 < n) (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ]
    {σ d₀ A : ℝ} (hσ : 0 < σ) (hd₀ : 0 < d₀) (hA : 0 ≤ A) (hmon : RadialMassGrowth μ n d₀ A)
    (z g : sphere (0 : F) 1 → ℝ) (hz : Measurable z)
    (h₁ : Integrable (fun x => g x ^ 2) (samplingSphereVolume (n + 1)))
    (h₂ : Integrable (fun x => z x ^ 2) μ) (E : ℝ) (hE : 0 ≤ E)
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (h_bound : (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * ENNReal.ofReal (z x ^ 2)
      ∂samplingSphereVolume (n + 1)) ≤ K * (ENNReal.ofReal σ *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂samplingSphereVolume (n + 1)) +
        (∫⁻ x, ENNReal.ofReal (z x ^ 2) ∂μ) + ENNReal.ofReal E)) :
    IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ d₀ x ^ 2)
        {x | densityRadius μ n σ d₀ x < d₀ / 4} (samplingSphereVolume (n + 1)) ∧
    σ * (∫ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
        z x ^ 2 / densityRadius μ n σ d₀ x ^ 2 ∂samplingSphereVolume (n + 1)) ≤
      K.toReal * (σ * (∫ x, g x ^ 2 ∂samplingSphereVolume (n + 1)) + (∫ x, z x ^ 2 ∂μ) + E) := by
  let ν := samplingSphereVolume (F := F) (n + 1)
  let ρ := densityRadius μ n σ d₀
  let S := {x | ρ x < d₀ / 4}
  let G := ∫ x, g x ^ 2 ∂ν
  let T := ∫ x, z x ^ 2 ∂μ
  let C := K.toReal * (σ * G + T + E)
  have hG : 0 ≤ G := integral_nonneg (fun _ => sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨a, ha, h_min⟩ := densityRadius_uniform_pos_of_radial_growth μ hn hσ hd₀ hA hmon
  have hρ : Measurable ρ := measurable_densityRadius_for_volume μ n hσ.le hd₀.le ha h_min
  have h_lim : (∫⁻ x in S, ENNReal.ofReal (σ / ρ x ^ 2) * ENNReal.ofReal (z x ^ 2) ∂ν) ≤
      ENNReal.ofReal C := by
    have hG' := ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall (fun _ => sq_nonneg _))
    have hT' := ofReal_integral_eq_lintegral_ofReal h₂ (Eventually.of_forall (fun _ => sq_nonneg _))
    change _ ≤ ENNReal.ofReal (K.toReal * (σ * G + T + E))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK,
      ENNReal.ofReal_add (by positivity) hE, ENNReal.ofReal_add (by positivity) hT,
      ENNReal.ofReal_mul hσ.le]
    rw [show ENNReal.ofReal G = _ from hG', show ENNReal.ofReal T = _ from hT']
    exact h_bound
  obtain ⟨h_integrable, h_cost⟩ := real_weighted_volume_integral_of_lintegral_bound ν S z ρ hz hρ
    hσ.le (by dsimp only [C]; positivity) h_lim
  have h_integrable' : IntegrableOn (fun x => z x ^ 2 / ρ x ^ 2) S ν := by
    have h := h_integrable.const_mul σ⁻¹
    have h_eq (x : sphere (0 : F) 1) : σ⁻¹ * (σ * z x ^ 2 / ρ x ^ 2) = z x ^ 2 / ρ x ^ 2 := by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    change Integrable (fun x => z x ^ 2 / ρ x ^ 2) (ν.restrict S)
    simpa only [h_eq] using h
  refine ⟨h_integrable', ?_⟩
  change σ * (∫ x in S, z x ^ 2 / ρ x ^ 2 ∂ν) ≤ C
  rw [← integral_const_mul]
  simpa only [mul_div_assoc] using h_cost

end YauGap.Sampling
