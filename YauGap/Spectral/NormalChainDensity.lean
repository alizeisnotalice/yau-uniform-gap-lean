module

public import YauGap.Spectral.NormalChainSphereMeasure

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

noncomputable def normalChainDensity (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity (fun y=>ENNReal.ofReal (f y))

theorem normal_chain_density_finite (μ : Measure X) (f : X → ℝ)
    (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) : IsFiniteMeasure (normalChainDensity μ f) := by
  unfold normalChainDensity
  apply isFiniteMeasure_withDensity
  have h := (hasFiniteIntegral_iff_norm f).mp hf.hasFiniteIntegral
  have he : (∫⁻ y,ENNReal.ofReal (‖f y‖) ∂μ) = ∫⁻ y,ENNReal.ofReal (f y) ∂μ :=
    lintegral_congr_ae (h₀.mono fun y hy => by
      change ENNReal.ofReal (‖f y‖)=ENNReal.ofReal (f y)
      rw [Real.norm_of_nonneg hy])
  rw [← he]
  exact lt_top_iff_ne_top.mp h

theorem normal_chain_density_integral (μ : Measure X) (f g : X → ℝ)
    (hf : AEMeasurable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    (∫ y,g y ∂normalChainDensity μ f) = ∫ y,f y*g y ∂μ := by
  rw [normalChainDensity,integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (h₀.mono fun y hy=>by
    change (ENNReal.ofReal (f y)).toReal • g y=f y*g y
    rw [ENNReal.toReal_ofReal hy,smul_eq_mul])

theorem normal_chain_density_mass_real (μ : Measure X) (f : X → ℝ)
    (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    (normalChainDensity μ f).real univ = ∫ y,f y ∂μ := by
  have h := normal_chain_density_integral μ f (fun _=>1) hf.aemeasurable h₀
  simpa only [integral_const,smul_eq_mul,mul_one] using h

theorem normal_chain_density_ae (μ : Measure X) (f : X → ℝ) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ,p x) : ∀ᵐ x ∂normalChainDensity μ f,p x :=
  (withDensity_absolutelyContinuous _ _).ae_le hp

end YauGap.Spectral
