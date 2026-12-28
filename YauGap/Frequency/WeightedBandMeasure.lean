module

public import YauGap.Frequency.WeightedBandGrowth
public import YauGap.Spectral.BesselTraceArea

/-! # The actual u²τ probability on the spherical subtype -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Geometry Harmonic Intrinsic Resolvent Spectral

variable {n : ℕ} {M : Set (E (n+2))}

local notation "S" => BesselTraceSphere (E (n+2))

def lowBandWeightedArea (M : Set (E (n+2))) (u : E (n+2)→ℝ) : Measure S :=
  (besselTraceAreaProbability M).withDensity (fun x:S=>ENNReal.ofReal (u x.val^2))

theorem lowBandWeightedArea_lintegral (hM : Hypersurface M) {u : E (n+2)→ℝ} (hu : Measurable u)
    (f : E (n+2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x:S,f x.val∂lowBandWeightedArea M u)=∫⁻ x,ENNReal.ofReal (u x^2)*f x∂areaProbability M := by
  unfold lowBandWeightedArea
  have hD : Measurable (fun x:S=>ENNReal.ofReal (u x.val^2)) :=
    (((hu.pow_const 2).comp measurable_subtypeVal).ennreal_ofReal)
  have hF : Measurable (fun x:S=>f x.val):=hf.comp measurable_subtypeVal
  have hG : Measurable (fun x=>ENNReal.ofReal (u x^2)*f x) := (hu.pow_const 2).ennreal_ofReal.mul hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF,←bessel_trace_map_area_probability hM,
    lintegral_map hG measurable_subtypeVal]
  rfl

theorem lowBandWeightedArea_mass (hM : Hypersurface M) {u : E (n+2)→ℝ}
    (hu : Continuous u) (hnorm : (∫ x,u x^2∂areaProbability M)=1) :
    lowBandWeightedArea M u univ=1 := by
  have h := lowBandWeightedArea_lintegral hM hu.measurable (fun _=>1) measurable_const
  simp only [mul_one,lintegral_const,one_mul] at h
  have hi : Integrable (fun x=>u x^2) (areaProbability M) :=
    (surface_integrable_of_continuousOn hM (hu.pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _),hnorm,ENNReal.ofReal_one] at h
  exact h

theorem lowBandWeightedArea_support (hM : Hypersurface M) {u : E (n+2)→ℝ} :
    ∀ᵐ y:S∂lowBandWeightedArea M u,y.val∈M := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h : ∀ᵐ x∂areaProbability M,x∈M := Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) _
  rw [←bessel_trace_map_area_probability hM] at h
  exact ae_of_ae_map measurable_subtypeVal.aemeasurable h

theorem lowBandWeightedArea_growth (hM : Hypersurface M) (hn : 0<n) {u : E (n+2)→ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hcut : ∀ i,i∉bandIndices hM (3*(n:ℝ)/4)→
      graphCoefficient hM (smoothGraphVector hM u hu) i=0)
    (hnorm : (∫ x,u x^2∂areaProbability M)=1)
    (p : S) {ρ : ℝ} (hρ : 0<ρ) :
    lowBandWeightedArea M u (ball p ρ)≤ENNReal.ofReal (Real.exp (1/4+(n:ℝ)^2/2+3*(n:ℝ)/2)*ρ^n) := by
  let f : E (n+2)→ℝ≥0∞ := (ball p.val ρ).indicator (fun _=>1)
  have hf : Measurable f:=measurable_const.indicator measurableSet_ball
  have h := lowBandWeightedArea_lintegral hM hu.continuous.measurable f hf
  have he₁ : (fun x:S=>f x.val)=(ball p ρ).indicator (fun _=>1) := by
    funext x
    by_cases hx:x∈ball p ρ
    · rw [indicator_of_mem hx]
      exact indicator_of_mem (show x.val∈ball p.val ρ from hx) _
    · rw [indicator_of_notMem hx]
      exact indicator_of_notMem (show x.val∉ball p.val ρ from hx) _
  have he₂ : (fun x=>ENNReal.ofReal (u x^2)*f x)=(ball p.val ρ).indicator (fun x=>ENNReal.ofReal (u x^2)) := by
    funext x
    by_cases hx:x∈ball p.val ρ
    · unfold f;rw [indicator_of_mem hx,indicator_of_mem hx,mul_one]
    · unfold f;rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  rw [he₁,he₂,lintegral_indicator_const measurableSet_ball,one_mul,
    lintegral_indicator measurableSet_ball] at h
  have hi : Integrable (fun x=>u x^2) (areaProbability M) :=
    (surface_integrable_of_continuousOn hM (hu.continuous.pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  rw [←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun _=>sq_nonneg _)] at h
  rw [h]
  apply ENNReal.ofReal_le_ofReal
  have hb := lowBand_square_growth hM hn hu hcut p.val (mem_sphere_zero_iff_norm.mp p.property) hρ
  rwa [hnorm,mul_one] at hb

end YauGap.Frequency
