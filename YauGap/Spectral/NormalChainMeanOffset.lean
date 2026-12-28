module

public import YauGap.Spectral.NormalChainBulkContinuous
public import YauGap.Spectral.BesselTraceAreaJet
public import YauGap.Spectral.NormalChainBulkMean

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Intrinsic YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))}

theorem normal_chain_area_probability_ae (hM : Hypersurface M) :
    ∀ᵐ x ∂areaProbability M, x ∈ M := by
  exact Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet)
    (ENNReal.ofReal (area M)⁻¹)

theorem normal_chain_area_probability_one (hM : Hypersurface M) :
    IsProbabilityMeasure (areaProbability M) := by
  constructor
  rw [← bessel_trace_map_area_probability hM,
    Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  exact bessel_trace_area_probability_mass hM

/-- The genuine scalar offset is the negative area-probability mean of
the volume-centered representative: this comes from pointwise trace
and the exact centered original trace, not ambient equality on M. -/
theorem normal_chain_mean_offset (hM : Hypersurface M) {r : ℝ}
    (g : testSpace hM) (a v w : E (n+2) → ℝ) (ha : Continuous a)
    (hv : Continuous v) (hw : Continuous w) (d : ℝ)
    (hga : (embed hM g).val = surfaceL2 hM a ha)
    (hRel : ∀ x, v x = w x + d)
    (hTrace : EqOn v (fun x => (Real.sqrt r)⁻¹ * a x) M) :
    (∫ x, w x ∂areaProbability M) = -d ∧
      d^2 ≤ ∫ x, (w x)^2 ∂areaProbability M := by
  let τ := areaProbability M
  let : IsProbabilityMeasure τ := normal_chain_area_probability_one hM
  have hAE : ∀ᵐ x ∂τ, x ∈ M := normal_chain_area_probability_ae hM
  have hMean : (∫ x, a x ∂τ) = 0 := by
    rw [integral_areaProbability hM]
    have h₀ := centered_mean hM (embed hM g)
    rw [hga,integral_congr_ae (surfaceL2_ae hM a ha)] at h₀
    rw [h₀,zero_div]
  have hv₀ : (∫ x, v x ∂τ) = 0 := by
    rw [integral_congr_ae (hAE.mono fun x hx => hTrace hx),integral_const_mul,hMean,mul_zero]
  have hCompact : IsCompact M := hM.1
  have hMem (u : E (n+2) → ℝ) (hu : Continuous u) : MemLp u 2 τ := by
    obtain ⟨R,hR⟩ := hCompact.exists_bound_of_continuousOn hu.continuousOn
    exact MemLp.of_bound hu.aestronglyMeasurable R (hAE.mono fun x hx => hR x hx)
  have hwI := (hMem w hw).integrable (by norm_num)
  have hEq : (∫ x, w x ∂τ) = -d := by
    simp_rw [hRel] at hv₀
    rw [integral_add hwI (integrable_const d),integral_const,
      smul_eq_mul,measureReal_def,measure_univ,ENNReal.toReal_one,one_mul] at hv₀
    linarith
  refine ⟨hEq,?_⟩
  have hSq := normal_chain_mean_square_decomposition τ w (hMem w hw) (-d)
    (by simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] using hEq)
  have hPos : 0 ≤ ∫ x, (w x-(-d))^2 ∂τ := integral_nonneg fun _ => sq_nonneg _
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, neg_sq] at hSq
  linarith

end YauGap.Spectral
