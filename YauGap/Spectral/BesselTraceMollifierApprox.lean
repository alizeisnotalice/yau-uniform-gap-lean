module

public import YauGap.Spectral.BesselTraceMollifierJet
public import YauGap.Spectral.BesselTraceH1Bound
public import YauGap.Spectral.BesselTraceInterpolation
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section

open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A continuous Euclidean profile with genuine smooth L² approximants
of bounded gradients has localized Schwartz approximations at its
actual point values; neither a trace nor a Sobolev inequality is a
hypothesis. -/
theorem bessel_trace_continuous_profile_schwartz (g : E → ℝ) (hg : Continuous g)
    (hG : HasCompactSupport g) (f : ℕ → E → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hF : ∀ j, HasCompactSupport (f j))
    (hLim : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (‖f j x-g x‖^2)) atTop (𝓝 0))
    (B : ℝ≥0∞) (hB : ∀ j, (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (f j) x‖^2)) ≤ B) :
    ∃ a : ℕ → 𝓢(E, ℂ), (∀ x, Tendsto (fun i => (a i x).re) atTop (𝓝 (g x))) ∧
      (∀ i, (∫⁻ x, ENNReal.ofReal (‖a i x‖^2)) ≤ ∫⁻ x, ENNReal.ofReal (‖g x‖^2)) ∧
      (∀ i, besselTraceSchwartzEnergy 1 (a i) ≤
        (∫⁻ x, ENNReal.ofReal (‖g x‖^2)) +
        (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (((2*Real.pi)^2)⁻¹) * B) := by
  let μ : Measure E := volume
  let u (i : ℕ) := besselTraceMollify μ g i
  have hU (i : ℕ) : ContDiff ℝ ∞ (u i) := bessel_trace_mollify_smooth μ g hg i
  have hUs (i : ℕ) : HasCompactSupport (u i) := bessel_trace_mollify_compact μ g hG i
  let v (i : ℕ) (x : E) : ℂ := u i x
  have hV (i : ℕ) : ContDiff ℝ ∞ (v i) := Complex.ofRealCLM.contDiff.comp (hU i)
  have hVs (i : ℕ) : HasCompactSupport (v i) := by
    apply (hUs i).of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    by_contra h
    apply hx
    change (u i x : ℂ) = 0
    rw [notMem_support.mp h, Complex.ofReal_zero]
  let a (i : ℕ) := (hVs i).toSchwartzMap (hV i)
  refine ⟨a, fun x => ?_, fun i => ?_, fun i => ?_⟩
  · exact bessel_trace_mollify_pointwise μ g hg x
  · change (∫⁻ x, ENNReal.ofReal (‖(u i x : ℂ)‖^2)) ≤ _
    simp_rw [Complex.norm_real]
    exact bessel_trace_mollify_energy_le μ g hg hG i
  · have hEn := bessel_trace_mollify_energy_le μ g hg hG i
    have hGrad : (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (u i) x‖^2)) ≤ B := by
      let Q (j : ℕ) (x : E) :=
        ENNReal.ofReal (‖fderiv ℝ (besselTraceMollify μ (f j) i) x‖^2)
      have hMeas (j : ℕ) : Measurable (Q j) :=
        (((bessel_trace_mollify_smooth μ (f j) (hf j).continuous i).continuous_fderiv
          (by simp)).norm.pow 2).measurable.ennreal_ofReal
      have hPoint (x : E) : Filter.liminf (fun j => Q j x) atTop =
          ENNReal.ofReal (‖fderiv ℝ (u i) x‖^2) :=
        (ENNReal.tendsto_ofReal ((bessel_trace_mollifier_deriv_limit μ f g
          (fun j => (hf j).continuous) hF hg hG hLim i x).norm.pow 2)).liminf_eq
      calc
        _ = ∫⁻ x, Filter.liminf (fun j => Q j x) atTop := by simp_rw [hPoint]
        _ ≤ Filter.liminf (fun j => ∫⁻ x, Q j x) atTop := lintegral_liminf_le hMeas
        _ ≤ Filter.liminf (fun _ : ℕ => B) atTop := by
          exact Filter.liminf_le_liminf (.of_forall fun j => (bessel_trace_mollify_gradient_energy_le μ (f j)
            ((hf j).of_le (by simp)) (hF j) i).trans (hB j))
        _ = _ := tendsto_const_nhds.liminf_eq
    have hD (x : E) : ‖fderiv ℝ (a i : E → ℂ) x‖ ≤ ‖fderiv ℝ (u i) x‖ := by
      have hdiff := ((hU i).differentiable (by simp) x).hasFDerivAt
      have h := (Complex.ofRealCLM.hasFDerivAt.comp x hdiff).fderiv
      change ‖fderiv ℝ (Complex.ofRealCLM ∘ u i) x‖ ≤ _
      rw [h]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [Complex.ofRealCLM_norm, one_mul])
    calc
      _ ≤ (∫⁻ x, ENNReal.ofReal (‖a i x‖^2)) +
            (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (((2*Real.pi)^2)⁻¹) *
              ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (a i : E → ℂ) x‖^2) :=
        bessel_trace_schwartz_energy_one_le (a i)
      _ ≤ _ := by
        apply add_le_add
        · change (∫⁻ x, ENNReal.ofReal (‖(u i x : ℂ)‖^2)) ≤ _
          simp_rw [Complex.norm_real]
          exact hEn
        · apply mul_le_mul_right
          exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (hD x) 2)).trans hGrad

end YauGap.Spectral
