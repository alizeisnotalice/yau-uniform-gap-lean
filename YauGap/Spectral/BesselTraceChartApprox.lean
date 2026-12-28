module

public import YauGap.Spectral.BesselTraceMollifierApprox
public import YauGap.Spectral.BesselTraceLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal SchwartzMap ContDiff Topology

namespace YauGap.Spectral

variable {S E : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform growth on the ambient compact space bounds the actual
restriction of each Schwartz function to the chart, independently of
its values outside the chart. -/
theorem bessel_trace_chart_schwartz_bound (K₀ : Set E) (hCpt : IsCompact K₀)
    (ψ : K₀ → S) (hψ : MeasurableEmbedding ψ) (L : ℝ) (hL : 1 ≤ L)
    (hLip : ∀ z x, dist (ψ z) (ψ x) ≤ L * dist z x)
    (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n+1)
    {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (η : Measure S) (K : ℝ), 0 ≤ K →
      (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
      ∀ a : 𝓢(E, ℂ),
        (∫⁻ y : K₀, ENNReal.ofReal (‖(a y).re‖^2) ∂η.comap ψ) ≤
          C * ENNReal.ofReal K * besselTraceSchwartzEnergy β a := by
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hCpt
  obtain ⟨V, hV, hGrowth⟩ := bessel_trace_chart_measure_growth ψ hψ L hL hLip n
  obtain ⟨C, hC, hTrace⟩ := bessel_trace_potential_uniform (Subtype.val : K₀ → E)
    isometry_subtypeVal n hn hDim hβ₀ hβ₁
  refine ⟨C * ENNReal.ofReal V, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
    fun η K hK hBall a => ?_⟩
  have hβ : 0 < β := by linarith
  let f (y : E) := (besselTraceSchwartzData (β/2) a y).re
  have hf : Measurable f :=
    Complex.continuous_re.measurable.comp (besselTraceSchwartzData (β/2) a).continuous.measurable
  simp_rw [← bessel_trace_schwartz_real_potential hβ a]
  have h := hTrace (η.comap ψ) (V*K) (mul_nonneg hV hK)
    (hGrowth η K hK hBall) f hf
  refine (by simpa only [ENNReal.ofReal_mul hV, ← mul_assoc] using h :
    _ ≤ (C * ENNReal.ofReal V) * ENNReal.ofReal K *
      ∫⁻ y, ENNReal.ofReal (‖f y‖^2)).trans ?_
  apply mul_le_mul_right
  rw [← bessel_trace_schwartz_energy_data β a]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2)

/-- The same estimate for a true continuous profile with ordinary
smooth L² approximants of bounded first derivative. This extends the
trace to the pointwise representative, by Fatou on the chart measure. -/
theorem bessel_trace_chart_continuous_bound (K₀ : Set E) (hCpt : IsCompact K₀)
    (ψ : K₀ → S) (hψ : MeasurableEmbedding ψ) (L : ℝ) (hL : 1 ≤ L)
    (hLip : ∀ z x, dist (ψ z) (ψ x) ≤ L * dist z x)
    (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n+1)
    {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (η : Measure S) (K : ℝ), 0 ≤ K →
      (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
      ∀ (g : E → ℝ), Continuous g → HasCompactSupport g →
        ∀ (f : ℕ → E → ℝ), (∀ j, ContDiff ℝ ∞ (f j)) → (∀ j, HasCompactSupport (f j)) →
          Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (‖f j x-g x‖^2)) atTop (𝓝 0) →
        ∀ B : ℝ≥0∞, (∀ j, (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (f j) x‖^2)) ≤ B) →
        (∫⁻ y : K₀, ENNReal.ofReal (‖g y‖^2) ∂η.comap ψ) ≤
          C * ENNReal.ofReal K *
          (∫⁻ x, ENNReal.ofReal (‖g x‖^2))^(1-β) *
            ((∫⁻ x, ENNReal.ofReal (‖g x‖^2)) +
              (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (((2*Real.pi)^2)⁻¹) * B)^β := by
  obtain ⟨C, hC, hTrace⟩ := bessel_trace_chart_schwartz_bound K₀ hCpt ψ hψ L hL hLip n hn hDim hβ₀ hβ₁
  refine ⟨C, hC, fun η K hK hBall g hg hG f hf hF hLim B hB => ?_⟩
  obtain ⟨a, hA, hE, hH⟩ := bessel_trace_continuous_profile_schwartz g hg hG f hf hF hLim B hB
  let q (j : ℕ) (y : K₀) := ENNReal.ofReal (‖(a j y).re‖^2)
  have hq (j : ℕ) : Measurable (q j) :=
    (((Complex.continuous_re.comp (a j).continuous).comp continuous_subtypeVal).norm.pow 2).measurable.ennreal_ofReal
  have hP (y : K₀) : Filter.liminf (fun j => q j y) atTop = ENNReal.ofReal (‖g y‖^2) :=
    (ENNReal.tendsto_ofReal ((hA y).norm.pow 2)).liminf_eq
  let d := ∫⁻ x, ENNReal.ofReal (‖g x‖^2)
  let H := d + (Module.finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal (((2*Real.pi)^2)⁻¹) * B
  let Z := C * ENNReal.ofReal K * d^(1-β) * H^β
  have hZ (j : ℕ) : (∫⁻ y : K₀, q j y ∂η.comap ψ) ≤ Z := by
    refine (hTrace η K hK hBall (a j)).trans ?_
    have h := (bessel_trace_schwartz_energy_interpolation (a j)
      (by linarith : 0 ≤ β) hβ₁.le).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (hE j) (sub_nonneg.mpr hβ₁.le))
        (ENNReal.rpow_le_rpow (hH j) (by linarith)))
    dsimp only [Z]
    rw [mul_assoc (C * ENNReal.ofReal K)]
    exact mul_le_mul_right h _
  calc
    _ = ∫⁻ y : K₀, Filter.liminf (fun j => q j y) atTop ∂η.comap ψ := by simp_rw [hP]
    _ ≤ Filter.liminf (fun j => ∫⁻ y : K₀, q j y ∂η.comap ψ) atTop := lintegral_liminf_le hq
    _ ≤ Filter.liminf (fun _ : ℕ => Z) atTop := Filter.liminf_le_liminf (.of_forall hZ)
    _ = _ := tendsto_const_nhds.liminf_eq

end YauGap.Spectral
