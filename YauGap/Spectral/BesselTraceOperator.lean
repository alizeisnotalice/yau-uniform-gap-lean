module

public import YauGap.Spectral.BesselTraceAnnuli
public import YauGap.Spectral.BesselTraceDecay
public import YauGap.Spectral.BesselTraceSchur

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace YauGap.Spectral

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean order-(β) potential integrated against a real input
before restriction to a compact testing set. -/
noncomputable def besselTracePotential (β : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, (besselTraceKernel (β / 2) (y - x)).toReal * f y

/-- The actual positive Bessel potential has the uniform Euclidean trace
estimate for all measures of upper (n)-growth on an isometrically
embedded compact testing set. -/
theorem bessel_trace_potential_positive_uniform (e : X → E) (he : Isometry e)
    (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n + 1)
    {β : ℝ} (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (η : Measure X) (K : ℝ),
      0 ≤ K → (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n)) →
      ∀ (f : E → ℝ≥0∞), Measurable f →
        (∫⁻ x, (∫⁻ y : E, besselTraceKernel (β / 2) (y - e x) * f y)^2 ∂η) ≤
          C * ENNReal.ofReal K * ∫⁻ y : E, f y^2 := by
  let s : ℝ := ((n : ℝ) + 1) - 2 * β
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hsn : s < n := by dsimp [s]; linarith
  have hβ : 0 < β := by linarith
  have hβ₂ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hSum : β / 2 + β / 2 = β := by ring
  have hExp : 2 * β - ((n : ℝ) + 1) = -s := by dsimp [s]; ring
  obtain ⟨D, hD, hDecay⟩ := bessel_trace_kernel_decay n hn hDim hβ hβ₁
  obtain ⟨C, hC, hRows⟩ := bessel_trace_uniform_singular_row (X := X) n hn s hs hsn D hD
  obtain ⟨N, hN⟩ := bessel_trace_mass_bound_of_compact (X := X)
  refine ⟨C, hC, fun η K hK hBall f hf => ?_⟩
  have hη : η univ ≤ (N : ℝ≥0∞) * ENNReal.ofReal K := hN η _ fun x => by
    simpa only [one_pow, mul_one] using hBall x 1 zero_lt_one le_rfl
  let : IsFiniteMeasure η := ⟨hη.trans_lt (ENNReal.mul_lt_top
    (ENNReal.natCast_lt_top N) ENNReal.ofReal_lt_top)⟩
  let J (p : X × E) := besselTraceKernel (β / 2) (p.2 - e p.1)
  have hJ : Measurable J :=
    (bessel_trace_kernel_measurable (β / 2)).comp
      (measurable_snd.sub (he.continuous.measurable.comp measurable_fst))
  apply bessel_trace_gram_bound η (volume : Measure E) J hJ _ _ f hf
  intro x
  let k (z : X) := besselTraceKernel β (e x - e z)
  have hk : Measurable k :=
    (bessel_trace_kernel_measurable β).comp (measurable_const.sub he.continuous.measurable)
  have hNorm (z : X) : ‖e x - e z‖ = dist z x := by
    rw [← dist_eq_norm, he.dist_eq, dist_comm]
  have hGram (z : X) : besselTraceGram volume J (x, z) = k z := by
    simpa only [besselTraceGram, J, k, hSum] using
      bessel_trace_kernel_gram (e x) (e z) hβ₂ hβ₂
  simp_rw [hGram]
  apply hRows η K x k hK hk hBall
  · intro z hz _
    have h := hDecay (e x - e z) (by rwa [hNorm])
    simpa only [hExp, hNorm] using h
  · intro z hz
    have hz₀ : 0 < dist z x := zero_lt_one.trans_le hz
    have h := hDecay (e x - e z) (by rwa [hNorm])
    rw [hExp, hNorm] at h
    apply h.trans
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_one_of_one_le_of_nonpos hz (neg_nonpos.mpr hs))) D).trans_eq ?_
    rw [ENNReal.ofReal_one, mul_one]

/-- The same squared bound for the real Euclidean Bessel potential.
The nonnegative kernel bound applied to the absolute value controls
the ordinary Bochner integral evaluated at each testing point. -/
theorem bessel_trace_potential_uniform (e : X → E) (he : Isometry e)
    (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n + 1)
    {β : ℝ} (hβ₀ : 1 / 2 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (η : Measure X) (K : ℝ),
      0 ≤ K → (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n)) →
      ∀ (f : E → ℝ), Measurable f →
        (∫⁻ x, ENNReal.ofReal (‖besselTracePotential β f (e x)‖ ^ 2) ∂η) ≤
          C * ENNReal.ofReal K * ∫⁻ y : E, ENNReal.ofReal (‖f y‖^2) := by
  obtain ⟨C, hC, hBound⟩ := bessel_trace_potential_positive_uniform e he n hn hDim hβ₀ hβ₁
  refine ⟨C, hC, fun η K hK hBall f hf => ?_⟩
  have hm : Measurable (fun y => ENNReal.ofReal ‖f y‖) := hf.norm.ennreal_ofReal
  have hSquare (t : ℝ) : ENNReal.ofReal (‖t‖^2) = (ENNReal.ofReal ‖t‖)^2 :=
    ENNReal.ofReal_pow (norm_nonneg _) _
  simp_rw [hSquare]
  apply (lintegral_mono fun x => pow_le_pow_left₀ zero_le ?_ 2).trans
    (hBound η K hK hBall _ hm)
  rw [besselTracePotential, ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

end YauGap.Spectral
