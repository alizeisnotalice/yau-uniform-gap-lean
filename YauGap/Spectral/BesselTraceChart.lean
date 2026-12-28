module

public import YauGap.Spectral.BesselTraceOperator
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace YauGap.Spectral

variable {S X : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Pulling an ambient growth measure back to the coordinate patch of a
Lipschitz measurable embedding keeps the same growth exponent. The
finite ambient cover controls the chart radii above the small scale. -/
theorem bessel_trace_chart_measure_growth (ψ : X → S) (hψ : MeasurableEmbedding ψ)
    (L : ℝ) (hL : 1 ≤ L) (hLip : ∀ z x, dist (ψ z) (ψ x) ≤ L * dist z x) (n : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (η : Measure S) (K : ℝ), 0 ≤ K →
      (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n)) →
      ∀ x r, 0 < r → r ≤ 1 → (η.comap ψ) (ball x r) ≤ ENNReal.ofReal ((V * K) * r^n) := by
  obtain ⟨N, hN⟩ := bessel_trace_mass_bound_of_compact (X := S)
  let V := max 1 (N : ℝ) * L^n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hP : 0 ≤ L^n := pow_nonneg hL₀.le _
  refine ⟨V, mul_nonneg (zero_le_one.trans (le_max_left _ _)) hP, fun η K hK hBall x r hr _ => ?_⟩
  rw [Measure.comap_apply ψ hψ.injective (fun _ => hψ.measurableSet_image.mpr) _ measurableSet_ball]
  by_cases hs : L*r ≤ 1
  · have hSet : ψ '' ball x r ⊆ ball (ψ x) (L*r) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hLip z x).trans_lt (mul_lt_mul_of_pos_left hz hL₀)
    refine (measure_mono hSet).trans ((hBall (ψ x) (L*r) (mul_pos hL₀ hr) hs).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    calc
      K * L^n = (1 * L^n) * K := by ring
      _ ≤ V * K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hK
  · have hMass : η univ ≤ (N : ℝ≥0∞) * ENNReal.ofReal K :=
      hN η _ fun x => by simpa only [one_pow, mul_one] using hBall x 1 zero_lt_one le_rfl
    refine (measure_mono (subset_univ _)).trans (hMass.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    have hK₀ : 0 ≤ (N : ℝ)*K := mul_nonneg (Nat.cast_nonneg _) hK
    have hR : 1 ≤ (L*r)^n := one_le_pow₀ (le_of_lt (lt_of_not_ge hs))
    calc
      (N : ℝ) * K = (N : ℝ) * K * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * K * (L*r)^n := mul_le_mul_of_nonneg_left hR hK₀
      _ = (((N : ℝ) * L^n) * K) * r^n := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hP) hK) (pow_nonneg hr.le _)

/-- A square integral supported on a measurable chart image equals its
actual coordinate pullback integral. -/
theorem bessel_trace_chart_lintegral (ψ : X → S) (hψ : MeasurableEmbedding ψ)
    (η : Measure S) (f : S → ℝ≥0∞) (hf : Measurable f)
    (hZero : ∀ x ∉ range ψ, f x = 0) :
    (∫⁻ x, f x ∂η) = ∫⁻ y, f (ψ y) ∂η.comap ψ := by
  have hMap : (η.comap ψ).map ψ = η.restrict (range ψ) := by
    ext U hU
    rw [Measure.map_apply hψ.measurable hU, Measure.restrict_apply hU]
    exact Measure.comap_preimage ψ η hψ.injective hψ.measurable
      (fun _ h => (hψ.measurableSet_image.mpr h).nullMeasurableSet) hU
  rw [← lintegral_map hf hψ.measurable, hMap]
  have hR : MeasurableSet (range ψ) := by
    rw [← image_univ]
    exact hψ.measurableSet_image.mpr MeasurableSet.univ
  rw [← lintegral_add_compl _ hR, show (∫⁻ x in (range ψ)ᶜ, f x ∂η) = 0 from
    setLIntegral_eq_zero hZero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The chart restriction estimate when the local function is given as
the usual representative of a Euclidean Bessel potential of order β. -/
theorem bessel_trace_local_chart (K₀ : Set E) (hCpt : IsCompact K₀)
    (ψ : K₀ → S) (hψ : MeasurableEmbedding ψ)
    (L : ℝ) (hL : 1 ≤ L) (hLip : ∀ z x, dist (ψ z) (ψ x) ≤ L * dist z x)
    (n : ℕ) (hn : 0 < n) (hDim : Module.finrank ℝ E = n+1)
    {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (η : Measure S) (K : ℝ), 0 ≤ K →
      (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n)) →
      ∀ (u : S → ℝ) (f : E → ℝ), Measurable u → Measurable f →
        (∀ x ∉ range ψ, u x = 0) →
        (∀ y : K₀, u (ψ y) = besselTracePotential β f y) →
        (∫⁻ x, ENNReal.ofReal (‖u x‖^2) ∂η) ≤
          C * ENNReal.ofReal K * ∫⁻ y : E, ENNReal.ofReal (‖f y‖^2) := by
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hCpt
  obtain ⟨V, hV, hGrowth⟩ := bessel_trace_chart_measure_growth ψ hψ L hL hLip n
  obtain ⟨C, hC, hTrace⟩ := bessel_trace_potential_uniform (Subtype.val : K₀ → E)
    isometry_subtypeVal n hn hDim hβ₀ hβ₁
  refine ⟨C * ENNReal.ofReal V, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
    fun η K hK hBall u f hu hf hu₀ hLocal => ?_⟩
  have hM : Measurable (fun x => ENNReal.ofReal (‖u x‖^2)) := (hu.norm.pow_const _).ennreal_ofReal
  rw [bessel_trace_chart_lintegral ψ hψ η _ hM (fun x hx => by simp only
      [hu₀ x hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero])]
  simp_rw [hLocal]
  simpa only [ENNReal.ofReal_mul hV, ← mul_assoc] using
    hTrace (η.comap ψ) (V*K) (mul_nonneg hV hK) (hGrowth η K hK hBall) f hf

end YauGap.Spectral
