module

public import YauGap.Spectral.BesselTraceGammaMix
public import YauGap.Spectral.BesselTraceGaussian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Heat kernel at the time corresponding to the Fourier multiplier
`exp (-t * ‖ξ‖²)` with the ordinary `2π` Fourier convention. -/
noncomputable def besselTraceScaledHeat (t : ℝ) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (besselTraceGaussian (t / (4 * Real.pi^2)) z)

omit [FiniteDimensional ℝ E] in
theorem bessel_trace_scaled_heat_measurable :
    Measurable (fun p : ℝ × E => besselTraceScaledHeat p.1 p.2) := by
  let T : ℝ × E → ℝ := fun p => p.1 / (4 * Real.pi^2)
  have hT : Measurable T := measurable_fst.div_const _
  unfold besselTraceScaledHeat besselTraceGaussian
  exact ((((measurable_const.mul hT).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      (((continuous_norm.measurable.comp measurable_snd).pow_const (2 : ℕ)).neg.div
        (measurable_const.mul hT))))).ennreal_ofReal

private theorem bessel_trace_scaled_heat_semigroup (x z : E) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    (∫⁻ y : E, besselTraceScaledHeat t (y - x) * besselTraceScaledHeat s (y - z)) =
      besselTraceScaledHeat (t + s) (x - z) := by
  let c : ℝ := 4 * Real.pi^2
  have hc : 0 < c := by dsimp [c]; positivity
  let F (y : E) := besselTraceGaussian (t / c) (y - x) * besselTraceGaussian (s / c) (y - z)
  have hPos (t : ℝ) (z : E) (ht : 0 < t) : 0 < besselTraceGaussian t z := by
    unfold besselTraceGaussian
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hEq : (∫ y : E, F y) = besselTraceGaussian ((t + s) / c) (x - z) := by
    rw [add_div]
    exact bessel_trace_gaussian_semigroup x z (div_pos ht hc) (div_pos hs hc)
  have hInt : Integrable F := by
    by_contra hNo
    rw [integral_undef hNo] at hEq
    exact (hPos _ _ (div_pos (add_pos ht hs) hc)).ne' hEq.symm
  have hNonneg : 0 ≤ᵐ[(volume : Measure E)] F := ae_of_all _ fun y =>
    mul_nonneg (hPos _ _ (div_pos ht hc)).le (hPos _ _ (div_pos hs hc)).le
  change (∫⁻ y : E, ENNReal.ofReal (besselTraceGaussian (t / c) (y - x)) *
    ENNReal.ofReal (besselTraceGaussian (s / c) (y - z))) =
      ENNReal.ofReal (besselTraceGaussian ((t + s) / c) (x - z))
  rw [← hEq, ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  exact lintegral_congr fun y => by
    dsimp only [F]
    rw [ENNReal.ofReal_mul (hPos _ _ (div_pos ht hc)).le]

/-- The positive Bessel kernel of order `2p` obtained by gamma mixing the
normalized heat kernel. -/
noncomputable def besselTraceKernel (p : ℝ) (z : E) : ℝ≥0∞ :=
  ∫⁻ t, besselTraceScaledHeat t z * gammaPDF p 1 t

omit [FiniteDimensional ℝ E] in
theorem bessel_trace_kernel_measurable (p : ℝ) :
    Measurable (besselTraceKernel p : E → ℝ≥0∞) := by
  have hM : Measurable (fun q : E × ℝ =>
      besselTraceScaledHeat q.2 q.1 * gammaPDF p 1 q.2) :=
    (bessel_trace_scaled_heat_measurable.comp (measurable_snd.prodMk measurable_fst)).mul
      ((measurable_gammaPDFReal p 1).ennreal_ofReal.comp measurable_snd)
  exact hM.lintegral_prod_right'

set_option maxHeartbeats 600000 in
/-- The Gram kernel of the actual gamma-mixed potential is again a gamma
mixture, with the sum of the shape parameters. -/
theorem bessel_trace_kernel_gram (x z : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ y : E, besselTraceKernel a (y - x) * besselTraceKernel b (y - z)) =
      besselTraceKernel (a + b) (x - z) := by
  let V : Measure ℝ := volume
  let F (y : E) (q : ℝ × ℝ) :=
    (besselTraceScaledHeat q.1 (y - x) * gammaPDF a 1 q.1) *
      (besselTraceScaledHeat q.2 (y - z) * gammaPDF b 1 q.2)
  have hGammaM (p : ℝ) : Measurable (gammaPDF p 1) :=
    (measurable_gammaPDFReal p 1).ennreal_ofReal
  have hS (w : E) (h : ℝ × ℝ → ℝ) (hm : Measurable h) :
      Measurable (fun q : E × (ℝ × ℝ) => besselTraceScaledHeat (h q.2) (q.1 - w)) :=
    bessel_trace_scaled_heat_measurable.comp
      ((hm.comp measurable_snd).prodMk (measurable_fst.sub_const _))
  have hFm : Measurable (uncurry F) :=
    ((hS x Prod.fst measurable_fst).mul ((hGammaM a).comp measurable_snd.fst)).mul
      ((hS z Prod.snd measurable_snd).mul ((hGammaM b).comp measurable_snd.snd))
  have hN (y : E) (p : ℝ) : Measurable (fun t => besselTraceScaledHeat t y * gammaPDF p 1 t) :=
    (bessel_trace_scaled_heat_measurable.comp (measurable_id.prodMk measurable_const)).mul
      (hGammaM p)
  have hNo : ∀ᵐ t ∂V, t ≠ 0 := by simp [V, ae_iff]
  let H (q : ℝ × ℝ) := besselTraceScaledHeat (q.1 + q.2) (x - z) *
    gammaPDF a 1 q.1 * gammaPDF b 1 q.2
  have hHm : Measurable H :=
    ((bessel_trace_scaled_heat_measurable.comp
      ((measurable_fst.add measurable_snd).prodMk measurable_const)).mul
        ((hGammaM a).comp measurable_fst)).mul ((hGammaM b).comp measurable_snd)
  calc
    _ = ∫⁻ y : E, ∫⁻ q, F y q ∂V.prod V := by
      apply lintegral_congr fun y => ?_
      exact (lintegral_prod_mul (hN (y - x) a).aemeasurable (hN (y - z) b).aemeasurable).symm
    _ = ∫⁻ q, (∫⁻ y : E, F y q) ∂V.prod V := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ q, H q ∂V.prod V := by
      apply lintegral_congr_ae
      have hSep : MeasurableSet {q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ≠ 0} :=
        (measurableSet_singleton 0).compl.prod (measurableSet_singleton 0).compl
      have hq : ∀ᵐ q ∂V.prod V, q.1 ≠ 0 ∧ q.2 ≠ 0 :=
        (Measure.ae_prod_iff_ae_ae hSep).2 (hNo.mono fun t ht => hNo.mono fun s hs => ⟨ht, hs⟩)
      filter_upwards [hq] with q hq
      by_cases ht : 0 < q.1
      · by_cases hs : 0 < q.2
        · have hM : Measurable (fun y : E => besselTraceScaledHeat q.1 (y - x) *
              besselTraceScaledHeat q.2 (y - z)) :=
            (bessel_trace_scaled_heat_measurable.comp (measurable_const.prodMk (measurable_id.sub_const _))).mul
              (bessel_trace_scaled_heat_measurable.comp (measurable_const.prodMk (measurable_id.sub_const _)))
          calc
            _ = ∫⁻ y : E, (besselTraceScaledHeat q.1 (y - x) * besselTraceScaledHeat q.2 (y - z)) *
                (gammaPDF a 1 q.1 * gammaPDF b 1 q.2) := lintegral_congr fun y => by
                  dsimp only [F]
                  ac_rfl
            _ = _ := by rw [lintegral_mul_const _ hM, bessel_trace_scaled_heat_semigroup x z ht hs]
                        simp only [H, mul_assoc]
        · have hneg := lt_of_le_of_ne (le_of_not_gt hs) hq.2
          simp [F, H, gammaPDF_of_neg hneg]
      · have hneg := lt_of_le_of_ne (le_of_not_gt ht) hq.1
        simp [F, H, gammaPDF_of_neg hneg]
    _ = ∫⁻ t, ∫⁻ s, besselTraceScaledHeat (t + s) (x - z) * gammaPDF a 1 t * gammaPDF b 1 s :=
      lintegral_prod _ hHm.aemeasurable
    _ = _ := bessel_trace_gamma_time_mix ha hb _
      (bessel_trace_scaled_heat_measurable.comp (measurable_id.prodMk measurable_const))

end YauGap.Spectral
