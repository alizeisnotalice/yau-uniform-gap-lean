module

public import YauGap.Spectral.BesselTraceAngular
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace YauGap.Spectral

variable {S : Type*} [MeasurableSpace S]

theorem bessel_trace_density_le_of_le_one (μ : Measure S) (q : S → ℝ) (h : ∀ x, q x ≤ 1) :
    μ.withDensity (fun x => ENNReal.ofReal (q x)) ≤ μ := by
  calc
    _ ≤ μ.withDensity (fun _ => 1) := withDensity_mono (ae_of_all _ fun x =>
      (ENNReal.ofReal_le_ofReal (h x)).trans_eq ENNReal.ofReal_one)
    _ = μ := withDensity_one

theorem bessel_trace_integral_map_density (μ : Measure S) (r q : S → ℝ)
    (hr : Measurable r) (hq : Measurable q) (w : ℝ → ℝ) (hw : Measurable w) :
    (∫ t, w t ∂(μ.withDensity (fun x => ENNReal.ofReal (q x))).map r) =
      ∫ x, max (q x) 0 * w (r x) ∂μ := by
  rw [integral_map hr.aemeasurable hw.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Construct the exact positive and signed radial measures from
measurable bounded tensor and divergence density components. The
variation control is preserved under the genuine angular pushforward. -/
noncomputable def besselTraceRadialFromDensities
    (η ξ : Measure (BesselTraceSphere E)) [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (n : ℕ) (x : BesselTraceSphere E)
    (q d : BesselTraceSphere E → ℝ)
    (hq : Measurable q) (hd : Measurable d) (hQ : ∀ y, 0 ≤ q y ∧ q y ≤ 1)
    (hD : ∀ y, |d y| ≤ 1)
    (hTest : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Ioo 0 (Real.pi / 2) →
      (n : ℝ) * (∫ y, Real.cos (besselTraceAngularRadius x y) *
          normalChainRadialCutoff b (besselTraceAngularRadius x y) ∂η) -
        (∫ y, q y * (Real.sin (besselTraceAngularRadius x y) *
            b (besselTraceAngularRadius x y)) ∂η) =
          -(∫ y, d y * (Real.sin (besselTraceAngularRadius x y) *
            normalChainRadialCutoff b (besselTraceAngularRadius x y)) ∂ξ)) :
    BesselTraceRadialDistribution η ξ n x := by
  let r := besselTraceAngularRadius x
  let ηq := η.withDensity (fun y => ENNReal.ofReal (q y))
  let ξp := ξ.withDensity (fun y => ENNReal.ofReal (d y))
  let ξm := ξ.withDensity (fun y => ENNReal.ofReal (-d y))
  have hr : Measurable r := (bessel_trace_angular_radius_continuous x).measurable
  have hle : ηq ≤ η := bessel_trace_density_le_of_le_one η q (fun y => (hQ y).2)
  have hp : ξp ≤ ξ := bessel_trace_density_le_of_le_one ξ d (fun y => (abs_le.mp (hD y)).2)
  have hm : ξm ≤ ξ := bessel_trace_density_le_of_le_one ξ (fun y => -d y)
    (fun y => (neg_le_abs _).trans (hD y))
  let : IsFiniteMeasure ξp := isFiniteMeasure_of_le _ hp
  let : IsFiniteMeasure ξm := isFiniteMeasure_of_le _ hm
  let M := (ξp.map r).toSignedMeasure - (ξm.map r).toSignedMeasure
  refine ⟨ηq.map r, Measure.map_mono hle hr, M, ?_, ?_⟩
  · have hSum : ξp + ξm ≤ ξ := by
      dsimp only [ξp, ξm]
      have hMeas : Measurable (fun y : BesselTraceSphere E => ENNReal.ofReal (-d y)) :=
        hd.neg.ennreal_ofReal
      rw [← withDensity_add_right _ hMeas]
      conv_rhs => rw [← withDensity_one (μ := ξ)]
      apply withDensity_mono
      refine ae_of_all _ fun y => ?_
      change ENNReal.ofReal (d y) + ENNReal.ofReal (-d y) ≤ 1
      by_cases h : 0 ≤ d y
      · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), add_zero,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_le.mp (hD y)).2
      · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), zero_add,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hD y))
    have hVar := VectorMeasure.variation_sub_le
      (μ := (ξp.map r).toSignedMeasure) (ν := (ξm.map r).toSignedMeasure)
    have hMap : ξp.map r + ξm.map r = (ξp + ξm).map r := (Measure.map_add _ _ hr).symm
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure, hMap] at hVar
    exact hVar.trans (Measure.map_mono hSum hr)
  · intro b hb hs
    let w (t : ℝ) := Real.sin t * normalChainRadialCutoff b t
    let h (t : ℝ) := Real.sin t * b t
    let v (t : ℝ) := Real.cos t * normalChainRadialCutoff b t
    have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
    have hw : Continuous w := Real.continuous_sin.mul hCut
    have hh : Measurable h := (Real.continuous_sin.mul hb.continuous).measurable
    have hv : Measurable v := (Real.continuous_cos.mul hCut).measurable
    obtain ⟨B, hB⟩ := (isCompact_Icc.image (continuous_abs.comp hw)).bddAbove
    have hBound (y : BesselTraceSphere E) : |w (r y)| ≤ B := by
      have hR : r y ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      exact hB ⟨r y, hR, rfl⟩
    have hInt (μ : Measure (BesselTraceSphere E)) [IsFiniteMeasure μ] :
        Integrable w (μ.map r) := by
      rw [integrable_map_measure hw.aestronglyMeasurable hr.aemeasurable]
      exact (integrable_const B).mono' (hw.measurable.comp hr).aestronglyMeasurable
        (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, Function.comp_def] using hBound y)
    have hV : (∫ t, v t ∂besselTraceRadialPush η x) = ∫ y, v (r y) ∂η :=
      integral_map hr.aemeasurable hv.aestronglyMeasurable
    have hH : (∫ t, h t ∂ηq.map r) = ∫ y, q y * h (r y) ∂η := by
      rw [bessel_trace_integral_map_density η r q hr hq h hh]
      exact integral_congr_ae (ae_of_all _ fun y => by
        change max (q y) 0 * h (r y) = q y * h (r y)
        rw [max_eq_left (hQ y).1])
    have hIP : (ξp.map r).toSignedMeasure.Integrable w := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hInt ξp
    have hIM : (ξm.map r).toSignedMeasure.Integrable w := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hInt ξm
    have hW : (∫ᵛ t, w t ∂•M) = ∫ y, d y * w (r y) ∂ξ := by
      let Bmul := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
      have hFlip : Bmul.flip = Bmul := by ext; simp [Bmul, smul_eq_mul]
      change (∫ᵛ t, w t ∂[Bmul; (ξp.map r).toSignedMeasure - (ξm.map r).toSignedMeasure]) = _
      rw [← hFlip, VectorMeasure.integral_sub_vectorMeasure hIP hIM]
      simp only [Bmul, VectorMeasure.integral_toSignedMeasure]
      rw [bessel_trace_integral_map_density ξ r d hr hd w hw.measurable,
        bessel_trace_integral_map_density ξ r (fun y => -d y) hr hd.neg w hw.measurable]
      have hBound' (y : BesselTraceSphere E) : ‖max (d y) 0 * w (r y)‖ ≤ B ∧
          ‖max (-d y) 0 * w (r y)‖ ≤ B := by
        constructor <;> rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        · exact (mul_le_mul_of_nonneg_right (max_le (abs_le.mp (hD y)).2 zero_le_one)
            (abs_nonneg _)).trans (by simpa only [one_mul] using hBound y)
        · exact (mul_le_mul_of_nonneg_right (max_le ((neg_le_abs _).trans (hD y)) zero_le_one)
            (abs_nonneg _)).trans (by simpa only [one_mul] using hBound y)
      have hPI : Integrable (fun y => max (d y) 0 * w (r y)) ξ :=
        (integrable_const B).mono' ((hd.max measurable_const).mul (hw.measurable.comp hr)).aestronglyMeasurable
          (ae_of_all _ fun y => (hBound' y).1)
      have hMI : Integrable (fun y => max (-d y) 0 * w (r y)) ξ :=
        (integrable_const B).mono' ((hd.neg.max measurable_const).mul (hw.measurable.comp hr)).aestronglyMeasurable
          (ae_of_all _ fun y => (hBound' y).2)
      rw [← integral_sub hPI hMI]
      exact integral_congr_ae (ae_of_all _ fun y => by
        change max (d y) 0 * w (r y) - max (-d y) 0 * w (r y) = d y * w (r y)
        by_cases h : 0 ≤ d y
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, sub_zero]
        · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
          ring)
    change (n : ℝ) * (∫ t, v t ∂besselTraceRadialPush η x) - (∫ t, h t ∂ηq.map r) =
      -(∫ᵛ t, w t ∂•M)
    rw [hV, hH, hW]
    exact hTest b hb hs

end YauGap.Spectral
