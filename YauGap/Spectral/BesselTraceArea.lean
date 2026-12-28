module

public import YauGap.Sampling.VolumeMinimalGrowth
public import YauGap.Intrinsic.NormalizeCutoff
public import YauGap.Spectral.BesselTraceInterpolation

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal SchwartzMap

namespace YauGap.Spectral

open Sampling Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual normalized area as a measure on the spherical subtype. -/
noncomputable def besselTraceAreaProbability (M : Set (E (n+2))) :
    Measure (BesselTraceSphere (E (n+2))) :=
  volumeSphereTraceMeasure M (ENNReal.ofReal (area M)⁻¹)

theorem bessel_trace_map_area_probability (hM : Hypersurface M) :
    (besselTraceAreaProbability M).map Subtype.val = areaProbability M :=
  map_volumeSphereTraceMeasure hM _

theorem bessel_trace_area_probability_mass (hM : Hypersurface M) :
    besselTraceAreaProbability M univ = 1 := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hm : ENNReal.ofReal (area M) = surfaceMeasure M univ :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  calc
    _ = (besselTraceAreaProbability M).map Subtype.val univ := by rw [Measure.map_apply
      measurable_subtypeVal MeasurableSet.univ, preimage_univ]
    _ = ENNReal.ofReal (area M)⁻¹ * surfaceMeasure M univ := by
      rw [bessel_trace_map_area_probability hM]
      rfl
    _ = 1 := by
      rw [← hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr (area_pos hM).le),
        inv_mul_cancel₀ (area_pos hM).ne', ENNReal.ofReal_one]

/-- The true area probability obeys the dimension-only growth
condition used by the uniform trace theorem. -/
theorem bessel_trace_area_probability_growth (hM : Hypersurface M)
    (x : BesselTraceSphere (E (n+2))) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    besselTraceAreaProbability M (ball x r) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)/4) * r^n) := by
  let η := besselTraceAreaProbability M
  let c := ENNReal.ofReal (area M)⁻¹
  let μ := c • surfaceMeasure M
  have hMap : η.map Subtype.val = μ := bessel_trace_map_area_probability hM
  let : IsFiniteMeasure η := volumeSphereTraceMeasure_isFinite hM ENNReal.ofReal_ne_top
  have hUniv : μ.real univ = 1 := by
    rw [← hMap, measureReal_def, Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
      preimage_univ, bessel_trace_area_probability_mass hM, ENNReal.toReal_one]
  have hEq : η.real (ball x r) = μ.real (ball (x : E (n+2)) r) := by
    rw [← hMap, measureReal_def, measureReal_def,
      Measure.map_apply measurable_subtypeVal measurableSet_ball]
    rfl
  have hx : ‖(x : E (n+2))‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using x.property
  have hBound := volumeMinimal_open_ball_upper_growth hM (x : E (n+2)) hx c
    ENNReal.ofReal_ne_top hr hr₁
  change μ.real (ball (x : E (n+2)) r) ≤ _ at hBound
  rw [hUniv, mul_one, ← hEq] at hBound
  calc
    _ = ENNReal.ofReal (η.real (ball x r)) := (ENNReal.ofReal_toReal (measure_ne_top η _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hBound

/-- Uniform trace for the actual area probabilities of all compact
minimal hypersurfaces of the fixed dimension. The chart representatives
and trace constant remain independent of the hypersurface. -/
theorem bessel_trace_minimal_area_smooth (hn : 0 < n) {β : ℝ}
    (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ (s : Finset (BesselTraceSphere (E (n+2)))) (C : ℝ≥0∞), C ≠ ⊤ ∧
      ∀ (a : E (n+2) → ℝ), ContDiff ℝ ∞ a →
        ∃ g : ∀ j : s, 𝓢(((ℝ ∙ (j.val : E (n+2)))ᗮ : Submodule ℝ (E (n+2))), ℂ),
          (∀ (j : s) (z : BesselTraceDisk j.val),
            besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
              a (besselTraceAtlasMap j.val z : E (n+2)) = (g j (↑z)).re) ∧
          ∀ {M : Set (E (n+2))}, Hypersurface M →
            (∫⁻ x, ENNReal.ofReal (‖a x‖^2) ∂areaProbability M) ≤
              C * ∑ j, besselTraceSchwartzEnergy β (g j) := by
  have hDim : Module.finrank ℝ (E (n+2)) = (n+1)+1 := by simp [E, Nat.add_assoc]
  obtain ⟨s, C, hC, _, hTrace⟩ := bessel_trace_uniform_smooth (E := E (n+2)) n hn hDim hβ₀ hβ₁
  let K := Real.exp ((n : ℝ)/4)
  refine ⟨s, C * ENNReal.ofReal K, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, fun a ha => ?_⟩
  obtain ⟨g, hg, hga⟩ := hTrace a ha
  refine ⟨g, hg, fun hM => ?_⟩
  have hm : Measurable (fun x : E (n+2) => ENNReal.ofReal (‖a x‖^2)) := by
    exact (ha.continuous.norm.pow (2 : ℕ)).measurable.ennreal_ofReal
  rw [← bessel_trace_map_area_probability hM, lintegral_map hm measurable_subtypeVal]
  exact hga (besselTraceAreaProbability _) K (Real.exp_nonneg _)
    (fun x r hr h₁ => bessel_trace_area_probability_growth hM x hr h₁)

end YauGap.Spectral
