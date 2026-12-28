module

public import YauGap.Sampling.VolumeKernelTransport
public import YauGap.Rayleigh

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The isometric inclusion of the actual hypersurface into the unit sphere. -/
def volumeTraceInclusion (hM : Hypersurface M) (x : M) : sphere (0 : E (n + 2)) 1 :=
  ⟨x.1, by simpa only [mem_sphere, dist_zero_right] using hM.2.2.1 x.1 x.2⟩

theorem measurable_volumeTraceInclusion (hM : Hypersurface M) :
    Measurable (volumeTraceInclusion hM) := measurable_subtypeVal.subtype_mk

/-- A measurable left inverse on the sphere. The default point is
used only outside the support of the trace measure. -/
noncomputable def volumeTraceProjection (x₀ : M) (x : sphere (0 : E (n + 2)) 1) : M := by
  classical
  exact ⟨if x.1 ∈ M then x.1 else x₀.1, by
    by_cases hx : x.1 ∈ M
    · simpa [hx]
    · simpa [hx] using x₀.2⟩

theorem measurable_volumeTraceProjection (hM : Hypersurface M) (x₀ : M) :
    Measurable (volumeTraceProjection x₀) := by
  classical
  have h_mem : MeasurableSet {x : sphere (0 : E (n + 2)) 1 | x.1 ∈ M} :=
    measurable_subtypeVal hM.1.measurableSet
  exact (Measurable.ite h_mem measurable_subtypeVal measurable_const).subtype_mk

theorem volumeTraceProjection_leftInverse (hM : Hypersurface M) (x₀ : M) :
    Function.LeftInverse (volumeTraceProjection x₀) (volumeTraceInclusion hM) := by
  classical
  intro x
  apply Subtype.ext
  change (if x.1 ∈ M then x.1 else x₀.1) = x.1
  exact if_pos x.2

/-- Kernel bounds for intrinsic starting points transfer to
almost-everywhere bounds for the propagated ambient trace. -/
theorem volumeTraceKernel_ae_ball_bound (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel M M) (μ : Measure M) (w : sphere (0 : E (n + 2)) 1) (r : ℝ) (C : ℝ≥0∞)
    (h : ∀ᵐ x ∂μ, κ x {y | dist y.1 w.1 < r} ≤ C) :
    ∀ᵐ x ∂μ.map (volumeTraceInclusion hM),
      volumeAmbientKernel κ (volumeTraceInclusion hM) (volumeTraceProjection x₀)
        (measurable_volumeTraceProjection hM x₀) x (ball w r) ≤ C := by
  let e := volumeTraceInclusion hM
  let g := volumeTraceProjection x₀
  let K := volumeAmbientKernel κ e g (measurable_volumeTraceProjection hM x₀)
  have he := measurable_volumeTraceInclusion hM
  change ∀ᵐ x ∂μ.map e, K x (ball w r) ≤ C
  rw [ae_map_iff he.aemeasurable
    (measurableSet_le (K.measurable_coe measurableSet_ball) measurable_const)]
  apply h.mono
  intro x hx
  change K (e x) (ball w r) ≤ C
  rw [volumeAmbientKernel_apply κ he (measurable_volumeTraceProjection hM x₀)
    (volumeTraceProjection_leftInverse hM x₀), Measure.map_apply he measurableSet_ball]
  exact hx

/-- The same transport works for the second moment around any ambient center. -/
theorem volumeTraceKernel_ae_chord_moment (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel M M) [IsSFiniteKernel κ] (μ : Measure M) (w : sphere (0 : E (n + 2)) 1) (D : ℝ)
    (h : ∀ᵐ x ∂μ, (∫⁻ v, ENNReal.ofReal (dist v.1 w.1 ^ 2) ∂κ x) ≤
      ENNReal.ofReal (dist x.1 w.1 ^ 2 + D)) :
    ∀ᵐ x ∂μ.map (volumeTraceInclusion hM),
      (∫⁻ v, ENNReal.ofReal (dist v w ^ 2) ∂volumeAmbientKernel κ
        (volumeTraceInclusion hM) (volumeTraceProjection x₀) (measurable_volumeTraceProjection hM x₀) x) ≤
          ENNReal.ofReal (dist x w ^ 2 + D) := by
  let e := volumeTraceInclusion hM
  let g := volumeTraceProjection x₀
  let K := volumeAmbientKernel κ e g (measurable_volumeTraceProjection hM x₀)
  have he := measurable_volumeTraceInclusion hM
  have h_test : Measurable (fun v : sphere (0 : E (n + 2)) 1 => ENNReal.ofReal (dist v w ^ 2)) :=
    ((measurable_id.dist measurable_const).pow_const _).ennreal_ofReal
  have h_bound : Measurable (fun x : sphere (0 : E (n + 2)) 1 => ENNReal.ofReal (dist x w ^ 2 + D)) :=
    (((measurable_id.dist measurable_const).pow_const _).add measurable_const).ennreal_ofReal
  change ∀ᵐ x ∂μ.map e, (∫⁻ v, ENNReal.ofReal (dist v w ^ 2) ∂K x) ≤ _
  rw [ae_map_iff he.aemeasurable (measurableSet_le (h_test.lintegral_kernel (κ := K)) h_bound)]
  apply h.mono
  intro x hx
  change (∫⁻ v, ENNReal.ofReal (dist v w ^ 2) ∂K (e x)) ≤ _
  rw [volumeAmbientKernel_apply κ he (measurable_volumeTraceProjection hM x₀)
    (volumeTraceProjection_leftInverse hM x₀), lintegral_map h_test he]
  exact hx

end YauGap.Sampling
