module

public import YauGap.Sampling.VolumeMinimalGrowth
public import YauGap.Sampling.VolumeTraceKernel

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The intrinsic version of the same scaled hypersurface area. -/
noncomputable def volumeIntrinsicTraceMeasure (M : Set (E (n + 2))) (c : ℝ≥0∞) : Measure M :=
  (c • surfaceMeasure M).comap Subtype.val

theorem map_volumeIntrinsicTraceMeasure_val (hM : Hypersurface M) (c : ℝ≥0∞) :
    (volumeIntrinsicTraceMeasure M c).map Subtype.val = c • surfaceMeasure M := by
  have h_emb : MeasurableEmbedding (Subtype.val : M → E (n + 2)) :=
    MeasurableEmbedding.subtypeVal hM.1.measurableSet
  rw [volumeIntrinsicTraceMeasure, h_emb.map_comap, Subtype.range_coe]
  unfold surfaceMeasure
  rw [Measure.restrict_smul, Measure.restrict_restrict hM.1.measurableSet, inter_self]

theorem map_volumeIntrinsicTraceMeasure_inclusion (hM : Hypersurface M) (c : ℝ≥0∞) :
    (volumeIntrinsicTraceMeasure M c).map (volumeTraceInclusion hM) = volumeSphereTraceMeasure M c := by
  let S := sphere (0 : E (n + 2)) 1
  have h_emb : MeasurableEmbedding (Subtype.val : S → E (n + 2)) :=
    MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  calc
    _ = ((volumeIntrinsicTraceMeasure M c).map (volumeTraceInclusion hM) |>.map Subtype.val).comap Subtype.val :=
      (h_emb.comap_map _).symm
    _ = _ := by
      rw [Measure.map_map h_emb.measurable (measurable_volumeTraceInclusion hM)]
      change ((volumeIntrinsicTraceMeasure M c).map Subtype.val).comap Subtype.val = _
      rw [map_volumeIntrinsicTraceMeasure_val hM c]
      rfl

theorem volumeIntrinsicTraceMeasure_isFinite (hM : Hypersurface M) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (volumeIntrinsicTraceMeasure M c) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  refine ⟨?_⟩
  calc
    _ = (volumeIntrinsicTraceMeasure M c) (Subtype.val ⁻¹' univ) := by rw [preimage_univ]
    _ = c * surfaceMeasure M univ := by
      rw [← Measure.map_apply measurable_subtypeVal MeasurableSet.univ, map_volumeIntrinsicTraceMeasure_val hM c]
      rfl
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

/-- The trace integral on the sphere agrees with the one on ambient
induced area for any extension of the trace. -/
theorem integral_volumeSphereTrace_of_ambient (hM : Hypersurface M) (c : ℝ≥0∞)
    (z : sphere (0 : E (n + 2)) 1 → ℝ) (hz : Measurable z)
    (f : E (n + 2) → ℝ) (hf : Measurable f)
    (h_eq : ∀ x : M, z (volumeTraceInclusion hM x) = f x.1) :
    (∫ x, z x ∂volumeSphereTraceMeasure M c) = ∫ x, f x ∂(c • surfaceMeasure M) := by
  rw [← map_volumeIntrinsicTraceMeasure_inclusion hM c, ← map_volumeIntrinsicTraceMeasure_val hM c,
    integral_map (measurable_volumeTraceInclusion hM).aemeasurable hz.aestronglyMeasurable,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ h_eq)

end YauGap.Sampling
