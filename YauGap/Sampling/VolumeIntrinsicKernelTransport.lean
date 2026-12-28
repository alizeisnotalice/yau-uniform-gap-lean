module

public import YauGap.Sampling.VolumeCanonicalTraceMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The measurable retraction onto a nonempty closed trace. -/
noncomputable def volumeAmbientTraceProjection (x₀ : M) (x : E (n + 2)) : M := by
  classical
  exact ⟨if x ∈ M then x else x₀.1, by split_ifs with hx; exact hx; exact x₀.2⟩

theorem measurable_volumeAmbientTraceProjection (hM : Hypersurface M) (x₀ : M) :
    Measurable (volumeAmbientTraceProjection x₀) := by
  classical
  exact (Measurable.ite hM.1.measurableSet measurable_id measurable_const).subtype_mk

theorem val_volumeAmbientTraceProjection (x₀ : M) {x : E (n + 2)} (hx : x ∈ M) :
    (volumeAmbientTraceProjection x₀ x).1 = x := by
  classical
  change (if x ∈ M then x else x₀.1) = x
  exact if_pos hx

noncomputable def volumeIntrinsicKernel (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2))) : Kernel M M :=
  (κ.map (volumeAmbientTraceProjection x₀)).comap Subtype.val measurable_subtypeVal

instance isMarkovKernel_volumeIntrinsicKernel (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2))) [IsMarkovKernel κ] :
    IsMarkovKernel (volumeIntrinsicKernel hM x₀ κ) := by
  let : IsMarkovKernel (κ.map (volumeAmbientTraceProjection x₀)) :=
    Kernel.IsMarkovKernel.map κ (measurable_volumeAmbientTraceProjection hM x₀)
  unfold volumeIntrinsicKernel
  infer_instance

theorem ae_volumeIntrinsicTrace_of_surfaceMeasure (hM : Hypersurface M) (c : ℝ≥0∞)
    {p : E (n + 2) → Prop} (hp : ∀ᵐ x ∂surfaceMeasure M, p x) :
    ∀ᵐ x : M ∂volumeIntrinsicTraceMeasure M c, p x.1 := by
  have h : ∀ᵐ x ∂(volumeIntrinsicTraceMeasure M c).map Subtype.val, p x := by
    rw [map_volumeIntrinsicTraceMeasure_val hM c]
    exact Measure.ae_smul_measure hp c
  exact ae_of_ae_map measurable_subtypeVal.aemeasurable h

/-- A stationary ambient kernel stays on the closed trace for almost
every starting point. Its intrinsic version then has the same ambient law. -/
theorem ae_map_volumeIntrinsicKernel_val (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2)))
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M) (c : ℝ≥0∞) :
    ∀ᵐ x : M ∂volumeIntrinsicTraceMeasure M c,
      (volumeIntrinsicKernel hM x₀ κ x).map Subtype.val = κ x.1 := by
  have h_on : ∀ᵐ y ∂(κ ∘ₘ surfaceMeasure M), y ∈ M := by
    rw [h_stat]
    exact ae_restrict_mem hM.1.measurableSet
  have h_nested := ae_volumeIntrinsicTrace_of_surfaceMeasure hM c (Measure.ae_ae_of_ae_comp h_on)
  filter_upwards [h_nested] with x hx
  rw [volumeIntrinsicKernel, Kernel.comap_apply,
    Kernel.map_apply _ (measurable_volumeAmbientTraceProjection hM x₀),
    Measure.map_map measurable_subtypeVal (measurable_volumeAmbientTraceProjection hM x₀)]
  calc
    _ = (κ x.1).map id := Measure.map_congr (hx.mono (fun y hy => val_volumeAmbientTraceProjection x₀ hy))
    _ = _ := Measure.map_id

theorem volumeIntrinsicKernel_stationary (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2)))
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M) (c : ℝ≥0∞) :
    volumeIntrinsicKernel hM x₀ κ ∘ₘ volumeIntrinsicTraceMeasure M c =
      volumeIntrinsicTraceMeasure M c := by
  let μ := volumeIntrinsicTraceMeasure M c
  let K := volumeIntrinsicKernel hM x₀ κ
  have he : MeasurableEmbedding (Subtype.val : M → E (n + 2)) :=
    MeasurableEmbedding.subtypeVal hM.1.measurableSet
  apply he.map_injective
  change (K ∘ₘ μ).map Subtype.val = μ.map Subtype.val
  rw [Measure.map_comp μ K he.measurable]
  calc
    K.map Subtype.val ∘ₘ μ = κ ∘ₘ μ.map Subtype.val := by
      ext A hA
      rw [Measure.bind_apply hA (K.map Subtype.val).aemeasurable,
        Measure.bind_apply hA κ.aemeasurable, lintegral_map (κ.measurable_coe hA) he.measurable]
      apply lintegral_congr_ae
      filter_upwards [ae_map_volumeIntrinsicKernel_val hM x₀ κ h_stat c] with x hx
      rw [Kernel.map_apply _ he.measurable, hx]
    _ = μ.map Subtype.val := by
      rw [map_volumeIntrinsicTraceMeasure_val hM c, Measure.comp_smul, h_stat]

end YauGap.Sampling
