module

public import YauGap.Extension.SupportedTest
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import YauGap.Area.Integral
public import YauGap.Green.Localization
public import YauGap.RayleighHilbert

/-! # One-sided almost-everywhere representatives and smooth gluing -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology

namespace YauGap.Extension

open Regularity

variable {n : ℕ} {M O : Set (E (n+2))} {U V : Set (E n)} {X : E n → E (n+2)}
    {x : E n} {u : Lp ℝ 2 (surfaceMeasure M)}

/-- Only the open part of a chart on the chosen side is used to identify
the representative, even when the center itself is on the wall. -/
theorem ambient_on_side (hM : Hypersurface M) (hX : Patch M U X) (ho : IsOpen O)
    (hv : IsOpen V) (hvu : V ⊆ U) (hx : x ∈ V)
    {f : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hae : (fun z => u (X z)) =ᵐ[volume.restrict (V ∩ X ⁻¹' O)] f) :
    ∃ W : Set (E (n+2)), IsOpen W ∧ X x ∈ W ∧ ∃ F : E (n+2) → ℝ,
      ContDiff ℝ ∞ F ∧ (u : E (n+2) → ℝ) =ᵐ[(surfaceMeasure M).restrict (W ∩ O)] F := by
  obtain ⟨r,hr,hk⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hs : tsupport (fun y => b y * f y) ⊆ interior (closedBall x r) := by
    apply (tsupport_mul_subset_left (f := b) (g := f)).trans
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < r by change r/2 < r; linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  obtain ⟨F,hF,he,_⟩ := exists_chart_test hM hX (isCompact_closedBall x r)
    (hk.trans hvu) _ (b.contDiff.mul hf) hs
  have hi : ball x b.rIn ⊆ V := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by change r/4 ≤ r; linarith)).trans hk)
  obtain ⟨W,hw,hxw,hw'⟩ := exists_open_of_patch_ball hX b.rIn_pos (hi.trans hvu)
  let S := ball x b.rIn ∩ X ⁻¹' O
  have hsu : S ⊆ U := inter_subset_left.trans (hi.trans hvu)
  have hso : IsOpen S :=
    (hX.2.1.continuousOn.mono (hi.trans hvu)).isOpen_inter_preimage isOpen_ball ho
  have hsi : X '' S = M ∩ (W ∩ O) := by
    rw [← inter_assoc, ← hw']
    exact image_inter_preimage _ _ _
  have ha : ∀ᵐ z ∂volume.restrict S, u (X z) = F (X z) := by
    have hu := hae.filter_mono (ae_mono (Measure.restrict_mono_set volume (inter_subset_inter_left
      (X ⁻¹' O) hi)))
    filter_upwards [hu, ae_restrict_mem (μ := volume) hso.measurableSet] with y hy hym
    rw [hy, ← Function.comp_apply (f := F) (g := X), he (hsu hym)]
    change f y = b y * f y
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hym.1), one_mul]
  have hmeasure : (surfaceMeasure M).restrict (W ∩ O) = (Area.chartMeasure X S).map X := by
    rw [← Area.surfaceMeasure_chart hX hso.measurableSet hsu, surfaceMeasure,
      Measure.restrict_restrict (hw.inter ho).measurableSet,
      Measure.restrict_restrict_of_subset (Area.patch_image_subset hX hsu), hsi, inter_comm M]
  refine ⟨W, hw, hxw, F, hF, ?_⟩
  rw [hmeasure]
  exact (ae_map_iff (Area.aemeasurable_chart (Area.regular_of_patch hX) hso.measurableSet hsu)
    (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable hF.continuous.measurable)).2
      ((Area.chartMeasure_ac X S).ae_le ha)

def LocalRepresentative (u : Lp ℝ 2 (surfaceMeasure M)) (O : Set (E (n+2)))
    (y : E (n+2)) : Prop :=
  ∃ W : Set (E (n+2)), IsOpen W ∧ y ∈ W ∧ ∃ F : E (n+2) → ℝ,
    ContDiff ℝ ∞ F ∧ (u : E (n+2) → ℝ) =ᵐ[(surfaceMeasure M).restrict (W ∩ O)] F

theorem glue_on_side (hM : Hypersurface M) (ho : IsOpen O)
    (hloc : ∀ y ∈ M, LocalRepresentative u O y) :
    ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧ (u : E (n+2) → ℝ) =ᵐ[(surfaceMeasure M).restrict O] F := by
  let P := fun g : E (n+2) → ℝ => ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧
    ∀ᵐ y ∂surfaceMeasure M, y ∈ O → F y = g y * u y
  have h : P (fun _ => 1) := by
    refine Green.localize_test hM.1 P ?_ ?_ ?_ _ contDiff_const
    · intro g _ hd
      refine ⟨0,contDiff_const,?_⟩
      have hm : ∀ᵐ y ∂surfaceMeasure M, y ∈ M := ae_restrict_mem hM.1.measurableSet
      filter_upwards [hm] with y hy _
      simp only [Pi.zero_apply, image_eq_zero_of_notMem_tsupport (disjoint_left.mp hd hy), zero_mul]
    · rintro g h _ _ ⟨F,hF,hf⟩ ⟨G,hG,hg⟩
      refine ⟨_,hF.add hG,?_⟩
      filter_upwards [hf,hg] with y hy hz hym
      rw [hy hym,hz hym,add_mul]
    · intro x hx
      obtain ⟨W,hw,hxw,F,hF,hf⟩ := hloc x hx
      refine ⟨W,hw,hxw,fun g hg hs => ⟨_,hg.mul hF,?_⟩⟩
      filter_upwards [(ae_restrict_iff' (hw.inter ho).measurableSet).mp hf] with y hy hym
      by_cases hyt : y ∈ tsupport g
      · rw [hy ⟨hs hyt,hym⟩]
      · simp only [image_eq_zero_of_notMem_tsupport hyt,zero_mul]
  obtain ⟨F,hF,hf⟩ := h
  refine ⟨F,hF,(ae_restrict_iff' ho.measurableSet).mpr ?_⟩
  filter_upwards [hf] with y hy hym
  simpa only [one_mul] using (hy hym).symm

end YauGap.Extension
