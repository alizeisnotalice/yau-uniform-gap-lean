module

public import YauGap.Area.Integral
public import YauGap.Green.Inverse
public import YauGap.Green.Localization
public import YauGap.RayleighHilbert

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Regularity

variable {n : ℕ} {M : Set (E (n + 2))} {U V : Set (E n)} {X : E n → E (n + 2)}

/-- Transfer a local smooth representative in Euclidean coordinates to an ambient
representative on a neighborhood of the same surface point. -/
theorem exists_local_ambient_smooth_ae (u : Lp ℝ 2 (surfaceMeasure M)) (h : Patch M U X)
    (hV : IsOpen V) (hVU : V ⊆ U) {x : E n} (hx : x ∈ V)
    {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hae : (fun z => u (X z)) =ᵐ[volume.restrict V] f) :
    ∃ O : Set (E (n + 2)), IsOpen O ∧ X x ∈ O ∧ ∃ F : E (n + 2) → ℝ,
      ContDiffOn ℝ ∞ F O ∧ (u : E (n + 2) → ℝ) =ᵐ[(surfaceMeasure M).restrict O] F := by
  classical
  obtain ⟨Y, hY, hleft⟩ := Green.smooth_inverse_near h (hVU hx)
  obtain ⟨T, hT, hTo, hxT⟩ := _root_.mem_nhds_iff.mp hY
  have hX := h.2.1.continuousOn.continuousAt (h.1.mem_nhds (hVU hx))
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ V ∧ Y (X z) = z ∧ X z ∈ T := by
    filter_upwards [hV.mem_nhds hx, hleft, hX.tendsto.eventually (hTo.mem_nhds hxT)]
      with z hz hl ht
    exact ⟨hz, hl, ht⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let S := ball x r
  have hSV : S ⊆ V := fun _ hz => (hsub hz).1
  have hSU : S ⊆ U := hSV.trans hVU
  obtain ⟨W, hW, hxW, himage⟩ := exists_open_of_patch_ball h hr hSU
  let O := W ∩ T
  have hO : IsOpen O := hW.inter hTo
  have hST : X '' S ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2.2
  have hImg : X '' S = O ∩ M := by
    rw [show O = W ∩ T from rfl]
    apply Set.Subset.antisymm
    · intro z hz
      have hz' := himage.subset hz
      exact ⟨⟨hz'.2, hST hz⟩, hz'.1⟩
    · rintro z ⟨⟨hzW, _⟩, hzM⟩
      exact himage.symm.subset ⟨hzM, hzW⟩
  have hfY : ContDiffOn ℝ ∞ (f ∘ Y) T := fun z hz =>
    (hf.contDiffAt.comp z (hT hz).2).contDiffWithinAt
  let F := T.piecewise (f ∘ Y) 0
  have hFmeas : Measurable F :=
    hfY.continuousOn.measurable_piecewise continuousOn_const hTo.measurableSet
  have hFS : (fun z => F (X z)) =ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_ball] with z hz
    change T.piecewise (f ∘ Y) 0 (X z) = f z
    rw [piecewise_eq_of_mem T _ _ (hsub hz).2.2, Function.comp_apply, (hsub hz).2.1]
  have huS : (fun z => u (X z)) =ᵐ[volume.restrict S] f :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hSV)).ae_eq hae
  have huChart : ∀ᵐ z ∂Area.chartMeasure X S, u (X z) = F (X z) :=
    (Area.chartMeasure_ac X S).ae_eq (huS.trans hFS.symm)
  have hreg := Area.regular_of_patch h
  have huMap : (u : E (n + 2) → ℝ) =ᵐ[(Area.chartMeasure X S).map X] F :=
    (ae_map_iff (Area.aemeasurable_chart hreg measurableSet_ball hSU)
      (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable hFmeas)).2 huChart
  have hMeasure : (surfaceMeasure M).restrict O = (Area.chartMeasure X S).map X := by
    rw [← Area.surfaceMeasure_chart h measurableSet_ball hSU, surfaceMeasure,
      Measure.restrict_restrict hO.measurableSet,
      Measure.restrict_restrict_of_subset (Area.patch_image_subset h hSU), hImg]
  refine ⟨O, hO, ⟨hxW, hxT⟩, F, ?_, ?_⟩
  · exact (hfY.mono inter_subset_right).congr fun z hz => piecewise_eq_of_mem T _ _ hz.2
  · rw [hMeasure]
    exact huMap

/-- Local smooth representatives of the coordinate pullbacks glue to an ambient smooth
representative of the original surface `L²` class. -/
theorem exists_surfaceL2_eq_of_chartwise_smooth_ae (hM : Hypersurface M)
    (u : Lp ℝ 2 (surfaceMeasure M))
    (hreg : ∀ U X, Patch M U X → ∀ x ∈ U, ∃ V : Set (E n),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧
        (fun z => u (X z)) =ᵐ[volume.restrict V] f) :
    ∃ F : E (n + 2) → ℝ, ∃ hF : ContDiff ℝ ∞ F, surfaceL2 hM F hF.continuous = u := by
  let P := fun g : E (n + 2) → ℝ => ∃ F : E (n + 2) → ℝ,
    ContDiff ℝ ∞ F ∧ F =ᵐ[surfaceMeasure M] fun y => g y * u y
  have hP : P (fun _ => 1) := by
    refine Green.localize_test hM.1 P ?_ ?_ ?_ _ contDiff_const
    · intro g _ hd
      refine ⟨fun _ => 0, contDiff_const, ?_⟩
      have hae : ∀ᵐ y ∂surfaceMeasure M, y ∈ M :=
        ae_restrict_mem hM.1.isClosed.measurableSet
      filter_upwards [hae] with y hy
      simp only [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hd hy), zero_mul]
    · rintro g h _ _ ⟨F, hF, hFe⟩ ⟨G, hG, hGe⟩
      refine ⟨fun y => F y + G y, hF.add hG, ?_⟩
      filter_upwards [hFe, hGe] with y hy hz
      rw [hy, hz, add_mul]
    · intro x hx
      obtain ⟨U, X, h, z, hz, rfl⟩ := hM.2.2.2.1 x hx
      obtain ⟨V, hV, hzV, hVU, f, hf, hfe⟩ := hreg U X h z hz
      obtain ⟨O, hO, hzO, F, hF, hFe⟩ := exists_local_ambient_smooth_ae u h hV hVU hzV hf hfe
      refine ⟨O, hO, hzO, ?_⟩
      intro g hg hgs
      refine ⟨fun y => g y * F y,
        Green.contDiff_mul_of_tsupport hg (fun _ hy => hF.contDiffAt (hO.mem_nhds (hgs hy))), ?_⟩
      have hae := (ae_restrict_iff' hO.measurableSet).mp hFe
      filter_upwards [hae] with y hy
      by_cases hmem : y ∈ tsupport g
      · rw [← hy (hgs hmem)]
      · simp only [image_eq_zero_of_notMem_tsupport hmem, zero_mul]
  obtain ⟨F, hF, hFe⟩ := hP
  have hEq : F =ᵐ[surfaceMeasure M] (u : E (n + 2) → ℝ) := by
    simpa only [one_mul] using hFe
  exact ⟨F, hF, Lp.ext ((surfaceL2_ae hM F hF.continuous).trans hEq)⟩

end YauGap.Regularity
