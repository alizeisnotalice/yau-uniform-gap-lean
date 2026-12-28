module

public import YauGap.Rayleigh

@[expose] public noncomputable section

open scoped ContDiff ENNReal MeasureTheory NNReal Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))} {U : Set (E n)} {X : E n → E (n + 2)}

/-- A Lipschitz map distorts normalized Hausdorff area by at most the dimensional power
of its Lipschitz constant. -/
theorem hausdorffArea_image_le {D F : Type*} [EMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : ℝ≥0} {f : D → F} {S : Set D} (hf : LipschitzOnWith K f S) (d : ℕ) :
    μHE[d] (f '' S) ≤ (K : ℝ≥0∞) ^ d * μHE[d] S := by
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  simp only [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ _ * ((K : ℝ≥0∞) ^ d * μH[d] S) := mul_le_mul_right h _
    _ = _ := by ac_rfl

private theorem image_eq_of_leftInverseOn {A : Set (E n)} {Y : E (n + 2) → E n}
    (h : ∀ v ∈ A, Y (X v) = v) : Y '' (X '' A) = A := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rwa [h v hv]
  · intro v hv
    exact ⟨X v, ⟨v, hv, rfl⟩, h v hv⟩

/-- Near each regular chart point, induced surface area and the chart Lebesgue measure
bound each other on every subset of a sufficiently small chart ball. -/
theorem exists_chart_area_comparison (hM : MeasurableSet M) (hpatch : Patch M U X)
    {u : E n} (hu : u ∈ U) :
    ∃ r > 0, Metric.ball u r ⊆ U ∧ ∃ C D : ℝ≥0,
      ∀ A : Set (E n), A ⊆ Metric.ball u r →
        surfaceMeasure M (X '' A) ≤ (C : ℝ≥0∞) ^ n * volume A ∧
        volume A ≤ (D : ℝ≥0∞) ^ n * surfaceMeasure M (X '' A) := by
  obtain ⟨hU, hX, hImm, _, V, _, himage⟩ := hpatch
  have hXs : ContDiffAt ℝ ∞ X u := hX.contDiffAt (hU.mem_nhds hu)
  obtain ⟨Y, hYs, hleft⟩ := Geometry.exists_smoothLocalLeftInverse hXs (hImm u hu)
  have hX1 : ContDiffAt ℝ 1 X u := hXs.of_le (by simp)
  have hY1 : ContDiffAt ℝ 1 Y (X u) := hYs.of_le (by simp)
  obtain ⟨C, S, hS, hXLip⟩ := hX1.exists_lipschitzOnWith
  obtain ⟨D, T, hT, hYLip⟩ := hY1.exists_lipschitzOnWith
  have hnear : ∀ᶠ v in 𝓝 u, v ∈ U ∧ v ∈ S ∧ X v ∈ T ∧ Y (X v) = v := by
    filter_upwards [hU.mem_nhds hu, hS, hXs.continuousAt.eventually_mem hT, hleft]
      with v hv hvs hvt hl
    exact ⟨hv, hvs, hvt, hl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hballU : Metric.ball u r ⊆ U := fun _ hv => (hball hv).1
  refine ⟨r, hr, hballU, C, D, fun A hA => ?_⟩
  have himageM : X '' A ⊆ M := by
    rintro _ ⟨v, hv, rfl⟩
    have h : X v ∈ X '' U := ⟨v, hballU (hA hv), rfl⟩
    rw [himage] at h
    exact h.1
  have hXA : X '' A ⊆ T := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hball (hA hv)).2.2.1
  have hYX : Y '' (X '' A) = A := image_eq_of_leftInverseOn
    (fun _ hv => (hball (hA hv)).2.2.2)
  rw [surfaceMeasure, Measure.restrict_apply' hM, inter_eq_left.mpr himageM]
  constructor
  · simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      hausdorffArea_image_le (hXLip.mono (fun _ hv => (hball (hA hv)).2.1)) n
  · have hh := hausdorffArea_image_le (hYLip.mono hXA) n
    rwa [hYX, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hh

/-- Setwise area comparison transfers to domination of restricted and pushed-forward measures. -/
theorem chart_measure_comparison {B : Set (E n)} (hB : MeasurableSet B)
    (hX : ContinuousOn X B) {C D : ℝ≥0}
    (hle : ∀ A : Set (E n), A ⊆ B →
      surfaceMeasure M (X '' A) ≤ (C : ℝ≥0∞) ^ n * volume A ∧
      volume A ≤ (D : ℝ≥0∞) ^ n * surfaceMeasure M (X '' A)) :
    let μ := (surfaceMeasure M).restrict (X '' B)
    let ν := Measure.map X ((volume : Measure (E n)).restrict B)
    μ ≤ ((C : ℝ≥0∞) ^ n) • ν ∧ ν ≤ ((D : ℝ≥0∞) ^ n) • μ := by
  let μ := (surfaceMeasure M).restrict (X '' B)
  let ν := Measure.map X ((volume : Measure (E n)).restrict B)
  change μ ≤ ((C : ℝ≥0∞) ^ n) • ν ∧ ν ≤ ((D : ℝ≥0∞) ^ n) • μ
  have hXae : AEMeasurable X ((volume : Measure (E n)).restrict B) :=
    hX.aemeasurable hB
  have hμ (S : Set (E (n + 2))) (hS : MeasurableSet S) :
      μ S = surfaceMeasure M (X '' (X ⁻¹' S ∩ B)) := by
    dsimp only [μ]
    rw [Measure.restrict_apply hS]
    congr 1
    ext y
    constructor
    · rintro ⟨hyS, v, hv, rfl⟩
      exact ⟨v, ⟨hyS, hv⟩, rfl⟩
    · rintro ⟨v, ⟨hvS, hvB⟩, rfl⟩
      exact ⟨hvS, v, hvB, rfl⟩
  have hν (S : Set (E (n + 2))) (hS : MeasurableSet S) : ν S = volume (X ⁻¹' S ∩ B) := by
    dsimp only [ν]
    rw [Measure.map_apply_of_aemeasurable hXae hS,
      Measure.restrict_apply₀ (hXae.nullMeasurableSet_preimage hS)]
  constructor
  · apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply, smul_eq_mul, hμ S hS, hν S hS]
    exact (hle _ inter_subset_right).1
  · apply Measure.le_iff.mpr
    intro S hS
    rw [smul_apply, smul_eq_mul, hμ S hS, hν S hS]
    exact (hle _ inter_subset_right).2

/-- A chart ball is relatively open in the surface. An ambient open set can be chosen
whose intersection with the surface is exactly the chart ball image. -/
theorem exists_open_of_patch_ball (hpatch : Patch M U X) {u : E n} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball u r ⊆ U) :
    ∃ O, IsOpen O ∧ X u ∈ O ∧ X '' Metric.ball u r = M ∩ O := by
  obtain ⟨_, _, _, hEmb, V, hV, hImg⟩ := hpatch
  have hsub : IsOpen ((Subtype.val : U → E n) ⁻¹' Metric.ball u r) :=
    Metric.isOpen_ball.preimage continuous_subtypeVal
  obtain ⟨W, hW, hWeq⟩ := hEmb.isInducing.isOpen_iff.mp hsub
  have hchar (v : E n) (hv : v ∈ U) :
      X v ∈ W ↔ v ∈ Metric.ball u r :=
    Iff.of_eq (congrArg (fun S : Set U => (⟨v, hv⟩ : U) ∈ S) hWeq)
  have huBall : u ∈ Metric.ball u r := Metric.mem_ball_self hr
  have huV : X u ∈ V := by
    have huImg : X u ∈ X '' U := ⟨u, hball huBall, rfl⟩
    rw [hImg] at huImg
    exact huImg.2
  refine ⟨W ∩ V, hW.inter hV, ⟨(hchar _ (hball huBall)).mpr huBall, huV⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h : X v ∈ X '' U := ⟨v, hball hv, rfl⟩
    rw [hImg] at h
    exact ⟨h.1, (hchar _ (hball hv)).mpr hv, h.2⟩
  · rintro ⟨hxM, hxW, hxV⟩
    have hx : x ∈ X '' U := hImg.symm ▸ (show x ∈ M ∩ V from ⟨hxM, hxV⟩)
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, (hchar v hv).mp hxW, rfl⟩

/-- On a sufficiently small chart ball the pushed-forward Lebesgue measure and induced
surface area are mutually dominated by finite multiples. -/
theorem exists_chart_measure_comparison (hM : MeasurableSet M) (hpatch : Patch M U X)
    {u : E n} (hu : u ∈ U) :
    ∃ r > 0, Metric.ball u r ⊆ U ∧ ∃ C D : ℝ≥0,
      let μ := (surfaceMeasure M).restrict (X '' Metric.ball u r)
      let ν := Measure.map X ((volume : Measure (E n)).restrict (Metric.ball u r))
      μ ≤ ((C : ℝ≥0∞) ^ n) • ν ∧ ν ≤ ((D : ℝ≥0∞) ^ n) • μ := by
  obtain ⟨r, hr, hballU, C, D, hle⟩ := exists_chart_area_comparison hM hpatch hu
  exact ⟨r, hr, hballU, C, D, chart_measure_comparison Metric.isOpen_ball.measurableSet
    (hpatch.2.1.continuousOn.mono hballU) hle⟩

end YauGap
