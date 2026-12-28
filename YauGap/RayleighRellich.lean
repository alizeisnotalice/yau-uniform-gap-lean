module

public import YauGap.Poincare.Ball
public import YauGap.Poincare.Variance
public import YauGap.RayleighLocalPoincare

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))} {U : Set (E n)} {X : E n → E (n + 2)}

private theorem volume_restrict_closedBall_eq_ball (v : E n) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E n)).restrict (Metric.closedBall v r) =
      volume.restrict (Metric.ball v r) := by
  apply Measure.restrict_congr_set
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume v hr.ne'
  · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]

private theorem restrict_surfaceMeasure_self (M : Set (E (n + 2))) :
    (surfaceMeasure M).restrict M = surfaceMeasure M :=
  Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)

private theorem rellich_prod_domination {F : Type*} [MeasurableSpace F]
    {μ ν : Measure F} [IsFiniteMeasure ν] {a : ℝ≥0∞} (ha : a ≠ ⊤) (hle : μ ≤ a • ν) :
    μ.prod μ ≤ a ^ 2 • ν.prod ν := by
  let : IsFiniteMeasure (a • ν) := ν.smul_finite ha
  calc
    _ ≤ (a • ν).prod (a • ν) := Measure.prod_mono hle hle
    _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]

set_option maxHeartbeats 700000 in
private theorem rellich_chart_pair_le (hM : Hypersurface M)
    {B : Set (E n)} {S : Set (E (n + 2))} {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    [IsFiniteMeasure ((volume : Measure (E n)).restrict B)]
    (hXae : AEMeasurable X ((volume : Measure (E n)).restrict B))
    (hle : (surfaceMeasure M).restrict S ≤ a • Measure.map X ((volume : Measure (E n)).restrict B))
    (hge : Measure.map X ((volume : Measure (E n)).restrict B) ≤ b • (surfaceMeasure M).restrict S)
    {f : E (n + 2) → ℝ} (hf : Continuous f) :
    (∫ y in S, ∫ z in S, (f y - f z) ^ 2 ∂surfaceMeasure M ∂surfaceMeasure M) ≤
      a.toReal ^ 2 * ∫ y in B, ∫ z in B, (f (X y) - f (X z)) ^ 2 ∂volume ∂volume := by
  let σ := surfaceMeasure M
  let μ := σ.restrict S
  let β := (volume : Measure (E n)).restrict B
  let ν := Measure.map X β
  let K (p : E (n + 2) × E (n + 2)) := (f p.1 - f p.2) ^ 2
  let : IsFiniteMeasure σ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hK : Continuous K := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2
  have hσ : Integrable K (σ.prod σ) := by
    have hi := hK.continuousOn.integrableOn_compact (μ := σ.prod σ) (hM.1.prod hM.1)
    change Integrable K ((σ.prod σ).restrict (M ×ˢ M)) at hi
    rwa [← Measure.prod_restrict, restrict_surfaceMeasure_self] at hi
  have hμ : Integrable K (μ.prod μ) :=
    hσ.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hν : Integrable K (ν.prod ν) :=
    (hμ.smul_measure (by rw [pow_two]; exact ENNReal.mul_ne_top hb hb)).mono_measure
      (rellich_prod_domination hb hge)
  have hrel := integral_mono_measure (rellich_prod_domination ha hle)
    (Eventually.of_forall fun p => sq_nonneg _)
    (hν.smul_measure (by rw [pow_two]; exact ENNReal.mul_ne_top ha ha))
  rw [integral_smul_measure, ENNReal.toReal_pow, smul_eq_mul] at hrel
  have hmap : ν.prod ν = Measure.map (Prod.map X X) (β.prod β) :=
    Measure.map_prod_map_of_aemeasurable β β hXae hXae
  have hXX : AEMeasurable (Prod.map X X) (β.prod β) := hXae.prodMap hXae
  have hνmap : Integrable K (Measure.map (Prod.map X X) (β.prod β)) := hmap ▸ hν
  have hpair :
      (∫ p, K p ∂ν.prod ν) = ∫ y in B, ∫ z in B, (f (X y) - f (X z)) ^ 2 ∂volume ∂volume := by
    rw [hmap, integral_map hXX hνmap.aestronglyMeasurable]
    exact integral_prod (K ∘ Prod.map X X) (hνmap.comp_aemeasurable hXX)
  rw [hpair] at hrel
  exact (le_of_eq (integral_prod K hμ).symm).trans hrel

set_option maxHeartbeats 600000 in
private theorem rellich_chart_energy_le (hM : Hypersurface M) (hpatch : Patch M U X)
    {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) {B : Set (E n)} {S : Set (E (n + 2))}
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hXae : AEMeasurable X ((volume : Measure (E n)).restrict B))
    (hge : Measure.map X ((volume : Measure (E n)).restrict B) ≤ b • (surfaceMeasure M).restrict S)
    {L : ℝ} (hbound : ∀ u ∈ B, ‖fderiv ℝ X u‖ ≤ L)
    (hint : Integrable (fun u => ‖fderiv ℝ (f ∘ X) u‖ ^ 2) ((volume : Measure (E n)).restrict B)) :
    (∫ u in B, ‖fderiv ℝ (f ∘ X) u‖ ^ 2 ∂volume) ≤
      L ^ 2 * b.toReal * ∫ y in S, ‖surfaceGradient M f y‖ ^ 2 ∂surfaceMeasure M := by
  let σ := surfaceMeasure M
  let μ := σ.restrict S
  let β := (volume : Measure (E n)).restrict B
  let ν := Measure.map X β
  let H (y : E (n + 2)) := ‖surfaceGradient M f y‖ ^ 2
  have hσ : Integrable H σ := integrable_surfaceGradient_sq hM hf
  have hμ : Integrable H μ := hσ.mono_measure Measure.restrict_le_self
  have hν : Integrable H ν := (hμ.smul_measure hb).mono_measure hge
  have hcomp : Integrable (H ∘ X) β := hν.comp_aemeasurable hXae
  have hdiffsq : ∀ᵐ u ∂β, ‖fderiv ℝ (f ∘ X) u‖ ^ 2 ≤ L ^ 2 * H (X u) := by
    filter_upwards [ae_restrict_mem hB] with u hu
    have h := norm_chart_fderiv_le hpatch (hBU hu) (hf.differentiable_one (X u))
    have hn : ‖fderiv ℝ (f ∘ X) u‖ ≤ L * ‖surfaceGradient M f (X u)‖ :=
      h.trans (mul_le_mul_of_nonneg_right (hbound u hu) (norm_nonneg _))
    simpa only [mul_pow, H] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hνmono := integral_mono_measure hge
    (Eventually.of_forall fun y => sq_nonneg ‖surfaceGradient M f y‖) (hμ.smul_measure hb)
  rw [integral_smul_measure, smul_eq_mul] at hνmono
  calc
    _ ≤ ∫ u, L ^ 2 * H (X u) ∂β := integral_mono_ae hint (hcomp.const_mul _) hdiffsq
    _ = L ^ 2 * (∫ y, H y ∂ν) := by
      rw [integral_const_mul]
      congr 1
      exact (integral_map hXae hν.aestronglyMeasurable).symm
    _ ≤ L ^ 2 * (b.toReal * ∫ y, H y ∂μ) := mul_le_mul_of_nonneg_left hνmono (sq_nonneg _)
    _ = _ := by rw [mul_assoc]

set_option maxHeartbeats 1200000 in
/-- One smaller chart ball admits a common oscillation coefficient for all its closed subballs.
The energy on the right is over the image of the same subball. -/
theorem exists_chart_subball_pair_le (hM : Hypersurface M) (hpatch : Patch M U X)
    {u : E n} (hu : u ∈ U) :
    ∃ R > 0, Metric.closedBall u R ⊆ U ∧ ∃ C > 0,
      ∀ {v : E n} {r : ℝ}, 0 < r → Metric.closedBall v r ⊆ Metric.closedBall u R →
        let S := X '' Metric.closedBall v r
        IsCompact S ∧ 0 < (surfaceMeasure M).real S ∧
          ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
            (∫ y in S, ∫ z in S, (f y - f z) ^ 2 ∂surfaceMeasure M ∂surfaceMeasure M) ≤
              C * r ^ 2 * (surfaceMeasure M).real S *
                ∫ y in S, ‖surfaceGradient M f y‖ ^ 2 ∂surfaceMeasure M := by
  let σ := surfaceMeasure M
  let : IsFiniteMeasure σ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨s, hs, hSU, A, D, hcompare⟩ := exists_chart_area_comparison hM.1.measurableSet hpatch hu
  let R := s / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact_in : Metric.closedBall u R ⊆ Metric.ball u s :=
    Metric.closedBall_subset_ball (by dsimp [R]; linarith)
  have hcompact_U : Metric.closedBall u R ⊆ U := hcompact_in.trans hSU
  let a : ℝ≥0∞ := (A : ℝ≥0∞) ^ n
  let b : ℝ≥0∞ := (D : ℝ≥0∞) ^ n
  have ha : a ≠ ⊤ := by dsimp [a]; rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top
  have hb : b ≠ ⊤ := by dsimp [b]; rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top
  have hDX := hpatch.2.1.continuousOn_fderiv_of_isOpen hpatch.1 (by simp)
  obtain ⟨q, _, hqmax⟩ := (isCompact_closedBall u R).exists_isMaxOn
    ⟨u, Metric.mem_closedBall_self hR.le⟩ (hDX.norm.mono hcompact_U)
  let L := ‖fderiv ℝ X q‖
  let k : ℝ := 4 * (2 : ℝ) ^ n
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let C := a.toReal ^ 2 * k * L ^ 2 * b.toReal ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨R, hR, hcompact_U, 1 + C, by linarith, ?_⟩
  intro v r hr hvr
  let B := Metric.closedBall v r
  let S := X '' B
  let β := (volume : Measure (E n)).restrict B
  let μ := σ.restrict S
  let ν := Measure.map X β
  have hBs : B ⊆ Metric.ball u s := hvr.trans hcompact_in
  have hBU : B ⊆ U := hvr.trans hcompact_U
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hXcont : ContinuousOn X B := hpatch.2.1.continuousOn.mono hBU
  have hXae : AEMeasurable X β := hXcont.aemeasurable hB
  have hc : μ ≤ a • ν ∧ ν ≤ b • μ :=
    chart_measure_comparison hB hXcont (fun _ hsub => hcompare _ (hsub.trans hBs))
  let : IsFiniteMeasure β :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_closedBall.measure_lt_top.ne
  have hβeq : β = volume.restrict (Metric.ball v r) := volume_restrict_closedBall_eq_ball v hr
  have hvolEq : (volume : Measure (E n)).real (Metric.ball v r) = volume.real B := by
    rw [← measureReal_restrict_apply_univ, ← hβeq, measureReal_restrict_apply_univ]
  have hvolB : 0 < (volume : Measure (E n)).real B :=
    ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume ⟨v, Metric.mem_ball_self hr⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne' Metric.isBounded_closedBall.measure_lt_top.ne
  have hvolLe : (volume : Measure (E n)).real B ≤ b.toReal * σ.real S := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hb (measure_ne_top σ S))
      ((hcompare B hBs).2)
    simpa only [measureReal_def, ENNReal.toReal_mul] using hh
  have hSpos : 0 < σ.real S := by
    by_contra! h
    exact hvolB.not_ge (hvolLe.trans (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg h))
  refine ⟨(isCompact_closedBall v r).image_of_continuousOn hXcont, hSpos, ?_⟩
  intro f hf
  have hbound (w : E n) (hw : w ∈ B) : ‖fderiv ℝ X w‖ ≤ L := hqmax (hvr hw)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hpull : ContDiffOn ℝ 1 (f ∘ X) U := hf1.comp_contDiffOn (hpatch.2.1.of_le (by simp))
  have hgrad : ContinuousOn (fun w => ‖fderiv ℝ (f ∘ X) w‖ ^ 2) U :=
    (hpull.continuousOn_fderiv_of_isOpen hpatch.1 le_rfl).norm.pow 2
  have hint : Integrable (fun w => ‖fderiv ℝ (f ∘ X) w‖ ^ 2) β :=
    (hgrad.mono hBU).integrableOn_compact (isCompact_closedBall v r)
  let Eₛ := ∫ y in S, ‖surfaceGradient M f y‖ ^ 2 ∂σ
  have hEₛ : 0 ≤ Eₛ := integral_nonneg fun _ => sq_nonneg _
  have hEuclideanB :
      (∫ y, ∫ z, (f (X y) - f (X z)) ^ 2 ∂β ∂β) ≤
        k * r ^ 2 * (volume : Measure (E n)).real B *
          ∫ w, ‖fderiv ℝ (f ∘ X) w‖ ^ 2 ∂β := by
    rw [hβeq, ← hvolEq]
    exact Poincare.ball_oscillation_le hr hpatch.1 hBU (f ∘ X) hpull
  calc
    _ ≤ a.toReal ^ 2 * ∫ y, ∫ z, (f (X y) - f (X z)) ^ 2 ∂β ∂β :=
      rellich_chart_pair_le hM ha hb hXae hc.1 hc.2 hf.continuous
    _ ≤ a.toReal ^ 2 * (k * r ^ 2 * volume.real B * ∫ w, ‖fderiv ℝ (f ∘ X) w‖ ^ 2 ∂β) :=
      mul_le_mul_of_nonneg_left hEuclideanB (sq_nonneg _)
    _ ≤ a.toReal ^ 2 * (k * r ^ 2 * volume.real B * (L ^ 2 * b.toReal * Eₛ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact rellich_chart_energy_le hM hpatch hf1 hb hB hBU hXae hc.2 hbound hint
    _ ≤ a.toReal ^ 2 * (k * r ^ 2 * (b.toReal * σ.real S) * (L ^ 2 * b.toReal * Eₛ)) := by
      gcongr
    _ = C * r ^ 2 * σ.real S * Eₛ := by dsimp only [C]; ring
    _ ≤ (1 + C) * r ^ 2 * σ.real S * Eₛ := by gcongr; linarith

private theorem rellich_integrable_surface_of_continuous (hM : Hypersurface M)
    {f : E (n + 2) → ℝ} (hf : Continuous f) : Integrable f (surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h := hf.continuousOn.integrableOn_compact (μ := surfaceMeasure M) hM.1
  change Integrable f ((surfaceMeasure M).restrict M) at h
  rwa [restrict_surfaceMeasure_self] at h

/-- Uniform local variance bound on the images of all closed subballs in a fixed smaller chart. -/
theorem exists_chart_subball_variance_le (hM : Hypersurface M) (hpatch : Patch M U X)
    {u : E n} (hu : u ∈ U) :
    ∃ R > 0, Metric.closedBall u R ⊆ U ∧ ∃ C > 0,
      ∀ {v : E n} {r : ℝ}, 0 < r → Metric.closedBall v r ⊆ Metric.closedBall u R →
        let S := X '' Metric.closedBall v r
        IsCompact S ∧ 0 < (surfaceMeasure M).real S ∧
          ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
            Poincare.errorSq (surfaceMeasure M) S f (Poincare.center (surfaceMeasure M) S f) ≤
              C * r ^ 2 * ∫ y in S, ‖surfaceGradient M f y‖ ^ 2 ∂surfaceMeasure M := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨R, hR, hRU, C, hC, hpair⟩ := exists_chart_subball_pair_le hM hpatch hu
  refine ⟨R, hR, hRU, C, hC, ?_⟩
  intro v r hr hvr
  obtain ⟨hcompact, hpos, hle⟩ := hpair hr hvr
  refine ⟨hcompact, hpos, ?_⟩
  intro f hf
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hvariance := Poincare.mass_mul_variance_le
    (rellich_integrable_surface_of_continuous hM hf.continuous)
    (rellich_integrable_surface_of_continuous hM (hf.continuous.pow 2)) hpos
  have hh := hvariance.trans (hle f hf)
  simpa only [mul_comm ((surfaceMeasure M).real (X '' Metric.closedBall v r)),
    mul_assoc, mul_left_comm] using hh

/-- In a regular chart the image of a closed ball of positive radius is equal almost everywhere
to an ambient open neighborhood for the restricted surface measure. -/
theorem exists_open_ae_eq_of_patch_closedBall (hM : MeasurableSet M) (hpatch : Patch M U X)
    {v : E n} {r : ℝ} (hr : 0 < r) (hballU : Metric.closedBall v r ⊆ U) :
    ∃ O : Set (E (n + 2)), IsOpen O ∧ X v ∈ O ∧
      X '' Metric.closedBall v r =ᵐ[surfaceMeasure M] O := by
  obtain ⟨O, hO, hvO, hImg⟩ := exists_open_of_patch_ball hpatch hr
    (Metric.ball_subset_closedBall.trans hballU)
  let σ := surfaceMeasure M
  obtain ⟨K, hLip⟩ := (hpatch.2.1.mono hballU).exists_lipschitzOnWith (by simp)
    (convex_closedBall v r) (isCompact_closedBall v r)
  have hSphere0 : σ (X '' Metric.sphere v r) = 0 := by
    apply le_antisymm _ bot_le
    calc
      σ (X '' Metric.sphere v r) ≤ μHE[n] (X '' Metric.sphere v r) :=
        Measure.restrict_apply_le _ _
      _ ≤ (K : ℝ≥0∞) ^ n * volume (Metric.sphere v r) := by
        simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
          hausdorffArea_image_le (hLip.mono Metric.sphere_subset_closedBall) n
      _ = 0 := by rw [Measure.addHaar_sphere_of_ne_zero volume v hr.ne', mul_zero]
  have hdiff : (X '' Metric.closedBall v r) \ (X '' Metric.ball v r) ⊆ X '' Metric.sphere v r := by
    rintro _ ⟨⟨w, hw, rfl⟩, hn⟩
    refine ⟨w, ?_, rfl⟩
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨hw, fun hw' => hn ⟨w, hw', rfl⟩⟩
  have hBalls : X '' Metric.closedBall v r =ᵐ[σ] X '' Metric.ball v r := by
    apply ae_eq_set.mpr
    refine ⟨measure_mono_null hdiff hSphere0, ?_⟩
    rw [sdiff_eq_empty.mpr (image_mono Metric.ball_subset_closedBall), measure_empty]
  have hOae : M ∩ O =ᵐ[σ] O := by
    have hμ : ∀ᵐ y ∂σ, y ∈ M := ae_restrict_mem hM
    filter_upwards [hμ] with y hy
    change (y ∈ M ∧ y ∈ O) ↔ y ∈ O
    simp only [hy, true_and]
  rw [hImg] at hBalls
  exact ⟨O, hO, hvO, hBalls.trans hOae⟩

end YauGap
