module

public import YauGap.Spectral.SelectedBandBridge

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Normalization
open YauGap.Frequency YauGap.Intrinsic YauGap.Sampling YauGap.Separation

namespace YauGap.Spectral

variable {n:ℕ} {M:Set (E (n+2))}

/-- Positive value band is a subset of the two-sided absolute-value
band, with no boundary atoms discarded. -/
theorem actual_positive_band_le_abs (hM:Hypersurface M) {κ:ℝ}
    (F:SmoothPhysicalTrace n) {c C:ℝ} (hc:0<c) :
    let μ := ENNReal.ofReal κ • surfaceMeasure M
    (∫ q in {q|F.value q∈Icc c C}, ‖surfaceGradient M F.value q‖^2 ∂μ)≤
      ∫ q in {q|c≤ |F.value q| ∧ |F.value q|≤C}, ‖surfaceGradient M F.value q‖^2 ∂μ := by
  let μ := ENNReal.ofReal κ • surfaceMeasure M
  have hI : Integrable (fun q=>‖surfaceGradient M F.value q‖^2) μ :=
    (integrable_surfaceGradient_sq hM (F.smooth.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  refine setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun q=>sq_nonneg _) (Eventually.of_forall fun q h=>?_)
  change F.value q∈Icc c C at h
  change c≤ |F.value q| ∧ |F.value q|≤C
  rw [abs_of_nonneg (hc.le.trans h.1)]
  exact h

variable {S:ℕ→Set (E (n+2))} {hS:∀i,Hypersurface (S i)}

/-- The positive intrinsic bands of the exact selected filter. -/
theorem selectedFilter_intrinsic_positive_band_bound (P:SelectedPhysicalData S hS) (hn:0<n)
    (p a b:ℕ) {c C:ℝ} (hc:0<c) (hC:c≤C) :
    ∃ W:ℝ,0≤W ∧ ∀i,
      let F := physicalFilter (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)
      (∫ q in {q|F.value q∈Icc c C}, ‖surfaceGradient (S (P.k i)) F.value q‖^2
        ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (S (P.k i))))≤W := by
  obtain ⟨W,hW,hB⟩ := selectedFilter_intrinsic_band_bound P hn p a b hc hC
  exact ⟨W,hW,fun i=>(actual_positive_band_le_abs (hS (P.k i)) _ hc).trans (hB i)⟩

/-- Actual f gradient on both printed positive bands needed by the
center selection and positive region estimates, simultaneously on
the same physical sequence Q and its actual scaled area. -/
theorem selectedF_intrinsic_bands (P:SelectedPhysicalData S hS) (hn:0<n) :
    let Q := P.filtered hn
    ∃ W:ℝ,0≤W ∧ ∀i,
      (∫ q in {q|Q.f i q∈Icc (1/24:ℝ) (1/16:ℝ)},‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤W ∧
      (∫ q in {q|Q.f i q∈Icc (1/4:ℝ) 4},‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤W := by
  obtain ⟨W₁,hW₁,hB₁⟩ := selectedFilter_intrinsic_positive_band_bound P hn (n+8) (n+8) (n+8)
    (c:=(1/24:ℝ)) (C:=(1/16:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨W₂,hW₂,hB₂⟩ := selectedFilter_intrinsic_positive_band_bound P hn (n+8) (n+8) (n+8)
    (c:=(1/4:ℝ)) (C:=4) (by norm_num) (by norm_num)
  exact ⟨max W₁ W₂,hW₁.trans (le_max_left _ _),fun i=>⟨(hB₁ i).trans (le_max_left _ _),(hB₂ i).trans (le_max_right _ _)⟩⟩

theorem selectedJ_intrinsic_band (P:SelectedPhysicalData S hS) (hn:0<n)
    {c C:ℝ} (hc:0<c) (hC:c≤C) :
    let Q := P.filtered hn
    ∃ W:ℝ,0≤W ∧ ∀i,
      (∫ q in {q|c≤ |Q.a i q| ∧ |Q.a i q|≤C}, ‖surfaceGradient (Q.M i) (Q.a i) q‖^2∂Q.area i)≤W :=
  selectedFilter_intrinsic_band_bound P hn (n+8) (n+9) (n+7) hc hC

theorem selectedXF_intrinsic_band (P:SelectedPhysicalData S hS) (hn:0<n)
    {c C:ℝ} (hc:0<c) (hC:c≤C) :
    let Q := P.filtered hn
    ∃ W:ℝ,0≤W ∧ ∀i,
      let XF := filterXF (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i)
      (∫ q in {q|c≤ |XF.value q| ∧ |XF.value q|≤C},‖surfaceGradient (Q.M i) XF.value q‖^2∂Q.area i)≤W :=
  selectedFilter_intrinsic_band_bound P hn (n+8) (n+7) (n+9) hc hC

/-- True normalized bulk positive band for V, with actual charge XF
from the adjacent normal graph on the very same selected Q. -/
theorem selectedV_bulk_band_bound (P:SelectedPhysicalData S hS) (hn:0<n) :
    let Q := P.filtered hn
    ∃ W:ℝ,0≤W ∧ ∀i,
      (Q.σ i)*(∫ q in {q|(Q.B i).value q.val∈Icc (1/4:ℝ) 4},
        ‖glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.B i).chambers) q.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))≤W := by
  let Q := P.filtered hn
  let F i := filterF (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i)
  let XF i := filterXF (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i)
  obtain ⟨W₁,hW₁,hFtail⟩ := selectedFilter_tail P hn (n+8) (n+8) (n+8) (1/8) (by norm_num)
  obtain ⟨W₂,hW₂,hXFtail⟩ := selectedFilter_tail P hn (n+8) (n+7) (n+9) 1 (by norm_num)
  let B := max W₁ W₂
  have hB : 0≤B := hW₁.le.trans (le_max_left _ _)
  obtain ⟨K,hK,hBand⟩ := exists_actual_bulk_band_bound hB
  refine ⟨K,hK,fun i=>?_⟩
  have hp := (filtered_adjacent_pairs (hS (P.k i)) hn (P.hκ i) (P.hσ i) (P.u i)).2.2.1
  have ht₁ := (actual_closed_tail_to_open (hS (P.k i)) (κ:=P.κ i) (F i) (1/8)).trans
    ((hFtail i).trans (le_max_left W₁ W₂))
  have ht₂ := (actual_closed_tail_to_open (hS (P.k i)) (κ:=P.κ i) (XF i) 1).trans
    ((hXFtail i).trans (le_max_right W₁ W₂))
  exact hBand (Q.hM i) (Q.hc i) (Q.hf i) (XF i).smooth (Q.B i) (Q.hκ i) (Q.hσ i) hp ht₁ ht₂

/-- Parallel true normalized bulk positive band for w, carrying the
actual adjacent charge f, not a separately selected extension. -/
theorem selectedW_bulk_band_bound (P:SelectedPhysicalData S hS) (hn:0<n) :
    let Q := P.filtered hn
    ∃ W:ℝ,0≤W ∧ ∀i,
      (Q.σ i)*(∫ q in {q|(Q.A i).value q.val∈Icc (1/4:ℝ) 4},
        ‖glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers) q.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))≤W := by
  let Q := P.filtered hn
  let J i := filterJ (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i)
  let F i := filterF (hS (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.u i)
  obtain ⟨W₁,hW₁,hJtail⟩ := selectedFilter_tail P hn (n+8) (n+9) (n+7) (1/8) (by norm_num)
  obtain ⟨W₂,hW₂,hFtail⟩ := selectedFilter_tail P hn (n+8) (n+8) (n+8) 1 (by norm_num)
  let B := max W₁ W₂
  have hB : 0≤B := hW₁.le.trans (le_max_left _ _)
  obtain ⟨K,hK,hBand⟩ := exists_actual_bulk_band_bound hB
  refine ⟨K,hK,fun i=>?_⟩
  have ht₁ := (actual_closed_tail_to_open (hS (P.k i)) (κ:=P.κ i) (J i) (1/8)).trans
    ((hJtail i).trans (le_max_left W₁ W₂))
  have ht₂ := (actual_closed_tail_to_open (hS (P.k i)) (κ:=P.κ i) (F i) 1).trans
    ((hFtail i).trans (le_max_right W₁ W₂))
  exact hBand (Q.hM i) (Q.hc i) (Q.ha i) (Q.hf i) (Q.A i) (Q.hκ i) (Q.hσ i) (Q.pair i) ht₁ ht₂

end YauGap.Spectral
