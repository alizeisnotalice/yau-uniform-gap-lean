module

public import YauGap.Limit.CoordinateTrace
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Concavity from nonpositive distributional second derivatives -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Function Filter Metric ContinuousLinearMap
open scoped Convolution ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem convolution_second_direction {f κ : E → ℝ}
    (hf : LocallyIntegrable f μ) (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (z v : E) :
    iteratedFDeriv ℝ 2 (f ⋆[lsmul ℝ ℝ, μ] κ) z ![v, v] =
      ∫ x, f x * iteratedFDeriv ℝ 2 κ (z - x) ![v, v] ∂μ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g (y : E) := fderiv ℝ κ y v
  let F : E → ℝ := f ⋆[L, μ] κ
  have hκ₁ : ContDiff ℝ 1 (fderiv ℝ κ) := hκ.fderiv_right (by simp)
  have hg : ContDiff ℝ 1 g := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hκ₁
  have hgc : HasCompactSupport g :=
    (hκc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ v))
  have hF : ContDiff ℝ ∞ F := hκc.contDiff_convolution_right L hf hκ
  have hF₁ : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hdir {q : E → E →L[ℝ] ℝ} {y : E} (hq : DifferentiableAt ℝ q y) :
      fderiv ℝ (fun t => q t v) y v = fderiv ℝ q y v v := by
    rw [fderiv_clm_apply hq (differentiableAt_const v)]
    simp
  have h₁ : (fun y => fderiv ℝ F y v) = f ⋆[L, μ] g := by
    funext y
    have h := (hκc.hasFDerivAt_convolution_right L hf (hκ.of_le (by simp)) y).fderiv
    change (fderiv ℝ (f ⋆[L, μ] κ) y) v = _
    rw [h, convolution_precompR_apply L hf (hκc.fderiv ℝ) hκ₁.continuous]
  have h₂ : fderiv ℝ (f ⋆[L, μ] g) z v = (f ⋆[L, μ] fun y => fderiv ℝ g y v) z := by
    rw [(hgc.hasFDerivAt_convolution_right L hf hg z).fderiv,
      convolution_precompR_apply L hf (hgc.fderiv ℝ) (hg.continuous_fderiv (by simp))]
  change iteratedFDeriv ℝ 2 F z ![v, v] = _
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ F) z v v = _
  rw [← hdir (hF₁.differentiable (by simp) z), h₁, h₂]
  simp only [L, convolution_lsmul, smul_eq_mul, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  funext y
  rw [show fderiv ℝ g (z - y) v = fderiv ℝ (fderiv ℝ κ) (z - y) v v from
    hdir (hκ₁.differentiable (by simp) (z - y))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem reflected_second_direction {κ : E → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (z x v : E) :
    iteratedFDeriv ℝ 2 (fun y => κ (z - y)) x ![v, v] =
      iteratedFDeriv ℝ 2 κ (z - x) ![v, v] := by
  let N : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  let F (y : E) := κ (z + y)
  have hF : ContDiff ℝ ∞ F := hκ.comp (contDiff_const.add contDiff_id)
  have heq : (fun y => κ (z - y)) = F ∘ N := by
    funext y
    simp [F, N, sub_eq_add_neg]
  rw [heq, N.iteratedFDeriv_comp_right hF x (by simp)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, F, iteratedFDeriv_comp_add_left,
    iteratedFDeriv_two_apply, N, sub_eq_add_neg]

private theorem reflected_bump_support (β : ContDiffBump (0 : E)) (z : E) :
    tsupport (fun x => β.normed μ (z - x)) ⊆ closedBall z β.rOut := by
  have hcont : Continuous (fun x : E => z - x) := continuous_const.sub continuous_id
  apply (hcont.closure_preimage_subset (support (β.normed μ))).trans
  rw [show closure (support (β.normed μ)) = closedBall (0 : E) β.rOut from
    β.tsupport_normed_eq]
  intro x hx
  simpa only [mem_preimage, mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using hx

/-- A continuous function on an open convex set is concave if every constant
direction has nonpositive second distributional derivative. Localize to a
compact neighborhood of each segment, convolve with normalized smooth
bumps, and then pass the one-dimensional concavity inequality to the limit. -/
theorem concaveOn_of_distribution_second_nonpos {D : Set E} (hD : IsOpen D) (hc : Convex ℝ D)
    {w : E → ℝ} (hw : ContinuousOn w D)
    (hDist : ∀ (v : E) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
        (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂μ) ≤ 0) :
    ConcaveOn ℝ D w := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  let S := segment ℝ x y
  have hSc : IsCompact S := by
    rw [show S = AffineMap.lineMap x y '' Icc (0 : ℝ) 1 from segment_eq_image_lineMap ℝ x y]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hSD : S ⊆ D := hc.segment_subset hx hy
  obtain ⟨δ, hδ, hTD⟩ := hSc.exists_cthickening_subset_open hD hSD
  let T := cthickening δ S
  let u := T.indicator w
  have hTi : IsCompact T := hSc.cthickening
  have hui : Integrable u μ :=
    ((hw.mono hTD).integrableOn_compact hTi).integrable_indicator hTi.measurableSet
  have hu0 {z : E} (hz : z ∈ S) : u z = w z :=
    indicator_of_mem (self_subset_cthickening S hz) _
  have huC {z : E} (hz : z ∈ S) : ContinuousAt u z := by
    apply (hw.continuousAt (hD.mem_nhds (hSD hz))).congr
    have hT : T ∈ 𝓝 z :=
      mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hδ S hz))
        (thickening_subset_cthickening δ S)
    filter_upwards [hT] with p hp using (indicator_of_mem hp w).symm
  obtain ⟨ρ, _, hρ, hρ0⟩ := exists_seq_strictAnti_tendsto' hδ
  let β (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨ρ n / 2, ρ n, half_pos (hρ n).1, half_lt_self (hρ n).1⟩
  let κ (n : ℕ) := (β n).normed μ
  let F (n : ℕ) := u ⋆[lsmul ℝ ℝ, μ] κ n
  have hκ (n : ℕ) : ContDiff ℝ ∞ (κ n) := (β n).contDiff_normed
  have hκc (n : ℕ) : HasCompactSupport (κ n) := (β n).hasCompactSupport_normed
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    (hκc n).contDiff_convolution_right _ hui.locallyIntegrable (hκ n)
  have hF₂ (n : ℕ) (z : E) (hz : z ∈ S) (v : E) :
      iteratedFDeriv ℝ 2 (F n) z ![v, v] ≤ 0 := by
    let φ (p : E) := κ n (z - p)
    have hφ : ContDiff ℝ ∞ φ := (hκ n).comp (contDiff_const.sub contDiff_id)
    have hφB : tsupport φ ⊆ closedBall z (ρ n) := reflected_bump_support (β n) z
    have hφT : tsupport φ ⊆ T :=
      hφB.trans ((closedBall_subset_closedBall (hρ n).2.le).trans
        (closedBall_subset_cthickening hz δ))
    have hφc : HasCompactSupport φ :=
      (isCompact_closedBall z (ρ n)).of_isClosed_subset (isClosed_tsupport _) hφB
    have hb := hDist v φ hφ hφc (hφT.trans hTD) (fun p => (β n).nonneg_normed (z - p))
    rw [show F n = u ⋆[lsmul ℝ ℝ, μ] κ n from rfl,
      convolution_second_direction hui.locallyIntegrable (hκ n) (hκc n)]
    convert hb using 1
    apply integral_congr_ae
    filter_upwards with p
    rw [← reflected_second_direction (hκ n) z p v]
    change u p * iteratedFDeriv ℝ 2 φ p ![v, v] = w p * iteratedFDeriv ℝ 2 φ p ![v, v]
    by_cases hp : p ∈ T
    · rw [show u p = w p from indicator_of_mem hp w]
    · have hzero : iteratedFDeriv ℝ 2 φ p = 0 :=
        notMem_support.mp (fun h => hp (hφT (support_iteratedFDeriv_subset 2 h)))
      simp [hzero]
  have hlim (z : E) (hz : z ∈ S) : Tendsto (fun n => F n z) atTop (𝓝 (w z)) := by
    have heq (n : ℕ) : F n z = (κ n ⋆[lsmul ℝ ℝ, μ] u) z := by
      rw [show F n = u ⋆[lsmul ℝ ℝ, μ] κ n from rfl, convolution_lsmul,
        convolution_lsmul_swap]
      simp only [smul_eq_mul, mul_comm]
    have hlim' := ContDiffBump.convolution_tendsto_right (μ := μ) (φ := β)
      (g := fun _ => u) (k := fun _ => z) hρ0 (Eventually.of_forall fun _ => hui.aestronglyMeasurable)
      ((huC hz).tendsto.comp tendsto_snd) tendsto_const_nhds
    rw [show (fun n => F n z) = (fun n => (κ n ⋆[lsmul ℝ ℝ, μ] u) z) from funext heq]
    simpa only [hu0 hz] using hlim'
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hcF (n : ℕ) : ConcaveOn ℝ (Icc 0 1) (F n ∘ L) := by
    let Lc : ℝ →ᴬ[ℝ] E := ⟨L, L.continuous_of_finiteDimensional⟩
    have hLs : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ S := by
      intro t ht
      rw [show S = L '' Icc 0 1 from segment_eq_image_lineMap ℝ x y]
      exact mem_image_of_mem _ ht
    have hG : ContDiff ℝ ∞ (F n ∘ L) := (hF n).comp Lc.contDiff
    have hG' : ContDiff ℝ 1 (deriv (F n ∘ L)) := (hG.of_le (m := 2) (by simp)).deriv'
    refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
      (hG.differentiable (by simp)).differentiableOn
      (hG'.differentiable (by simp)).differentiableOn fun t ht => ?_
    change deriv (deriv (F n ∘ L)) t ≤ 0
    rw [affineLine_second_deriv L (hF n)]
    exact hF₂ n (L t) (hLs t ht) (L.linear 1)
  have hJ (n : ℕ) : a • F n x + b • F n y ≤ F n (a • x + b • y) := by
    have h := (hcF n).2 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
      ha hb hab
    simpa [L, AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using h
  have hz : a • x + b • y ∈ S := ⟨a, b, ha, hb, hab, rfl⟩
  have hxlim := hlim x (left_mem_segment ℝ x y)
  have hylim := hlim y (right_mem_segment ℝ x y)
  apply le_of_tendsto_of_tendsto' (b := atTop)
    ((tendsto_const_nhds.smul hxlim).add (tendsto_const_nhds.smul hylim))
    (hlim (a • x + b • y) hz) hJ

end YauGap.Limit
