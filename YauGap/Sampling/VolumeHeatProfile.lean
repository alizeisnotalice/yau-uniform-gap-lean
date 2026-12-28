module

public import YauGap.Resolvent.FullL2
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set YauGap.Resolvent
open scoped ENNReal NNReal Topology

variable {n : ℕ} {M : Set (E (n + 2))}

/-- A continuous scalar profile with jointly continuous time
derivative on a compact spatial range can be differentiated in
surface L². -/
theorem hasDerivAt_surfaceL2_of_volumeProfile
    (hM : Hypersurface M) (q : E (n + 2) → ℝ) (hq : Continuous q)
    (F F' : ℝ → ℝ → ℝ) (hF : ∀ s, Continuous (F s)) (hF' : ∀ s, Continuous (F' s))
    {I K : Set ℝ} {t : ℝ} (hI : IsOpen I) (ht : t ∈ I) (hK : IsCompact K)
    (h_qK : ∀ x ∈ M, q x ∈ K)
    (h_d : ∀ s ∈ I, ∀ w ∈ K, HasDerivAt (fun s' => F s' w) (F' s w) s)
    (h_cont : ContinuousOn (Function.uncurry F') (I ×ˢ K)) :
    HasDerivAt (fun s => surfaceL2 hM (fun x => F s (q x)) ((hF s).comp hq))
      (surfaceL2 hM (fun x => F' t (q x)) ((hF' t).comp hq)) t := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let U (s : ℝ) := surfaceL2 hM (fun x => F s (q x)) ((hF s).comp hq)
  let D := surfaceL2 hM (fun x => F' t (q x)) ((hF' t).comp hq)
  let C : ℝ := (measureUnivNNReal (surfaceMeasure M) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hC : 0 ≤ C := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  obtain ⟨R, hR, h_R⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds ht)
  let J := Icc (t - R / 2) (t + R / 2)
  have h_JI : J ⊆ I := by
    intro s hs
    apply h_R
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_tJ : t ∈ J := ⟨by linarith, by linarith⟩
  have h_uniform : UniformContinuousOn (Function.uncurry F') (J ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (h_cont.mono (Set.prod_mono h_JI subset_rfl))
  have h_on : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  apply hasDerivAt_iff_tendsto_slope.2
  change Tendsto (slope U t) (𝓝[≠] t) (𝓝 D)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (2 * (C + 1))
  have hη : 0 < η := by positivity
  have hη_bound : C * η < ε := by
    change C * (ε / (2 * (C + 1))) < ε
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hC hε.le])
  obtain ⟨δ, hδ, h_unif⟩ := Metric.uniformContinuousOn_iff.1 h_uniform η hη
  have h_radius : 0 < min (R / 2) δ := lt_min (by positivity) hδ
  have h_near : ∀ᶠ s in 𝓝[≠] t, s ∈ ball t (min (R / 2) δ) :=
    Filter.mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds t h_radius)) Subset.rfl
  have h_ne : ∀ᶠ s in 𝓝[≠] t, s ≠ t := by
    simpa using (eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[({t}ᶜ : Set ℝ)] t, s ∈ ({t}ᶜ : Set ℝ))
  filter_upwards [h_near, h_ne] with s hs hst
  have hsJ : s ∈ J := by
    have h_abs := abs_lt.1 ((Real.dist_eq s t).symm ▸ (mem_ball.1 hs).trans_le (min_le_left _ _))
    exact ⟨by linarith [h_abs.1], by linarith [h_abs.2]⟩
  have hstδ : ‖s - t‖ < δ := by
    have hd : dist s t < δ := (mem_ball.1 hs).trans_le (min_le_right _ _)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hd
  let a := min t s
  let b := max t s
  have h_ab : a < b := min_lt_max.mpr hst.symm
  have h_aJ : a ∈ J := by
    rcases le_total t s with h | h
    · simpa [a, min_eq_left h] using h_tJ
    · simpa [a, min_eq_right h] using hsJ
  have h_bJ : b ∈ J := by
    rcases le_total t s with h | h
    · simpa [b, max_eq_right h] using hsJ
    · simpa [b, max_eq_left h] using h_tJ
  have h_abJ : Icc a b ⊆ J := Icc_subset_Icc h_aJ.1 h_bJ.2
  have h_der_bound (s' : ℝ) (hs' : s' ∈ Icc a b) (w : ℝ) (hw : w ∈ K) :
      ‖F' s' w - F' t w‖ < η := by
    have h_dist : dist (s', w) (t, w) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      rcases le_total t s with h | h
      · have h_lo : t ≤ s' := (min_eq_left h) ▸ hs'.1
        have h_hi : s' ≤ s := (max_eq_right h) ▸ hs'.2
        rw [abs_of_nonneg (sub_nonneg.mpr h_lo)]
        exact (sub_le_sub_right h_hi t).trans_lt ((le_abs_self _).trans_lt
          (by simpa only [Real.norm_eq_abs] using hstδ))
      · have h_lo : s ≤ s' := (min_eq_right h) ▸ hs'.1
        have h_hi : s' ≤ t := (max_eq_left h) ▸ hs'.2
        rw [abs_of_nonpos (sub_nonpos.mpr h_hi)]
        exact (neg_le_neg (sub_le_sub_right h_lo t)).trans_lt ((neg_le_abs _).trans_lt
          (by simpa only [Real.norm_eq_abs] using hstδ))
    have h := h_unif (s', w) ⟨h_abJ hs', hw⟩ (t, w) ⟨h_tJ, hw⟩ h_dist
    simpa only [Function.uncurry_apply_pair, Real.dist_eq, Real.norm_eq_abs] using h
  have h_sl (w : ℝ) (hw : w ∈ K) : ‖slope (fun r => F r w) t s - F' t w‖ ≤ η := by
    let g (r : ℝ) := F r w - r * F' t w
    have hg (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt g (F' r w - F' t w) (Icc a b) r := by
      have h := (h_d r (h_JI (h_abJ hr)) w hw).fun_sub ((hasDerivAt_id r).mul_const (F' t w))
      simpa only [g, id_eq, one_mul] using h.hasDerivWithinAt
    have h_norm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg
      (fun r hr => (h_der_bound r hr w hw).le) (convex_Icc a b)
      (show t ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show s ∈ Icc a b from ⟨min_le_right _ _, le_max_right _ _⟩)
    have h_slope : slope (fun r => F r w) t s - F' t w = slope g t s := by
      rw [slope_def_field, slope_def_field]
      dsimp [g]
      field_simp [sub_ne_zero.mpr hst]
      <;> ring
    rw [h_slope, slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst))).2 h_norm
  have h_ae : ∀ᵐ x ∂surfaceMeasure M, ‖(slope U t s - D) x‖ ≤ η := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s - t)⁻¹ • (U s - U t)) D, Lp.coeFn_smul (s - t)⁻¹ (U s - U t),
      Lp.coeFn_sub (U s) (U t), surfaceL2_ae hM (fun x => F s (q x)) ((hF s).comp hq),
      surfaceL2_ae hM (fun x => F t (q x)) ((hF t).comp hq),
      surfaceL2_ae hM (fun x => F' t (q x)) ((hF' t).comp hq), h_on] with
      x h1 h2 h3 h4 h5 h6 hx
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
    simpa only [slope_def_module] using h_sl (q x) (h_qK x hx)
  rw [dist_eq_norm]
  exact (Lp.norm_le_of_ae_bound hη.le h_ae).trans_lt hη_bound

end YauGap.Sampling
