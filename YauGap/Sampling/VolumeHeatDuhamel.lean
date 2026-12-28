module

public import YauGap.Sampling.VolumeHeatTimeDerivative
public import YauGap.Sampling.VolumeHeatPositive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Set YauGap.Resolvent
open scoped InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n + 2))}

set_option maxHeartbeats 450000 in
/-- Strong continuity on fixed vectors and the contraction bound allow
the vector input to vary in norm. -/
theorem tendsto_volumeSurfaceSpectralHeat_apply_curve
    {X : Type*} {F : Filter X} (hM : Hypersurface M)
    (r : X → ℝ) (t : ℝ) (hr : Tendsto r F (𝓝 t))
    (w : X → ScalarL2 M) (v : ScalarL2 M) (hw : Tendsto w F (𝓝 v)) :
    Tendsto (fun x => volumeSurfaceSpectralHeat hM (Real.toNNReal (r x)) (w x)) F
      (𝓝 (volumeSurfaceSpectralHeat hM (Real.toNNReal t) v)) := by
  let Q (x : X) := volumeSurfaceSpectralHeat hM (Real.toNNReal (r x))
  let P := volumeSurfaceSpectralHeat hM (Real.toNNReal t)
  have h_at : ContinuousAt (fun s : ℝ => volumeSurfaceSpectralHeat hM (Real.toNNReal s) v) t :=
    (continuous_volumeSurfaceSpectralHeat_apply hM v).continuousAt
  have h_fix : Tendsto (fun x => Q x v) F (𝓝 (P v)) :=
    h_at.tendsto.comp hr
  have h_w : Tendsto (fun x => ‖w x - v‖) F (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hw
  have h_p : Tendsto (fun x => ‖Q x v - P v‖) F (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h_fix
  have h_sum : Tendsto (fun x => ‖w x - v‖ + ‖Q x v - P v‖) F (𝓝 0) := by
    simpa only [add_zero] using h_w.add h_p
  have h_le (x : X) : ‖Q x (w x) - P v‖ ≤ ‖w x - v‖ + ‖Q x v - P v‖ := by
    have h_c : ‖Q x (w x - v)‖ ≤ ‖w x - v‖ :=
      volumeSurfaceSpectralHeat_norm_apply_le hM (Real.toNNReal (r x)) (w x - v)
    calc
      _ = ‖Q x (w x - v) + (Q x v - P v)‖ := by rw [map_sub, sub_add_sub_cancel]
      _ ≤ ‖Q x (w x - v)‖ + ‖Q x v - P v‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left h_c _
  change Tendsto (fun x => Q x (w x)) F (𝓝 (P v))
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ)) F (𝓝 0))
      h_sum (fun x => norm_nonneg (Q x (w x) - P v)) h_le)

/-- The differentiation rule for a time-dependent input evolved over
the remaining positive time. All operators act on actual surface L². -/
theorem hasDerivAt_volumeSurfaceSpectralHeat_curve (hM : Hypersurface M)
    (U : ℝ → ScalarL2 M) (U' L : ScalarL2 M) (T t : ℝ) (ht : t < T)
    (hU : HasDerivAt U U' t) (hL : VolumeWeakHeatGenerator hM (U t) L) :
    HasDerivAt (fun s => volumeSurfaceSpectralHeat hM (Real.toNNReal (T - s)) (U s))
      (volumeSurfaceSpectralHeat hM (Real.toNNReal (T - t)) (U' - L)) t := by
  let V (s : ℝ) := volumeSurfaceSpectralHeat hM (Real.toNNReal (T - s))
  have h_time : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_sub T
  have h_rem : HasDerivAt (fun s => V s (U t)) (-V t L) t := by
    have h := (hasDerivAt_volumeSurfaceSpectralHeat hM (U t) L hL (sub_pos.mpr ht)).scomp t h_time
    simpa only [V, Function.comp_def, neg_one_smul] using h
  have h_var : Tendsto (fun s => V s (slope U t s)) (𝓝[≠] t) (𝓝 (V t U')) :=
    tendsto_volumeSurfaceSpectralHeat_apply_curve hM (fun s => T - s) (T - t)
      (h_time.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (slope U t) U' hU.tendsto_slope
  have h_eq (s : ℝ) : slope (fun r => V r (U r)) t s =
      V s (slope U t s) + slope (fun r => V r (U t)) t s := by
    simp only [slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]
  apply hasDerivAt_iff_tendsto_slope.2
  change Tendsto (slope (fun s => V s (U s)) t) (𝓝[≠] t) (𝓝 (V t (U' - L)))
  rw [show (slope (fun s => V s (U s)) t) =
    fun s => V s (slope U t s) + slope (fun r => V r (U t)) t s from funext h_eq]
  rw [map_sub, sub_eq_add_neg]
  exact h_var.add h_rem.tendsto_slope

private theorem volumeSurfaceL2_nonneg_of_inner_nonneg {w : ScalarL2 M}
    (h : ∀ v : ScalarL2 M, (∀ᵐ x ∂surfaceMeasure M, 0 ≤ v x) → 0 ≤ ⟪v, w⟫_ℝ) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ w x := by
  let v := Lp.negPart w
  have hv : (v : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] fun x => max (-w x) 0 :=
    Lp.coeFn_negPart_eq_max w
  have hv₀ : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ v x := hv.mono (fun x hx => by rw [hx]; exact le_max_right _ _)
  have h_inner : ⟪v, w⟫_ℝ = -⟪v, v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [RCLike.inner_apply', RCLike.inner_apply', RCLike.conj_to_real, hx]
    rcases le_total (w x) 0 with h_neg | h_pos
    · rw [max_eq_left (neg_nonneg.mpr h_neg)]
      ring
    · simp [max_eq_right (neg_nonpos.mpr h_pos)]
  have h_v := h v hv₀
  rw [h_inner, real_inner_self_eq_norm_sq] at h_v
  have h_vzero : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  rw [h_vzero] at hv
  filter_upwards [hv, Lp.coeFn_zero ℝ 2 (surfaceMeasure M)] with x h₁ h₂
  rw [h₂, Pi.zero_apply] at h₁
  exact neg_nonpos.mp ((le_max_left (-w x) (0 : ℝ)).trans_eq h₁.symm)

/-- A spectral heat supersolution in the actual surface L² order
dominates the evolution of its initial value. -/
theorem volumeSurfaceSpectralHeat_le_of_supersolution (hM : Hypersurface M)
    (U U' L : ℝ → ScalarL2 M) {T : ℝ} (hT : 0 < T)
    (h_cont : ContinuousOn U (Icc 0 T))
    (h_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt U (U' s) s)
    (h_gen : ∀ s ∈ Ioo 0 T, VolumeWeakHeatGenerator hM (U s) (L s))
    (h_sup : ∀ s ∈ Ioo 0 T, ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (U' s - L s) x) :
    volumeSurfaceSpectralHeat hM (Real.toNNReal T) (U 0) ≤ U T := by
  let V (s : ℝ) := volumeSurfaceSpectralHeat hM (Real.toNNReal (T - s))
  have h_pair (v : ScalarL2 M) (hv : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ v x) :
      ⟪v, V 0 (U 0)⟫_ℝ ≤ ⟪v, V T (U T)⟫_ℝ := by
    let f (s : ℝ) := ⟪v, V s (U s)⟫_ℝ
    have h_conv : ContinuousOn (fun s => V s (U s)) (Icc 0 T) := fun s hs =>
      tendsto_volumeSurfaceSpectralHeat_apply_curve hM (fun r => T - r) (T - s)
        ((continuous_const.sub continuous_id).continuousWithinAt.tendsto) U (U s) (h_cont s hs).tendsto
    have h_mono : MonotoneOn f (Icc 0 T) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun s => ⟪v, V s (U' s - L s)⟫_ℝ) (continuousOn_const.inner h_conv)
      · intro s hs
        have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
        have h := hasDerivAt_volumeSurfaceSpectralHeat_curve hM U (U' s) (L s) T s
          hs'.2 (h_deriv s hs') (h_gen s hs')
        simpa only [f, V, inner_zero_left, add_zero] using
          ((hasDerivAt_const s v).inner ℝ h).hasDerivWithinAt
      · intro s hs
        have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
        have hW := volumeSurfaceSpectralHeat_nonneg hM (Real.toNNReal (T - s)) (U' s - L s) (h_sup s hs')
        rw [L2.inner_def]
        apply integral_nonneg_of_ae
        filter_upwards [hv, hW] with x hx hw
        change (0 : ℝ) ≤ ⟪v x, V s (U' s - L s) x⟫_ℝ
        simpa only [RCLike.inner_apply', RCLike.conj_to_real] using mul_nonneg hx hw
    exact h_mono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have h_order : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (V T (U T) - V 0 (U 0)) x := by
    apply volumeSurfaceL2_nonneg_of_inner_nonneg
    intro v hv
    rw [inner_sub_right, sub_nonneg]
    exact h_pair v hv
  have h_le := (Lp.coeFn_nonneg _).1 h_order
  have h_a : (V T (U T)) = U T := by simp [V]
  have h_b : (V 0 (U 0)) = volumeSurfaceSpectralHeat hM (Real.toNNReal T) (U 0) := by simp [V]
  rw [h_a, h_b] at h_le
  exact sub_nonneg.mp h_le

end YauGap.Sampling
