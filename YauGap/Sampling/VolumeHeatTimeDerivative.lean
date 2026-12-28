module

public import YauGap.Sampling.VolumeSpectralGenerator
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Set YauGap.Resolvent
open scoped InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Strong continuity, including at time zero, follows from the actual
spectral multipliers and Parseval. -/
theorem continuous_volumeSurfaceSpectralHeat_apply (hM : Hypersurface M) (u : ScalarL2 M) :
    Continuous (fun s : ℝ => volumeSurfaceSpectralHeat hM (Real.toNNReal s) u) := by
  rw [continuous_iff_continuousAt]
  intro t
  let e := fullSpectralBasis hM
  let U (s : ℝ) := volumeSurfaceSpectralHeat hM (Real.toNNReal s) u
  let a (s : ℝ) (i : SpectralIndex hM) := Real.exp (-((Real.toNNReal s : ℝ) * (i.1⁻¹ - 1)))
  have h_a (s : ℝ) (i : SpectralIndex hM) : ‖a s i‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (Real.toNNReal s).coe_nonneg (volumeHeatMode_nonneg hM i))
  have h_cont (i : SpectralIndex hM) : Continuous (fun s => a s i) := by
    simp only [a, Real.coe_toNNReal']
    fun_prop
  have h_sub (s : ℝ) (i : SpectralIndex hM) :
      e.repr (U s - U t) i = (a s i - a t i) * e.repr u i := by
    rw [map_sub]
    change (fullSpectralBasis hM).repr (U s) i - (fullSpectralBasis hM).repr (U t) i = _
    dsimp only [U]
    rw [volumeSurfaceSpectralHeat_repr, volumeSurfaceSpectralHeat_repr]
    dsimp only [a, e]
    ring
  have h_dom : Summable (fun i => 4 * ‖e.repr u i‖ ^ 2) := by
    simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq u).summable.mul_left 4
  have h_lim (i : SpectralIndex hM) : Tendsto (fun s => ‖e.repr (U s - U t) i‖ ^ 2) (𝓝 t) (𝓝 0) := by
    simp_rw [h_sub]
    have h_point : ContinuousAt (fun s => a s i) t := (h_cont i).continuousAt
    simpa only [sub_self, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((h_point.tendsto.sub_const (a t i)).mul_const (e.repr u i)).norm.pow 2
  have h_maj (s : ℝ) (i : SpectralIndex hM) : ‖‖e.repr (U s - U t) i‖ ^ 2‖ ≤ 4 * ‖e.repr u i‖ ^ 2 := by
    rw [h_sub, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h_ab : ‖a s i - a t i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h_a s i, h_a t i])
    have h_sq : ‖a s i - a t i‖ ^ 2 ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_ab 2
        _ = _ := by norm_num
    exact mul_le_mul_of_nonneg_right h_sq (sq_nonneg _)
  have h_sq : Tendsto (fun s => ‖U s - U t‖ ^ 2) (𝓝 t) (𝓝 0) := by
    have h_norm (s : ℝ) : ‖U s - U t‖ ^ 2 = ∑' i, ‖e.repr (U s - U t) i‖ ^ 2 := by
      simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq (U s - U t)).tsum_eq.symm
    simp_rw [h_norm]
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ => (0 : ℝ)) h_dom h_lim (Eventually.of_forall h_maj)
  change Tendsto U (𝓝 t) (𝓝 (U t))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero]
    using Real.continuous_sqrt.continuousAt.tendsto.comp h_sq

/-- The actual L² spectral heat has the expected time derivative on
the domain specified by the closed graph Green identity. -/
theorem hasDerivAt_volumeSurfaceSpectralHeat (hM : Hypersurface M)
    (u L : ScalarL2 M) (hL : VolumeWeakHeatGenerator hM u L) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => volumeSurfaceSpectralHeat hM (Real.toNNReal s) u)
      (volumeSurfaceSpectralHeat hM (Real.toNNReal t) L) t := by
  let e := fullSpectralBasis hM
  let P (s : ℝ) := volumeSurfaceSpectralHeat hM (Real.toNNReal s)
  let mode (i : SpectralIndex hM) := i.1⁻¹ - 1
  let f (i : SpectralIndex hM) (s : ℝ) := Real.exp (-(s * mode i)) * e.repr u i
  let g (i : SpectralIndex hM) (s : ℝ) := Real.exp (-(s * mode i)) * e.repr L i
  let U (s : ℝ) := P s u
  let D := P t L
  have h_f (i : SpectralIndex hM) (s : ℝ) : HasDerivAt (f i) (g i s) s := by
    have h_lin : HasDerivAt (fun r : ℝ => -(r * mode i)) (-mode i) s := by
      have h_raw := ((hasDerivAt_id s).mul_const (mode i)).neg
      change HasDerivAt (fun r : ℝ => -(r * mode i)) (-(1 * mode i)) s at h_raw
      simpa only [one_mul] using h_raw
    have h_raw := ((Real.hasDerivAt_exp _).comp s h_lin).mul_const (e.repr u i)
    change HasDerivAt (f i) _ s at h_raw
    convert h_raw using 1
    dsimp only [g, e, mode]
    rw [hL.coefficient]
    ring
  have h_U (s : ℝ) (hs : 0 ≤ s) (i : SpectralIndex hM) : e.repr (U s) i = f i s := by
    simpa only [e, P, U, f, mode, Real.coe_toNNReal _ hs] using
      volumeSurfaceSpectralHeat_repr hM (Real.toNNReal s) u i
  have h_D (i : SpectralIndex hM) : e.repr D i = g i t := by
    simpa only [e, P, D, g, mode, Real.coe_toNNReal _ ht.le] using
      volumeSurfaceSpectralHeat_repr hM (Real.toNNReal t) L i
  have h_slope (s : ℝ) (hs : 0 ≤ s) (i : SpectralIndex hM) :
      e.repr (slope U t s) i = slope (f i) t s := by
    rw [slope_def_module, slope_def_module, map_smul, map_sub]
    change (s - t)⁻¹ * (e.repr (U s) i - e.repr (U t) i) = _
    rw [h_U s hs, h_U t ht.le]
    rfl
  have h_slope_bound (s : ℝ) (hs : 0 < s) (hne : s ≠ t) (i : SpectralIndex hM) :
      ‖slope (f i) t s‖ ≤ ‖e.repr L i‖ := by
    have h_g (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ‖g i r‖ ≤ ‖e.repr L i‖ := by
      have h_e : Real.exp (-(r * mode i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (volumeHeatMode_nonneg hM i)))
      dsimp only [g]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) h_e
    have h_mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (h_f i r).hasDerivWithinAt (s := Ioi (0 : ℝ))) h_g (convex_Ioi _)
      (show t ∈ Ioi (0 : ℝ) from ht) (show s ∈ Ioi (0 : ℝ) from hs)
    have h_inv : ‖slope (f i) t s‖ = ‖f i s - f i t‖ / ‖s - t‖ := by
      rw [slope_def_module, norm_smul, norm_inv, div_eq_mul_inv, mul_comm]
    rw [h_inv]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).2 h_mv
  let F := 𝓝[≠] t
  have h_near : ∀ᶠ s in F, 0 < s :=
    (show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht).filter_mono nhdsWithin_le_nhds
  have h_neq : ∀ᶠ s in F, s ≠ t := by simpa using (eventually_mem_nhdsWithin :
    ∀ᶠ s in 𝓝[({t}ᶜ : Set ℝ)] t, s ∈ ({t}ᶜ : Set ℝ))
  have h_lim (i : SpectralIndex hM) :
      Tendsto (fun s => ‖e.repr (slope U t s - D) i‖ ^ 2) F (𝓝 0) := by
    have h_s := (h_f i t).tendsto_slope.sub_const (g i t)
    have h_eq : (fun s => slope (f i) t s - g i t) =ᶠ[F]
        fun s => e.repr (slope U t s - D) i := by
      filter_upwards [h_near] with s hs
      rw [map_sub]
      change slope (f i) t s - g i t = e.repr (slope U t s) i - e.repr D i
      rw [h_slope s hs.le, h_D]
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using (h_s.congr' h_eq).norm.pow 2
  have h_dom : Summable (fun i => 4 * ‖e.repr L i‖ ^ 2) := by
    simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq L).summable.mul_left 4
  have h_maj : ∀ᶠ s in F, ∀ i, ‖‖e.repr (slope U t s - D) i‖ ^ 2‖ ≤ 4 * ‖e.repr L i‖ ^ 2 := by
    filter_upwards [h_near, h_neq] with s hs hne i
    rw [map_sub]
    change ‖‖e.repr (slope U t s) i - e.repr D i‖ ^ 2‖ ≤ _
    rw [h_slope s hs.le, h_D, Real.norm_of_nonneg (sq_nonneg _)]
    have h_le : ‖slope (f i) t s - g i t‖ ≤ 2 * ‖e.repr L i‖ := by
      have h_e : Real.exp (-(t * mode i)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg ht.le (volumeHeatMode_nonneg hM i)))
      have h_g : ‖g i t‖ ≤ ‖e.repr L i‖ := by
        dsimp only [g]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) h_e
      calc
        _ ≤ ‖slope (f i) t s‖ + ‖g i t‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [h_slope_bound s hs hne i, h_g]
    calc
      _ ≤ (2 * ‖e.repr L i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_le 2
      _ = _ := by ring
  have h_sq : Tendsto (fun s => ‖slope U t s - D‖ ^ 2) F (𝓝 0) := by
    have h_norm (s : ℝ) : ‖slope U t s - D‖ ^ 2 = ∑' i, ‖e.repr (slope U t s - D) i‖ ^ 2 := by
      simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq (slope U t s - D)).tsum_eq.symm
    simp_rw [h_norm]
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ => (0 : ℝ)) h_dom h_lim h_maj
  apply hasDerivAt_iff_tendsto_slope.2
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero]
    using Real.continuous_sqrt.continuousAt.tendsto.comp h_sq

end YauGap.Sampling
