module

public import YauGap.Sampling.VolumeHeatResolvent
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory YauGap.Resolvent
open scoped InnerProductSpace NNReal Topology

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem volumeSurfaceHeatResolvent_iterate_repr (hM : Hypersurface M)
    (t : ℝ) (ht : 0 ≤ t) (u : ScalarL2 M) (i : SpectralIndex hM) (k : ℕ) :
    (fullSpectralBasis hM).repr ((volumeSurfaceHeatResolvent hM t ht)^[k] u) i =
      ((1 + t * (i.1⁻¹ - 1))⁻¹) ^ k * (fullSpectralBasis hM).repr u i := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Function.iterate_succ_apply', volumeSurfaceHeatResolvent_repr, hk, pow_succ']
    ring

/-- The resolvent powers converge strongly to the actual spectral heat
operator, using the scalar exponential limit and square summability. -/
theorem tendsto_volumeSurfaceHeatResolvent_euler (hM : Hypersurface M) (t : ℝ≥0)
    (u : ScalarL2 M) :
    Tendsto (fun k : ℕ =>
      (volumeSurfaceHeatResolvent hM ((t : ℝ) / ((k : ℝ) + 1)) (by positivity))^[k + 1] u)
      atTop (𝓝 (volumeSurfaceSpectralHeat hM t u)) := by
  let e := fullSpectralBasis hM
  let v (k : ℕ) := (volumeSurfaceHeatResolvent hM ((t : ℝ) / ((k : ℝ) + 1)) (by positivity))^[k + 1] u
  let w := volumeSurfaceSpectralHeat hM t u
  let mode (i : SpectralIndex hM) := i.1⁻¹ - 1
  let a (k : ℕ) (i : SpectralIndex hM) :=
    ((1 + (t : ℝ) / ((k : ℝ) + 1) * mode i)⁻¹) ^ (k + 1)
  let b (i : SpectralIndex hM) := Real.exp (-((t : ℝ) * mode i))
  have h_a (k : ℕ) (i : SpectralIndex hM) : 0 ≤ a k i ∧ a k i ≤ 1 := by
    have hL : 1 ≤ 1 + (t : ℝ) / ((k : ℝ) + 1) * mode i := le_add_of_nonneg_right
      (mul_nonneg (by positivity) (volumeHeatMode_nonneg hM i))
    have h0 : 0 ≤ (1 + (t : ℝ) / ((k : ℝ) + 1) * mode i)⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans hL)
    exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 (inv_le_one_of_one_le₀ hL)⟩
  have h_b (i : SpectralIndex hM) : 0 ≤ b i ∧ b i ≤ 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 (neg_nonpos.mpr
      (mul_nonneg t.coe_nonneg (volumeHeatMode_nonneg hM i)))⟩
  have h_alim (i : SpectralIndex hM) : Tendsto (fun k => a k i) atTop (𝓝 (b i)) := by
    have h_shift := (Real.tendsto_one_add_div_pow_exp ((t : ℝ) * mode i)).comp
      (tendsto_add_atTop_nat 1)
    have h_inv := h_shift.inv₀ (Real.exp_pos _).ne'
    simpa only [a, b, Function.comp_def, Nat.cast_add, Nat.cast_one, Real.exp_neg, inv_pow,
      div_mul_eq_mul_div] using h_inv
  have h_repr (k : ℕ) (i : SpectralIndex hM) :
      e.repr (v k - w) i = (a k i - b i) * e.repr u i := by
    rw [map_sub]
    change (fullSpectralBasis hM).repr (v k) i - (fullSpectralBasis hM).repr w i = _
    dsimp only [v, w]
    rw [volumeSurfaceHeatResolvent_iterate_repr, volumeSurfaceSpectralHeat_repr]
    dsimp only [a, b, mode, e]
    ring
  have h_parseval (k : ℕ) : ‖v k - w‖ ^ 2 = ∑' i, ‖e.repr (v k - w) i‖ ^ 2 := by
    simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq (v k - w)).tsum_eq.symm
  have h_dom : Summable (fun i => 4 * ‖e.repr u i‖ ^ 2) := by
    simpa only [e.repr_apply_apply] using (e.hasSum_norm_inner_sq u).summable.mul_left 4
  have h_lim (i : SpectralIndex hM) : Tendsto (fun k => ‖e.repr (v k - w) i‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [h_repr]
    simpa only [sub_self, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      (((h_alim i).sub_const (b i)).mul_const (e.repr u i)).norm.pow 2
  have h_maj (k : ℕ) (i : SpectralIndex hM) :
      ‖‖e.repr (v k - w) i‖ ^ 2‖ ≤ 4 * ‖e.repr u i‖ ^ 2 := by
    rw [h_repr, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h_ab : ‖a k i - b i‖ ≤ 2 := by
      calc
        _ ≤ ‖a k i‖ + ‖b i‖ := norm_sub_le _ _
        _ = a k i + b i := by rw [Real.norm_of_nonneg (h_a k i).1, Real.norm_of_nonneg (h_b i).1]
        _ ≤ _ := by linarith [(h_a k i).2, (h_b i).2]
    have h_sq : ‖a k i - b i‖ ^ 2 ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_ab 2
        _ = _ := by norm_num
    exact mul_le_mul_of_nonneg_right h_sq (sq_nonneg _)
  have h_sq_lim : Tendsto (fun k => ‖v k - w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [h_parseval]
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ))
      h_dom h_lim (Eventually.of_forall h_maj)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero]
    using Real.continuous_sqrt.continuousAt.tendsto.comp h_sq_lim

/-- Positivity of the actual L² spectral heat family. -/
theorem volumeSurfaceSpectralHeat_nonneg (hM : Hypersurface M) (t : ℝ≥0)
    (u : ScalarL2 M) (hu : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (volumeSurfaceSpectralHeat hM t u) x := by
  by_cases ht : t = 0
  · simpa [ht] using hu
  have h_pos (k : ℕ) : 0 < (t : ℝ) / ((k : ℝ) + 1) := by
    exact div_pos (by exact_mod_cast (pos_of_ne_zero ht : 0 < t)) (by positivity)
  have h_pos_iter (k m : ℕ) : ∀ᵐ x ∂surfaceMeasure M,
      0 ≤ ((volumeSurfaceHeatResolvent hM ((t : ℝ) / ((k : ℝ) + 1)) (h_pos k).le)^[m] u) x := by
    induction m with
    | zero => exact hu
    | succ m hm =>
      rw [Function.iterate_succ_apply']
      exact volumeSurfaceHeatResolvent_nonneg hM _ (h_pos k) _ hm
  apply (Lp.coeFn_nonneg _).2
  apply ge_of_tendsto' (tendsto_volumeSurfaceHeatResolvent_euler hM t u)
  intro k
  exact (Lp.coeFn_nonneg _).1 (h_pos_iter k (k + 1))

end YauGap.Sampling
