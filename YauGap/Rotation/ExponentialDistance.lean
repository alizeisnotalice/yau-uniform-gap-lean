module

public import YauGap.Rotation.Angular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace Interval

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Spherical angle is bounded by the length of a differentiable unit-vector curve.

The cosine is regularized by multiplying by a factor less than one. This avoids differentiating
arccos at either endpoint of its interval. -/
theorem spherical_angle_le_curve_length {γ γ' : ℝ → F}
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    (hunit : ∀ s, ‖γ s‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    Real.arccos ⟪γ a, γ b⟫_ℝ ≤ ∫ s in a..b, ‖γ' s‖ := by
  let y := γ a
  let c (s : ℝ) : ℝ := ⟪y, γ s⟫_ℝ
  have hy : ‖y‖ = 1 := hunit a
  have hc (s : ℝ) : |c s| ≤ 1 := by
    simpa only [c, Real.norm_eq_abs, hy, hunit s, mul_one] using norm_inner_le_norm (𝕜 := ℝ) y (γ s)
  have htangent (s : ℝ) : ⟪γ s, γ' s⟫_ℝ = 0 := by
    have h := (hγ s).norm_sq
    have heq : (fun q : ℝ ↦ ‖γ q‖ ^ 2) = fun _ : ℝ ↦ (1 : ℝ) :=
      funext fun q ↦ by rw [hunit q, one_pow]
    rw [heq] at h
    linarith [h.unique (hasDerivAt_const s (1 : ℝ))]
  let regularized (k s : ℝ) : ℝ := Real.arccos (k * c s)
  let D (k s : ℝ) : ℝ := -(k * ⟪y, γ' s⟫_ℝ) / √(1 - (k * c s) ^ 2)
  have hreg (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) 1) :
      regularized k b - regularized k a ≤ ∫ s in a..b, ‖γ' s‖ := by
    have hca (s : ℝ) : |k * c s| < 1 := by
      rw [abs_mul, abs_of_pos hk.1]
      exact (mul_le_of_le_one_right hk.1.le (hc s)).trans_lt hk.2
    have hpos (s : ℝ) : 0 < 1 - (k * c s) ^ 2 := by
      rw [← sq_abs]
      have hsq := pow_lt_pow_left₀ (hca s) (abs_nonneg (k * c s)) (show 2 ≠ 0 by decide)
      nlinarith only [hsq]
    have hD (s : ℝ) : HasDerivAt (regularized k) (D k s) s := by
      have hInner : HasDerivAt (fun q ↦ k * c q) (k * ⟪y, γ' s⟫_ℝ) s :=
        ((innerSL ℝ y).hasFDerivAt.comp_hasDerivAt s (hγ s)).const_mul k
      have hne₁ : k * c s ≠ -1 := by
        intro h
        simpa [h] using hca s
      have hne₂ : k * c s ≠ 1 := by
        intro h
        simpa [h] using hca s
      have hs := (Real.hasDerivAt_arccos hne₁ hne₂).comp s hInner
      have heq : D k s = -(1 / √(1 - (k * c s) ^ 2)) * (k * ⟪y, γ' s⟫_ℝ) := by
        dsimp only [D]
        ring
      rw [heq]
      exact hs
    have hCγ : Continuous γ := continuous_iff_continuousAt.mpr (fun s ↦ (hγ s).continuousAt)
    have hcc : Continuous (fun s ↦ k * c s) :=
      continuous_const.mul (continuous_const.inner hCγ)
    have hnum : Continuous (fun s ↦ -(k * ⟪y, γ' s⟫_ℝ)) :=
      (continuous_const.mul (continuous_const.inner hγ')).neg
    have hden : Continuous (fun s ↦ √(1 - (k * c s) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hcc.pow 2))
    have hDD : Continuous (D k) := hnum.div hden (fun s ↦ (Real.sqrt_pos_of_pos (hpos s)).ne')
    have habD := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hD s) (hDD.intervalIntegrable a b)
    rw [← habD]
    apply intervalIntegral.integral_mono_on hab (hDD.intervalIntegrable a b)
      (hγ'.norm.intervalIntegrable a b)
    intro s _
    let w := perpComponent (γ s) y
    have hwi : ⟪w, γ' s⟫_ℝ = ⟪y, γ' s⟫_ℝ := by
      simp [w, perpComponent, inner_sub_left, real_inner_smul_left, htangent s]
    have hwn : ‖w‖ ≤ √(1 - (k * c s) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg w)]
      apply Real.sqrt_le_sqrt
      rw [norm_perpComponent_sq (hunit s), hy, one_pow]
      change 1 - c s ^ 2 ≤ 1 - (k * c s) ^ 2
      have hk₂ := pow_le_pow_left₀ hk.1.le hk.2.le 2
      rw [one_pow] at hk₂
      rw [mul_pow]
      linarith [mul_le_of_le_one_left (sq_nonneg (c s)) hk₂]
    have hCS : |⟪y, γ' s⟫_ℝ| ≤ √(1 - (k * c s) ^ 2) * ‖γ' s‖ := by
      rw [← hwi, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm w (γ' s)).trans
        (mul_le_mul_of_nonneg_right hwn (norm_nonneg _))
    calc
      _ ≤ |D k s| := le_abs_self _
      _ = k * |⟪y, γ' s⟫_ℝ| / √(1 - (k * c s) ^ 2) := by
        dsimp only [D]
        rw [abs_div, abs_neg, abs_mul, abs_of_pos hk.1, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := (div_le_iff₀ (Real.sqrt_pos_of_pos (hpos s))).mpr
        ((mul_le_of_le_one_left (abs_nonneg _) hk.2.le).trans (hCS.trans_eq (mul_comm _ _)))
  have hC (s : ℝ) : Continuous (fun k ↦ regularized k s) :=
    Real.continuous_arccos.comp (continuous_id.mul continuous_const)
  have hclosed : IsClosed {k | regularized k b - regularized k a ≤ ∫ s in a..b, ‖γ' s‖} :=
    isClosed_le ((hC b).sub (hC a)) continuous_const
  have hfinal := hclosed.closure_subset_iff.mpr hreg
    (show (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact right_mem_Icc.mpr zero_le_one)
  have hstart : c a = 1 := by
    change ⟪y, y⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  change Real.arccos (1 * c b) - Real.arccos (1 * c a) ≤ _ at hfinal
  rw [one_mul, one_mul, hstart, Real.arccos_one, sub_zero] at hfinal
  exact hfinal

end

end YauGap.Rotation
