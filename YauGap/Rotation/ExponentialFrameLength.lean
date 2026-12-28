module

public import YauGap.Rotation.ExponentialGeodesic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open scoped InnerProductSpace Interval

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [Fintype ι]

/-- The squared endpoint angles of all the orthonormal frame vectors give a lower bound
for squared rotation path length, with the same factor one-half as the group metric. -/
theorem frame_angles_le_orthogonalCurve_length (b : OrthonormalBasis ι ℝ F)
    {g g' : ℝ → F →L[ℝ] F}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (hgU : ∀ s, g s ∈ unitary (F →L[ℝ] F))
    {a z : ℝ} (haz : a ≤ z) :
    √((∑ i, (Real.arccos ⟪g a (b i), g z (b i)⟫_ℝ) ^ 2) / 2) ≤
      ∫ s in a..z, orthogonalCurveSpeed g g' s := by
  let θ (i : ι) := Real.arccos ⟪g a (b i), g z (b i)⟫_ℝ
  let S := ∑ i, θ i ^ 2
  let W := ∫ s in a..z, orthogonalCurveSpeed g g' s
  change √(S / 2) ≤ W
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg haz (fun _ _ ↦ Real.sqrt_nonneg _)
  rcases hS.eq_or_lt with hzero | hS₀
  · simpa [← hzero] using hW
  have hθ (i : ι) : θ i ≤ ∫ s in a..z, ‖g' s (b i)‖ := by
    have hf (s : ℝ) : HasDerivAt (fun t ↦ g t (b i)) (g' s (b i)) s :=
      (ContinuousLinearMap.apply ℝ F (b i)).hasFDerivAt.comp_hasDerivAt s (hg s)
    have hu (s : ℝ) : ‖g s (b i)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        unitary_inner_apply (hgU s), real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    exact spherical_angle_le_curve_length hf (hg'.clm_apply continuous_const) hu haz
  have hconc : S ≤ ∫ s in a..z, ∑ i, θ i * ‖g' s (b i)‖ := by
    have hi : ∀ i ∈ (Finset.univ : Finset ι),
        IntervalIntegrable (fun s ↦ θ i * ‖g' s (b i)‖) MeasureTheory.volume a z := by
      intro i _
      exact ((hg'.clm_apply continuous_const).norm.const_mul (θ i)).intervalIntegrable a z
    rw [intervalIntegral.integral_finsetSum hi]
    simp only [intervalIntegral.integral_const_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hθ i) (Real.arccos_nonneg _)
  have hcont : Continuous fun s ↦ ∑ i, θ i * ‖g' s (b i)‖ :=
    continuous_finsetSum _ fun _ _ ↦ (hg'.clm_apply continuous_const).norm.const_mul _
  have hcontW := continuous_orthogonalCurveSpeed hg hg' hgU
  have hv (s : ℝ) :
      (∑ i, ‖g' s (b i)‖ ^ 2) =
        2 * rotationSpeedSq (star (g s) * g' s) := by
    let B := star (g s) * g' s
    rw [twice_rotationSpeedSq_eq_sum b (orthogonalCurve_bodyVelocity_skew (hg s) hgU)]
    apply Finset.sum_congr rfl
    intro i _
    have hgg : g s * B = g' s := by
      change g s * (star (g s) * g' s) = g' s
      rw [← mul_assoc, (Unitary.mem_iff.mp (hgU s)).2, one_mul]
    have he : g s (B (b i)) = g' s (b i) := congrArg (fun T : F →L[ℝ] F ↦ T (b i)) hgg
    rw [← he, ← real_inner_self_eq_norm_sq, unitary_inner_apply (hgU s),
      real_inner_self_eq_norm_sq]
  have hpoint (s : ℝ) :
      (∑ i, θ i * ‖g' s (b i)‖) ≤ (√S * √2) * orthogonalCurveSpeed g g' s := by
    have hnon : 0 ≤ ∑ i, θ i * ‖g' s (b i)‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.arccos_nonneg _) (norm_nonneg _)
    have hCS := Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ (fun i ↦ ‖g' s (b i)‖))
    rw [Real.sqrt_sq hnon, Real.sqrt_mul hS, hv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← mul_assoc] at hCS
    exact hCS
  have hInt : (∫ s in a..z, ∑ i, θ i * ‖g' s (b i)‖) ≤
      ∫ s in a..z, (√S * √2) * orthogonalCurveSpeed g g' s :=
    intervalIntegral.integral_mono_on haz (hcont.intervalIntegrable a z)
      ((hcontW.const_mul (√S * √2)).intervalIntegrable a z) (fun s _ ↦ hpoint s)
  rw [intervalIntegral.integral_const_mul] at hInt
  have hL := hconc.trans hInt
  change S ≤ (√S * √2) * W at hL
  have hSqrtS : √S ≤ √2 * W := by
    apply (mul_le_mul_iff_of_pos_left (Real.sqrt_pos_of_pos hS₀)).mp
    calc
      √S * √S = S := by rw [← pow_two, Real.sq_sqrt hS]
      _ ≤ (√S * √2) * W := hL
      _ = _ := mul_assoc _ _ _
  exact (Real.sqrt_div hS 2).trans_le ((div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num))).mpr
    (hSqrtS.trans_eq (mul_comm _ _)))

end

end YauGap.Rotation
