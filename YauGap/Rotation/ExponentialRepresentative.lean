module

public import YauGap.Rotation.ExponentialGeodesic
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

open NormedSpace MeasureTheory
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

/-- A choice of planar generator for every endpoint, with a prescribed plane at the antipode. -/
def sphereRepresentativeGenerator (y w x : F) : F →L[ℝ] F := by
  classical
  exact if x = -y then Real.pi • planarGenerator y w
    else
      Real.arccos ⟪y, x⟫_ℝ •
        planarGenerator y (‖perpComponent y x‖⁻¹ • perpComponent y x)

/-- A rotation representative for evaluation on the sphere. -/
def sphereRepresentative (y w x : F) : F →L[ℝ] F :=
  exp (sphereRepresentativeGenerator y w x)

omit [FiniteDimensional ℝ F] in
theorem sphereRepresentativeGenerator_skew (y w x : F) :
    star (sphereRepresentativeGenerator y w x) = -(sphereRepresentativeGenerator y w x) := by
  unfold sphereRepresentativeGenerator
  split <;> rw [star_smul, star_trivial, star_planarGenerator, smul_neg]

theorem sphereRepresentative_det (y w x : F) :
    LinearMap.det (sphereRepresentative y w x).toLinearMap = 1 :=
  det_exp_skew_eq_one (sphereRepresentativeGenerator_skew y w x)

omit [FiniteDimensional ℝ F] in
theorem sphereRepresentative_apply (y w x : F) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hx : ‖x‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0) : sphereRepresentative y w x y = x := by
  unfold sphereRepresentative sphereRepresentativeGenerator
  split
  · rename_i h
    rw [exp_planarGenerator_apply_base hy hw hyw, planarArc, Real.cos_pi, Real.sin_pi,
      neg_one_smul, zero_smul, add_zero, h]
  rename_i hneg
  by_cases heq : x = y
  · subst x
    rw [real_inner_self_eq_norm_sq, hy, one_pow, Real.arccos_one, zero_smul, exp_zero]
    rfl
  let c := ⟪y, x⟫_ℝ
  have hc : |c| ≤ 1 := by
    simpa only [c, Real.norm_eq_abs, hy, hx, mul_one] using norm_inner_le_norm (𝕜 := ℝ) y x
  have hlo : -1 < c := by
    rcases (abs_le.mp hc).1.eq_or_lt with h | h
    · exfalso
      apply hneg
      have h0 := norm_add_sq_real x y
      rw [hx, hy, one_pow, real_inner_comm y x, ← show (-1 : ℝ) = ⟪y, x⟫_ℝ from h] at h0
      have h0' : ‖x + y‖ ^ 2 = 0 := by linarith
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0'))
    · exact h
  have hhi : c < 1 := by
    rcases (abs_le.mp hc).2.eq_or_lt with h | h
    · exfalso
      apply heq
      have h0 := norm_sub_sq_real x y
      rw [hx, hy, one_pow, real_inner_comm y x, show ⟪y, x⟫_ℝ = 1 from h] at h0
      have h0' : ‖x - y‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0'))
    · exact h
  let v := perpComponent y x
  let z := ‖v‖⁻¹ • v
  have hv₂ : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_perpComponent_sq hy, hx, one_pow, real_inner_comm y x]
  have hv₀ : 0 < ‖v‖ := by
    have H : 0 < (1 - c) * (1 + c) := mul_pos (sub_pos.mpr hhi) (by linarith)
    by_contra! h
    have hz : ‖v‖ = 0 := h.antisymm (norm_nonneg _)
    rw [hz, zero_pow two_ne_zero] at hv₂
    nlinarith only [H, hv₂]
  have hz : ‖z‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hv₀.ne']
  have hvi : ⟪y, v⟫_ℝ = 0 := by
    change ⟪y, x - ⟪x, y⟫_ℝ • y⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hy, one_pow, mul_one, real_inner_comm y x, sub_self]
  have hzi : ⟪y, z⟫_ℝ = 0 := by simp [z, real_inner_smul_right, hvi]
  change exp (Real.arccos c • planarGenerator y z) y = x
  rw [exp_planarGenerator_apply_base hy hz hzi, planarArc,
    Real.cos_arccos hlo.le hhi.le, Real.sin_arccos, ← hv₂, Real.sqrt_sq (norm_nonneg v)]
  change c • y + ‖v‖ • (‖v‖⁻¹ • v) = x
  rw [smul_smul, mul_inv_cancel₀ hv₀.ne', one_smul]
  change c • y + (x - ⟪x, y⟫_ℝ • y) = x
  rw [real_inner_comm y x]
  abel

private def planarGeneratorLinearRight (y : F) : F →ₗ[ℝ] (F →L[ℝ] F) where
  toFun := planarGenerator y
  map_add' v w := by
    ext x
    simp only [planarGenerator_apply, inner_add_left, add_smul]
    change ⟪y, x⟫_ℝ • (v + w) - (⟪v, x⟫_ℝ • y + ⟪w, x⟫_ℝ • y) =
      (⟪y, x⟫_ℝ • v - ⟪v, x⟫_ℝ • y) + (⟪y, x⟫_ℝ • w - ⟪w, x⟫_ℝ • y)
    rw [smul_add]
    abel
  map_smul' a v := by
    ext x
    change planarGenerator y (a • v) x = a • planarGenerator y v x
    simp only [planarGenerator_apply, real_inner_smul_left, smul_sub, smul_smul]
    rw [mul_comm a ⟪y, x⟫_ℝ]

/-- The representative is measurable, even at the antipodal choice. -/
theorem measurable_sphereRepresentative [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (F →L[ℝ] F)] [BorelSpace (F →L[ℝ] F)] (y w : F) :
    Measurable (sphereRepresentative y w) := by
  classical
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hv : Continuous fun x : F ↦ perpComponent y x :=
    continuous_id.sub ((continuous_id.inner continuous_const).smul continuous_const)
  have hg : Continuous (planarGenerator y) :=
    (planarGeneratorLinearRight y).continuous_of_finiteDimensional
  have hinner : Continuous fun x : F ↦ Real.arccos ⟪y, x⟫_ℝ :=
    Real.continuous_arccos.comp (continuous_const.inner continuous_id)
  refine exp_continuous.measurable.comp ?_
  unfold sphereRepresentativeGenerator
  exact Measurable.ite (measurableSet_singleton (-y)) measurable_const
    (hinner.measurable.smul (hg.measurable.comp (hv.norm.measurable.inv.smul hv.measurable)))

end

end YauGap.Rotation
