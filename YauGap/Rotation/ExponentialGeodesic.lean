module

public import YauGap.Rotation.ExponentialPath
public import YauGap.Rotation.ExponentialDistance
public import YauGap.Rotation.ExponentialSpecialOrthogonal

@[expose] public section

open NormedSpace MeasureTheory
open scoped InnerProductSpace Interval

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

/-- The trace-normalized speed of an orthogonal curve. -/
def orthogonalCurveSpeed (g g' : ℝ → F →L[ℝ] F) (s : ℝ) : ℝ :=
  √(rotationSpeedSq (star (g s) * g' s))

theorem continuous_orthogonalCurveSpeed {g g' : ℝ → F →L[ℝ] F}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (hgU : ∀ s, g s ∈ unitary (F →L[ℝ] F)) :
    Continuous (orthogonalCurveSpeed g g') := by
  let A (s : ℝ) := star (g s) * g' s
  let b := stdOrthonormalBasis ℝ F
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  have hA : Continuous A := hgc.star.mul hg'
  have hEq (s : ℝ) : rotationSpeedSq (A s) = (∑ i, ‖A s (b i)‖ ^ 2) / 2 := by
    linarith [twice_rotationSpeedSq_eq_sum b (orthogonalCurve_bodyVelocity_skew (hg s) hgU)]
  have hcont : Continuous (fun s ↦ (∑ i, ‖A s (b i)‖ ^ 2) / 2) := by
    refine (continuous_finsetSum _ fun i _ ↦ ?_).div_const _
    exact (hA.clm_apply continuous_const).norm.pow 2
  have heq : orthogonalCurveSpeed g g' = fun s ↦ √((∑ i, ‖A s (b i)‖ ^ 2) / 2) :=
    funext fun s ↦ congrArg Real.sqrt (hEq s)
  rw [heq]
  exact Real.continuous_sqrt.comp hcont

/-- Any orthogonal curve moving a unit vector between two endpoints pays at least the
spherical angle, measured in the bi-invariant group metric. -/
theorem spherical_angle_le_orthogonalCurve_length {g g' : ℝ → F →L[ℝ] F}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (hgU : ∀ s, g s ∈ unitary (F →L[ℝ] F))
    {y : F} (hy : ‖y‖ = 1) {a b : ℝ} (hab : a ≤ b) :
    Real.arccos ⟪g a y, g b y⟫_ℝ ≤ ∫ s in a..b, orthogonalCurveSpeed g g' s := by
  have hγ (s : ℝ) : HasDerivAt (fun q ↦ g q y) (g' s y) s :=
    (ContinuousLinearMap.apply ℝ F y).hasFDerivAt.comp_hasDerivAt s (hg s)
  have hγ' : Continuous (fun s ↦ g' s y) := hg'.clm_apply continuous_const
  have hunit (s : ℝ) : ‖g s y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      unitary_inner_apply (hgU s), real_inner_self_eq_norm_sq, hy]
  refine (spherical_angle_le_curve_length hγ hγ' hunit hab).trans ?_
  apply intervalIntegral.integral_mono_on hab (hγ'.norm.intervalIntegrable a b)
    ((continuous_orthogonalCurveSpeed hg hg' hgU).intervalIntegrable a b)
  intro s _
  change ‖g' s y‖ ≤ √(rotationSpeedSq (star (g s) * g' s))
  rw [← Real.sqrt_sq (norm_nonneg (g' s y))]
  exact Real.sqrt_le_sqrt (orthogonalCurve_eval_velocity_le (hg s) hgU hy)

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- There is a unit-speed great-circle plane realizing any nondegenerate short displacement. -/
theorem exists_planarArc_reaches {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hinner₁ : -1 < ⟪y, x⟫_ℝ) (hinner₂ : ⟪y, x⟫_ℝ < 1) :
    ∃ w, ‖w‖ = 1 ∧ ⟪y, w⟫_ℝ = 0 ∧
      planarArc y w (Real.arccos ⟪y, x⟫_ℝ) = x := by
  let c := ⟪y, x⟫_ℝ
  let v := perpComponent y x
  have hv₂ : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_perpComponent_sq hy, hx, one_pow, real_inner_comm y x]
  have hv₀ : 0 < ‖v‖ := by
    have hpos : 0 < 1 - c ^ 2 := by
      have h : 0 < (1 - c) * (1 + c) :=
        mul_pos (sub_pos.mpr hinner₂) (by linarith only [hinner₁])
      nlinarith only [h]
    exact lt_of_not_ge fun hbad ↦ by
      have hEq : ‖v‖ = 0 := hbad.antisymm (norm_nonneg _)
      rw [hEq, zero_pow two_ne_zero] at hv₂
      linarith
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hv₀.ne']
  have hvinner : ⟪y, v⟫_ℝ = 0 := by
    change ⟪y, x - ⟪x, y⟫_ℝ • y⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hy, one_pow, mul_one, real_inner_comm y x, sub_self]
  refine ⟨w, hw, by simp [w, real_inner_smul_right, hvinner], ?_⟩
  rw [planarArc, Real.cos_arccos hinner₁.le hinner₂.le, Real.sin_arccos, ← hv₂,
    Real.sqrt_sq (norm_nonneg v)]
  change c • y + ‖v‖ • (‖v‖⁻¹ • v) = x
  rw [smul_smul, mul_inv_cancel₀ hv₀.ne', one_smul]
  change c • y + (x - ⟪x, y⟫_ℝ • y) = x
  rw [real_inner_comm y x]
  abel

omit [FiniteDimensional ℝ F] in
/-- The great-circle displacement is realized by a skew exponential in the same plane. -/
theorem exists_planar_exp_reaches {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hinner₁ : -1 < ⟪y, x⟫_ℝ) (hinner₂ : ⟪y, x⟫_ℝ < 1) :
    ∃ w, ‖w‖ = 1 ∧ ⟪y, w⟫_ℝ = 0 ∧
      exp (Real.arccos ⟪y, x⟫_ℝ • planarGenerator y w) y = x := by
  obtain ⟨w, hw, hyw, hArc⟩ := exists_planarArc_reaches hx hy hinner₁ hinner₂
  exact ⟨w, hw, hyw, (exp_planarGenerator_apply_base hy hw hyw _).trans hArc⟩

theorem rotationSpeedSq_smul_of_skew {A : F →L[ℝ] F} (hA : star A = -A) (s : ℝ) :
    rotationSpeedSq (s • A) = s ^ 2 * rotationSpeedSq A := by
  have hstar : star (s • A) = -(s • A) := by rw [star_smul, star_trivial, hA, smul_neg]
  let b := stdOrthonormalBasis ℝ F
  have h₁ := twice_rotationSpeedSq_eq_sum b hA
  have h₂ := twice_rotationSpeedSq_eq_sum b hstar
  have hsum : (∑ i, ‖(s • A) (b i)‖ ^ 2) = s ^ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖s • A (b i)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, ← h₁] at h₂
  linarith

/-- A continuously differentiable curve in the special orthogonal group, represented in
ambient operator coordinates with its velocity. -/
structure SmoothRotationPath (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F] where
  value : ℝ → F →L[ℝ] F
  velocity : ℝ → F →L[ℝ] F
  hasDerivAt_value : ∀ s, HasDerivAt value (velocity s) s
  continuous_velocity : Continuous velocity
  unitary_value : ∀ s, value s ∈ unitary (F →L[ℝ] F)
  det_value : ∀ s, LinearMap.det (value s).toLinearMap = 1

/-- Length in the bi-invariant metric from time zero to time one. -/
def SmoothRotationPath.length (p : SmoothRotationPath F) : ℝ :=
  ∫ s in (0 : ℝ)..1, orthogonalCurveSpeed p.value p.velocity s

/-- The curve of exponentials of scalar multiples of a skew generator. -/
def skewExpPath (A : F →L[ℝ] F) (hA : star A = -A) : SmoothRotationPath F := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hskew (s : ℝ) : star (s • A) = -(s • A) := by rw [star_smul, star_trivial, hA, smul_neg]
  exact {
    value := fun s ↦ exp (s • A)
    velocity := fun s ↦ exp (s • A) * A
    hasDerivAt_value := fun s ↦ hasDerivAt_exp_smul_const A s
    continuous_velocity := (exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const
    unitary_value := fun s ↦ exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (hskew s))
    det_value := fun s ↦ det_exp_skew_eq_one (hskew s)
  }

theorem skewExpPath_length (A : F →L[ℝ] F) (hA : star A = -A) :
    (skewExpPath A hA).length = √(rotationSpeedSq A) := by
  have hspeed (s : ℝ) :
      orthogonalCurveSpeed (skewExpPath A hA).value (skewExpPath A hA).velocity s =
        √(rotationSpeedSq A) := by
    change √(rotationSpeedSq (star (exp (s • A)) * (exp (s • A) * A))) = _
    rw [← (hasDerivAt_exp_smul_const A s).deriv, skew_exp_bodyVelocity A hA]
  simp only [SmoothRotationPath.length, hspeed, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, one_mul]

/-- Infimum of lengths of special orthogonal curves starting at the identity and carrying
`y` to `x`. -/
def rotationFiberDistance (y x : F) : ℝ :=
  sInf {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 y = x ∧ p.length = r}

/-- The distance to the rotation fiber equals the short spherical angle. -/
theorem rotationFiberDistance_eq_arccos {y x : F} (hy : ‖y‖ = 1) (hx : ‖x‖ = 1)
    (hinner₁ : -1 < ⟪y, x⟫_ℝ) (hinner₂ : ⟪y, x⟫_ℝ < 1) :
    rotationFiberDistance y x = Real.arccos ⟪y, x⟫_ℝ := by
  let θ := Real.arccos ⟪y, x⟫_ℝ
  let L := {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 y = x ∧ p.length = r}
  have hLower (r : ℝ) (hr : r ∈ L) : θ ≤ r := by
    obtain ⟨p, hstart, hend, hL⟩ := hr
    have h := spherical_angle_le_orthogonalCurve_length p.hasDerivAt_value p.continuous_velocity
      p.unitary_value hy (show (0 : ℝ) ≤ 1 by norm_num)
    rw [hstart, hend] at h
    exact h.trans_eq hL
  obtain ⟨w, hw, hyw, hreach⟩ := exists_planar_exp_reaches hx hy hinner₁ hinner₂
  let A := θ • planarGenerator y w
  have hA : star A = -A := by
    change star (θ • planarGenerator y w) = -(θ • planarGenerator y w)
    rw [star_smul, star_trivial, star_planarGenerator, smul_neg]
  let p := skewExpPath A hA
  have hs : p.value 0 = 1 := by change exp ((0 : ℝ) • A) = 1; rw [zero_smul, exp_zero]
  have he : p.value 1 y = x := by
    change exp ((1 : ℝ) • A) y = x
    rw [one_smul]
    exact hreach
  have hθ : θ ∈ L := by
    refine ⟨p, hs, he, ?_⟩
    rw [skewExpPath_length]
    change √(rotationSpeedSq (θ • planarGenerator y w)) = θ
    rw [rotationSpeedSq_smul_of_skew (star_planarGenerator y w)]
    have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hnorm : rotationSpeedSq (planarGenerator y w) = 1 :=
      planarGenerator_trace_normalization hy hw hwy
    rw [hnorm, mul_one, Real.sqrt_sq (Real.arccos_nonneg _)]
  have hL : BddBelow L := ⟨θ, fun r hr ↦ hLower r hr⟩
  exact le_antisymm (csInf_le hL hθ) (le_csInf ⟨θ, hθ⟩ hLower)

@[simp]
theorem rotationFiberDistance_self (y : F) : rotationFiberDistance y y = 0 := by
  let L := {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 y = y ∧ p.length = r}
  let p := skewExpPath (0 : F →L[ℝ] F) (by simp)
  have hstart : p.value 0 = 1 := by change exp ((0 : ℝ) • (0 : F →L[ℝ] F)) = 1; simp
  have hend : p.value 1 y = y := by
    change exp ((1 : ℝ) • (0 : F →L[ℝ] F)) y = y
    rw [smul_zero, exp_zero]
    rfl
  have h0 : (0 : ℝ) ∈ L := by
    refine ⟨p, hstart, hend, ?_⟩
    rw [skewExpPath_length]
    simp [rotationSpeedSq]
  have hle (r : ℝ) (hr : r ∈ L) : 0 ≤ r := by
    obtain ⟨q, _, _, hq⟩ := hr
    rw [← hq]
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ Real.sqrt_nonneg _)
  exact le_antisymm (csInf_le ⟨0, fun r hr ↦ hle r hr⟩ h0) (le_csInf ⟨0, h0⟩ hle)

/-- Includes zero displacement and excludes only the antipodal endpoint. -/
theorem rotationFiberDistance_eq_short_angle {y x : F} (hy : ‖y‖ = 1) (hx : ‖x‖ = 1)
    (hinner : -1 < ⟪y, x⟫_ℝ) :
    rotationFiberDistance y x = Real.arccos ⟪y, x⟫_ℝ := by
  have hle : ⟪y, x⟫_ℝ ≤ 1 := by simpa [hy, hx] using real_inner_le_norm y x
  rcases hle.eq_or_lt with h | h
  · have hs := norm_sub_sq_real y x
    rw [hy, hx, one_pow, h] at hs
    have hs' : ‖y - x‖ ^ 2 = 0 := by linarith
    have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs'))
    subst x
    simp [hy]
  · exact rotationFiberDistance_eq_arccos hy hx hinner h

end

end YauGap.Rotation
