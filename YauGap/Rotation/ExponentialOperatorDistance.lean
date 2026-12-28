module

public import YauGap.Rotation.ExponentialFrameLength

@[expose] public section

open NormedSpace
open scoped InnerProductSpace Interval

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A unit eigenvector of the square of a skew operator moves in its own great-circle
plane, with angle equal to the speed as long as that speed is at most `π`. -/
theorem angle_exp_of_square_eigenvector {A : F →L[ℝ] F} (hA : star A = -A)
    {x : F} (hx : ‖x‖ = 1) (hAA : A (A x) = -(‖A x‖ ^ 2) • x)
    (hAx : ‖A x‖ ≤ Real.pi) :
    Real.arccos ⟪x, exp A x⟫_ℝ = ‖A x‖ := by
  by_cases hzero : A x = 0
  · rw [exp_apply_of_apply_eq_zero hzero, real_inner_self_eq_norm_sq, hx, one_pow,
      Real.arccos_one, hzero, norm_zero]
  let k := ‖A x‖
  let v := k⁻¹ • A x
  have hk : 0 < k := norm_pos_iff.mpr hzero
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hk.le, inv_mul_cancel₀ hk.ne']
  have hinner : ⟪x, A x⟫_ℝ = 0 := by
    have h₁ := skew_inner hA x x
    have h₂ := real_inner_comm x (A x)
    linarith
  have hxv : ⟪x, v⟫_ℝ = 0 := by simp [v, real_inner_smul_right, hinner]
  have hAx₁ : A x = k • v := by change A x = k • (k⁻¹ • A x); rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hAv : A v = (-k) • x := by
    change A (k⁻¹ • A x) = _
    rw [map_smul, hAA, smul_smul]
    have hcoeff : k⁻¹ * -(k ^ 2) = -k := by field_simp
    rw [hcoeff]
  let f (s : ℝ) := planarArc x v (s * k)
  have hlinear (s : ℝ) : A (f s) = k • planarArcTangent x v (s * k) := by
    change A (Real.cos (s * k) • x + Real.sin (s * k) • v) =
      k • ((-Real.sin (s * k)) • x + Real.cos (s * k) • v)
    simp only [map_add, map_smul, hAx₁, hAv, smul_add, smul_smul]
    module
  have hf (s : ℝ) : HasDerivAt f (A (f s)) s := by
    rw [hlinear]
    change HasDerivAt (planarArc x v ∘ fun q : ℝ ↦ id q * k) _ s
    simpa only [one_mul] using
      (hasDerivAt_planarArc x v (s * k)).scomp s ((hasDerivAt_id s).mul_const k)
  have hf₀ : f 0 = x := by simp [f, planarArc]
  have hf₁ : exp A x = planarArc x v k := by
    have h := eq_exp_of_skew_ode hA hf 1
    rw [hf₀, one_smul] at h
    simpa [f] using h
  rw [hf₁, planarArc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one, hxv, mul_zero, add_zero]
  exact Real.arccos_cos hk.le hAx

/-- The path-length distance from the identity to an actual special orthogonal operator. -/
def rotationOperatorDistance (U : F →L[ℝ] F) : ℝ :=
  sInf {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U ∧ p.length = r}

/-- For a short skew generator the exponential path attains the distance from the
identity. No choice of paired real eigenplanes is needed: an orthonormal eigenbasis of
`A* A` suffices. -/
theorem rotationOperatorDistance_exp {A : F →L[ℝ] F} (hA : star A = -A)
    (hsmall : ‖A‖ ≤ Real.pi) :
    rotationOperatorDistance (exp A) = √(rotationSpeedSq A) := by
  let T : F →L[ℝ] F := star A * A
  have hT : T.toLinearMap.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star T = T
    simp [T]
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ F) rfl
  have hEval (i : Fin (Module.finrank ℝ F)) :
      A (A (b i)) = -(‖A (b i)‖ ^ 2) • b i := by
    have hi : T (b i) = (hT.eigenvalues rfl i) • b i := hT.apply_eigenvectorBasis rfl i
    have hs : ‖A (b i)‖ ^ 2 = hT.eigenvalues rfl i := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
      change ⟪b i, T (b i)⟫_ℝ = _
      rw [hi, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    have hneg : T (b i) = -(A (A (b i))) := by
      change (star A) (A (b i)) = _
      rw [hA]
      rfl
    rw [hneg, ← hs] at hi
    rw [neg_smul, ← hi, neg_neg]
  have hAngles (i : Fin (Module.finrank ℝ F)) :
      Real.arccos ⟪b i, exp A (b i)⟫_ℝ = ‖A (b i)‖ := by
    have hn := A.le_opNorm (b i)
    rw [b.orthonormal.1 i, mul_one] at hn
    exact angle_exp_of_square_eigenvector hA (b.orthonormal.1 i) (hEval i) (hn.trans hsmall)
  let P := {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = exp A ∧ p.length = r}
  let R := √(rotationSpeedSq A)
  have hLower (r : ℝ) (hr : r ∈ P) : R ≤ r := by
    obtain ⟨p, h0, h1, hp⟩ := hr
    have h := frame_angles_le_orthogonalCurve_length b p.hasDerivAt_value p.continuous_velocity
      p.unitary_value (show (0 : ℝ) ≤ 1 by norm_num)
    rw [h0, h1] at h
    change √((∑ i, (Real.arccos ⟪b i, exp A (b i)⟫_ℝ) ^ 2) / 2) ≤ p.length at h
    simp only [hAngles] at h
    rw [← twice_rotationSpeedSq_eq_sum b hA,
      show 2 * rotationSpeedSq A / 2 = rotationSpeedSq A by ring] at h
    exact h.trans_eq hp
  have hR : R ∈ P := by
    refine ⟨skewExpPath A hA, ?_, ?_, skewExpPath_length A hA⟩
    · change exp ((0 : ℝ) • A) = 1
      rw [zero_smul, exp_zero]
    · change exp ((1 : ℝ) • A) = exp A
      rw [one_smul]
  have hbdd : BddBelow P := ⟨R, fun r hr ↦ hLower r hr⟩
  exact le_antisymm (csInf_le hbdd hR) (le_csInf ⟨R, hR⟩ hLower)

end

end YauGap.Rotation
