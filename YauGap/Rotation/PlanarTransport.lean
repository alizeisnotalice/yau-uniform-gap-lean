module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Great-circle arc starting at `y` with initial direction `w`. -/
def planarArc (y w : F) (s : ℝ) : F :=
  Real.cos s • y + Real.sin s • w

/-- Velocity of the great-circle arc. -/
def planarArcTangent (y w : F) (s : ℝ) : F :=
  (-Real.sin s) • y + Real.cos s • w

theorem hasDerivAt_planarArc (y w : F) (s : ℝ) :
    HasDerivAt (planarArc y w) (planarArcTangent y w s) s := by
  exact ((Real.hasDerivAt_cos s).smul_const y).add ((Real.hasDerivAt_sin s).smul_const w)

theorem hasDerivAt_planarArcTangent (y w : F) (s : ℝ) :
    HasDerivAt (planarArcTangent y w) (-planarArc y w s) s := by
  have h : HasDerivAt (fun t : ℝ ↦ (-Real.sin t) • y + Real.cos t • w)
      ((-Real.cos s) • y + (-Real.sin s) • w) s :=
    (((Real.hasDerivAt_sin s).neg).smul_const y).add ((Real.hasDerivAt_cos s).smul_const w)
  change HasDerivAt (fun t : ℝ ↦ (-Real.sin t) • y + Real.cos t • w) (-planarArc y w s) s
  rwa [planarArc, neg_add, ← neg_smul, ← neg_smul]

theorem norm_planarArc_eq_one {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) : ‖planarArc y w s‖ = 1 := by
  have h : ‖planarArc y w s‖ ^ 2 = 1 := by
    rw [planarArc, norm_add_sq_real, norm_smul, norm_smul, hy, hw, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hyw, mul_zero, mul_zero, mul_zero,
      add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith only [Real.sin_sq_add_cos_sq s]
  nlinarith only [h, norm_nonneg (planarArc y w s)]

theorem norm_planarArcTangent_eq_one {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) : ‖planarArcTangent y w s‖ = 1 := by
  have h : ‖planarArcTangent y w s‖ ^ 2 = 1 := by
    rw [planarArcTangent, norm_add_sq_real, norm_smul, norm_smul, hy, hw, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hyw, mul_zero, mul_zero, mul_zero,
      add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq,
      Real.sin_sq_add_cos_sq]
  nlinarith only [h, norm_nonneg (planarArcTangent y w s)]

theorem inner_planarArcTangent_planarArc_eq_zero {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (s : ℝ) : ⟪planarArcTangent y w s, planarArc y w s⟫_ℝ = 0 := by
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp only [planarArcTangent, planarArc, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hy, hw, one_pow, hyw, hwy]
  ring

/-- The planar rotation moves the in-plane tangent component and fixes the perpendicular part. -/
def planarTransport (y w z : F) (s : ℝ) : F :=
  (z - ⟪w, z⟫_ℝ • w) + ⟪w, z⟫_ℝ • planarArcTangent y w s

@[simp]
theorem planarTransport_zero (y w z : F) : planarTransport y w z 0 = z := by
  simp [planarTransport, planarArcTangent]

theorem hasDerivAt_planarTransport (y w z : F) (s : ℝ) :
    HasDerivAt (planarTransport y w z) ((-⟪w, z⟫_ℝ) • planarArc y w s) s := by
  have h : HasDerivAt (planarTransport y w z) (0 + ⟪w, z⟫_ℝ • (-planarArc y w s)) s :=
    (hasDerivAt_const (x := s) (c := z - ⟪w, z⟫_ℝ • w)).add
      ((hasDerivAt_planarArcTangent y w s).const_smul ⟪w, z⟫_ℝ)
  simpa only [zero_add, smul_neg, neg_smul] using h

theorem planarTransport_fixed {y w z : F} (hz : ⟪w, z⟫_ℝ = 0) (s : ℝ) :
    planarTransport y w z s = z := by simp [planarTransport, hz]

theorem inner_planarTransport_planarArc_eq_zero {y w z : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (hyz : ⟪y, z⟫_ℝ = 0) (s : ℝ) :
    ⟪planarTransport y w z s, planarArc y w s⟫_ℝ = 0 := by
  have hzy : ⟪z, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [planarTransport, inner_add_left, real_inner_smul_left,
    inner_planarArcTangent_planarArc_eq_zero hy hw hyw, mul_zero, add_zero, planarArc,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hzy, hwy, real_inner_self_eq_norm_sq, hw, one_pow, mul_one, mul_zero, sub_zero,
    real_inner_comm z w, sub_self, mul_zero, mul_zero, add_zero]

/-- Tangential projection of the ambient derivative is zero.

This is the parallel-transport equation for the induced connection on the unit sphere. -/
theorem planarTransport_zero_tangent_derivative {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (hyw : ⟪y, w⟫_ℝ = 0) (z : F) (s : ℝ) :
    let x := planarArc y w s
    let d := deriv (planarTransport y w z) s
    d - ⟪d, x⟫_ℝ • x = 0 := by
  dsimp only
  rw [(hasDerivAt_planarTransport y w z s).deriv, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_planarArc_eq_one hy hw hyw, one_pow, mul_one, sub_self]

end

end YauGap.Rotation
