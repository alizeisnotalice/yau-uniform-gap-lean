module

public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open scoped InnerProductSpace

namespace YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Tangent projection on the unit sphere, extended polynomially off the sphere. -/
def roundProjection (x w : F) : F := w - ⟪w, x⟫_ℝ • x

theorem inner_roundProjection_eq_zero {x : F} (hx : ‖x‖ = 1) (w : F) :
    ⟪x, roundProjection x w⟫_ℝ = 0 := by
  rw [roundProjection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx, one_pow, mul_one, real_inner_comm x w, sub_self]

theorem roundProjection_of_tangent {x w : F} (hw : ⟪w, x⟫_ℝ = 0) :
    roundProjection x w = w := by
  rw [roundProjection, hw, zero_smul, sub_zero]

/-- Differential of the tangent projection as its base varies and the projected vector is fixed. -/
def roundProjectionDerivative (x w : F) : F →L[ℝ] F :=
  -(⟪w, x⟫_ℝ • ContinuousLinearMap.id ℝ F + (innerSL ℝ w).smulRight x)

@[simp]
theorem roundProjectionDerivative_apply (x w u : F) :
    roundProjectionDerivative x w u = -(⟪w, x⟫_ℝ • u + ⟪w, u⟫_ℝ • x) := rfl

theorem hasFDerivAt_roundProjection (x w : F) :
    HasFDerivAt (fun y => roundProjection y w) (roundProjectionDerivative x w) x := by
  have h := ((innerSL ℝ w).hasFDerivAt (x := x)).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have hp := (hasFDerivAt_const (𝕜 := ℝ) w x).sub h
  have heq : (fun _ : F => w) - (⇑(innerSL ℝ w)) • id = fun y => roundProjection y w := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply', roundProjection, id_eq, innerSL_apply_apply]
  rw [heq] at hp
  simpa only [roundProjectionDerivative, zero_sub, id_eq, innerSL_apply_apply] using hp

theorem roundProjectionDerivative_normal {x u : F} (hx : ‖x‖ = 1) (hu : ⟪x, u⟫_ℝ = 0)
    (a : ℝ) : roundProjectionDerivative x (a • x) u = (-a) • u := by
  rw [roundProjectionDerivative_apply, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one, hu, mul_zero, zero_smul, add_zero, neg_smul]

/-- On tangent vectors, the commutator of projection derivatives has the round curvature form. -/
theorem roundProjectionDerivative_commutator {x u v w : F} (hx : ‖x‖ = 1)
    (hu : ⟪x, u⟫_ℝ = 0) (hv : ⟪x, v⟫_ℝ = 0) (hw : ⟪w, x⟫_ℝ = 0) :
    roundProjectionDerivative x (roundProjectionDerivative x w v) u -
      roundProjectionDerivative x (roundProjectionDerivative x w u) v =
        ⟪w, v⟫_ℝ • u - ⟪w, u⟫_ℝ • v := by
  have ht (z : F) : roundProjectionDerivative x w z = (-⟪w, z⟫_ℝ) • x := by
    rw [roundProjectionDerivative_apply, hw, zero_smul, zero_add, neg_smul]
  rw [ht u, ht v, roundProjectionDerivative_normal hx hu, roundProjectionDerivative_normal hx hv,
    neg_neg, neg_neg]

end

end YauGap.Geometry
