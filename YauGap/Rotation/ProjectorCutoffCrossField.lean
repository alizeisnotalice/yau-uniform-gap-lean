module

public import YauGap.Geometry.ReillyDivergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace YauGap.Rotation

open YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Ambient representative of the tangent field used in the discarded-union
cross term. -/
def projectorCutoffCrossField (V ψ : F → ℝ) (x : F) : F :=
  V x • sphereProjectedGradient ψ x

/-- The tangent test on the unit sphere has an ambient first derivative with
the same radius losses as the product of the multiplier and the cutoff
gradient. The derivative of the projection contributes a first-order term. -/
theorem projector_cutoff_cross_field_bounds {V ψ : F → ℝ} {x : F}
    (hx : ‖x‖ = 1) (hV : DifferentiableAt ℝ V x) (hψ : ContDiffAt ℝ 2 ψ x) :
    ‖projectorCutoffCrossField V ψ x‖ ≤ 2 * |V x| * ‖fderiv ℝ ψ x‖ ∧
    ‖fderiv ℝ (projectorCutoffCrossField V ψ) x‖ ≤
      2 * ‖fderiv ℝ V x‖ * ‖fderiv ℝ ψ x‖ +
        2 * |V x| * (‖fderiv ℝ (fderiv ℝ ψ) x‖ + ‖fderiv ℝ ψ x‖) := by
  let L : StrongDual ℝ F →L[ℝ] F :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let a := gradient ψ
  let A := L.comp (fderiv ℝ (fderiv ℝ ψ) x)
  let c (y : F) := ⟪a y, y⟫_ℝ
  let W := sphereProjectedGradient ψ
  have ha : HasFDerivAt a A x :=
    L.hasFDerivAt.comp x ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have haN : ‖a x‖ = ‖fderiv ℝ ψ x‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map _
  have hA (v : F) : ‖A v‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ * ‖v‖ := by
    change ‖(InnerProductSpace.toDual ℝ F).symm (fderiv ℝ (fderiv ℝ ψ) x v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_opNorm _ _
  have hX := hasFDerivAt_id (𝕜 := ℝ) x
  have hc : HasFDerivAt c ((fderivInnerCLM ℝ (a x, x)).comp (A.prod (ContinuousLinearMap.id ℝ F))) x :=
    ha.inner ℝ hX
  have hC (v : F) : (fderiv ℝ c x) v = ⟪a x, v⟫_ℝ + ⟪A v, x⟫_ℝ := by
    rw [hc.fderiv]
    rfl
  have hCN : ‖fderiv ℝ c x‖ ≤ ‖a x‖ + ‖fderiv ℝ (fderiv ℝ ψ) x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hC, Real.norm_eq_abs]
    calc
      _ ≤ |⟪a x, v⟫_ℝ| + |⟪A v, x⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖a x‖ * ‖v‖ + ‖A v‖ * ‖x‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ _ := by rw [hx, mul_one, add_mul]; exact add_le_add le_rfl (hA v)
  have hcN : |c x| ≤ ‖a x‖ := by
    simpa only [hx, mul_one, c] using abs_real_inner_le_norm (a x) x
  have hW : HasFDerivAt W (A - (c x • ContinuousLinearMap.id ℝ F + (fderiv ℝ c x).smulRight x)) x := by
    exact ha.sub (hc.differentiableAt.hasFDerivAt.smul hX)
  have hWN : ‖W x‖ ≤ 2 * ‖a x‖ := by
    change ‖a x - c x • x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hx, mul_one]
    linarith only [hcN]
  have hWD : ‖fderiv ℝ W x‖ ≤ 2 * (‖fderiv ℝ (fderiv ℝ ψ) x‖ + ‖a x‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hW.fderiv]
    change ‖A v - (c x • v + (fderiv ℝ c x) v • x)‖ ≤ _
    calc
      _ ≤ ‖A v‖ + ‖c x • v‖ + ‖(fderiv ℝ c x) v • x‖ := by
        exact (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq (add_assoc _ _ _).symm)
      _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ * ‖v‖ + ‖a x‖ * ‖v‖ +
          (‖a x‖ + ‖fderiv ℝ (fderiv ℝ ψ) x‖) * ‖v‖ := by
        rw [norm_smul, norm_smul, hx, mul_one, Real.norm_eq_abs (c x)]
        exact add_le_add (add_le_add (hA v) (mul_le_mul_of_nonneg_right hcN (norm_nonneg _)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hCN (norm_nonneg _)))
      _ = _ := by ring
  constructor
  · rw [projectorCutoffCrossField, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hWN (abs_nonneg _)).trans_eq (by rw [haN]; ring)
  · rw [show fderiv ℝ (projectorCutoffCrossField V ψ) x =
        V x • fderiv ℝ W x + (fderiv ℝ V x).smulRight (W x) from
      (hV.hasFDerivAt.smul hW.differentiableAt.hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    exact (add_le_add (mul_le_mul_of_nonneg_left hWD (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hWN (norm_nonneg _))).trans_eq (by rw [haN]; ring)

end

end YauGap.Rotation
