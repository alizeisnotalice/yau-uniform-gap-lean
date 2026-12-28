module

public import YauGap.Hodge.AmbientDivergence

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The orthogonal projection onto the tangent plane at a unit point. -/
def sphereTangentProjection (q : LocalAmbient n) : LocalAmbient n →L[ℝ] LocalAmbient n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ q).smulRight q

theorem sphereTangentProjection_apply (q w : LocalAmbient n) :
    sphereTangentProjection q w = w - ⟪q, w⟫_ℝ • q := rfl

/-- The covariant derivative of a spherical vector field from its zero-homogeneous
tangent extension. Its argument in the radial direction vanishes. -/
def covariantDerivative (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    LocalAmbient n →L[ℝ] LocalAmbient n :=
  (sphereTangentProjection q).comp (fderiv ℝ (radialTangentField V) q)

theorem covariantDerivative_position (V : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    covariantDerivative V q q = 0 := by
  change sphereTangentProjection q (fderiv ℝ (radialTangentField V) q q) = 0
  rw [fderiv_radialTangentField_self, map_zero]

theorem covariantDerivative_tangent_component (V : LocalAmbient n → LocalAmbient n)
    {q z : LocalAmbient n} (hz : ⟪q, z⟫_ℝ = 0) (w : LocalAmbient n) :
    ⟪z, covariantDerivative V q w⟫_ℝ = ⟪z, fderiv ℝ (radialTangentField V) q w⟫_ℝ := by
  change ⟪z, sphereTangentProjection q (fderiv ℝ (radialTangentField V) q w)⟫_ℝ = _
  rw [sphereTangentProjection_apply, inner_sub_right, real_inner_smul_right, real_inner_comm q z,
    hz, mul_zero, sub_zero]

theorem trace_covariantDerivative_comp_self (V : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) :
    traceCLM n ((covariantDerivative V q).comp (covariantDerivative V q)) =
      traceCLM n ((fderiv ℝ (radialTangentField V) q).comp (fderiv ℝ (radialTangentField V) q)) := by
  let P := sphereTangentProjection q
  let D := fderiv ℝ (radialTangentField V) q
  have hDP : D.comp P = D := by
    apply ContinuousLinearMap.ext
    intro w
    change D (sphereTangentProjection q w) = D w
    rw [sphereTangentProjection_apply, map_sub, map_smul,
      show D q = 0 from fderiv_radialTangentField_self V q, smul_zero, sub_zero]
  have hMiddle : (P.comp D).comp (P.comp D) = P.comp (D.comp D) := by
    apply ContinuousLinearMap.ext
    intro w
    change P (D (P (D w))) = P (D (D w))
    exact congrArg P (DFunLike.congr_fun hDP (D w))
  have hLast : (D.comp D).comp P = D.comp D := by
    apply ContinuousLinearMap.ext
    intro w
    change D (D (P w)) = D (D w)
    exact congrArg D (DFunLike.congr_fun hDP w)
  change traceCLM n ((P.comp D).comp (P.comp D)) = traceCLM n (D.comp D)
  rw [hMiddle]
  calc
    traceCLM n (P.comp (D.comp D)) = traceCLM n ((D.comp D).comp P) := by
      simp only [traceCLM_apply, ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.trace_comp_comm' (D.comp D).toLinearMap P.toLinearMap
    _ = traceCLM n (D.comp D) := congrArg (traceCLM n) hLast

/-- Squared Hilbert–Schmidt norm, evaluated in the canonical orthonormal basis. -/
def tensorNormSquared (T : LocalAmbient n →L[ℝ] LocalAmbient n) : ℝ :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ⟪coordinateVector i, T (coordinateVector j)⟫_ℝ ^ 2

/-- Squared two-form norm. The factor one half accounts for the two orders of
each pair of orthonormal basis vectors. -/
def alternatingNormSquared (T : LocalAmbient n →L[ℝ] LocalAmbient n) : ℝ :=
  1 / 2 * ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
    (⟪coordinateVector i, T (coordinateVector j)⟫_ℝ -
      ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ) ^ 2

theorem tensorNormSquared_nonneg (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    0 ≤ tensorNormSquared T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem alternatingNormSquared_nonneg (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    0 ≤ alternatingNormSquared T :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem traceCLM_comp_self_eq_sum (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    traceCLM n (T.comp T) = ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      ⟪coordinateVector i, T (coordinateVector j)⟫_ℝ *
        ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ e]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪e i, T (T (e i))⟫_ℝ = ∑ j : Fin (n + 2), ⟪e i, T (e j)⟫_ℝ * ⟪e j, T (e i)⟫_ℝ
  have hi : T (T (e i)) = ∑ j : Fin (n + 2), ⟪e j, T (e i)⟫_ℝ • T (e j) := by
    calc
      T (T (e i)) = T (∑ j, ⟪e j, T (e i)⟫_ℝ • e j) := congrArg T (e.sum_repr' (T (e i))).symm
      _ = _ := by simp [map_sum, map_smul]
  rw [hi, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, mul_comm]

theorem alternatingNormSquared_eq (T : LocalAmbient n →L[ℝ] LocalAmbient n) :
    alternatingNormSquared T = tensorNormSquared T - traceCLM n (T.comp T) := by
  unfold alternatingNormSquared tensorNormSquared
  rw [traceCLM_comp_self_eq_sum]
  let t : Fin (n + 2) → Fin (n + 2) → ℝ := fun i j =>
    ⟪coordinateVector i, T (coordinateVector j)⟫_ℝ
  change (1 / 2 : ℝ) * (∑ i, ∑ j, (t i j - t j i) ^ 2) =
    (∑ i, ∑ j, t i j ^ 2) - ∑ i, ∑ j, t i j * t j i
  have h (i j : Fin (n + 2)) :
      (t i j - t j i) ^ 2 = t i j ^ 2 + t j i ^ 2 - 2 * (t i j * t j i) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ i, ∑ j, t j i ^ 2) = ∑ i, ∑ j, t i j ^ 2 from Finset.sum_comm]
  ring

end

end YauGap.Hodge
