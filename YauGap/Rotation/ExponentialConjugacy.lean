module

public import YauGap.Rotation.ExponentialOperatorDistance
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem conjugate_operator_toLinearMap (e : F ≃ₗᵢ[ℝ] H) (A : F →L[ℝ] F) :
    (e.conjStarAlgEquiv A).toLinearMap = e.toLinearEquiv.conj A.toLinearMap := by
  ext x
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem rotationSpeedSq_conjugate (e : F ≃ₗᵢ[ℝ] H) (A : F →L[ℝ] F) :
    rotationSpeedSq (e.conjStarAlgEquiv A) = rotationSpeedSq A := by
  rw [rotationSpeedSq, rotationSpeedSq]
  have h := conjugate_operator_toLinearMap e (A * A)
  change (e.conjStarAlgEquiv (A * A)).toLinearMap =
    e.toLinearEquiv.conj (A.toLinearMap * A.toLinearMap) at h
  rw [map_mul] at h
  change (e.conjStarAlgEquiv A).toLinearMap * (e.conjStarAlgEquiv A).toLinearMap = _ at h
  rw [h, LinearMap.trace_conj']

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem conjugate_mem_unitary (e : F ≃ₗᵢ[ℝ] H) {A : F →L[ℝ] F}
    (hA : A ∈ unitary (F →L[ℝ] F)) : e.conjStarAlgEquiv A ∈ unitary (H →L[ℝ] H) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp hA
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [← map_star, ← map_mul, h₁, map_one]
  · rw [← map_star, ← map_mul, h₂, map_one]

/-- The conjugate of a special-orthogonal path is a special-orthogonal path. -/
def SmoothRotationPath.conjugate (p : SmoothRotationPath F) (e : F ≃ₗᵢ[ℝ] H) :
    SmoothRotationPath H := by
  let L : (F →L[ℝ] F) →L[ℝ] (H →L[ℝ] H) :=
    e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  exact {
    value := fun s ↦ L (p.value s)
    velocity := fun s ↦ L (p.velocity s)
    hasDerivAt_value := fun s ↦ L.hasFDerivAt.comp_hasDerivAt s (p.hasDerivAt_value s)
    continuous_velocity := L.continuous.comp p.continuous_velocity
    unitary_value := fun s ↦ conjugate_mem_unitary e (p.unitary_value s)
    det_value := fun s ↦ by
      change LinearMap.det (e.conjStarAlgEquiv (p.value s)).toLinearMap = 1
      rw [conjugate_operator_toLinearMap, LinearEquiv.conj_apply, LinearMap.comp_assoc]
      exact (LinearMap.det_conj (p.value s).toLinearMap e.toLinearEquiv).trans (p.det_value s) }

theorem SmoothRotationPath.length_conjugate (p : SmoothRotationPath F) (e : F ≃ₗᵢ[ℝ] H) :
    (p.conjugate e).length = p.length := by
  unfold SmoothRotationPath.length orthogonalCurveSpeed
  congr 1
  funext s
  change √(rotationSpeedSq
    (star (e.conjStarAlgEquiv (p.value s)) * e.conjStarAlgEquiv (p.velocity s))) = _
  rw [← map_star, ← map_mul, rotationSpeedSq_conjugate]

/-- Conjugation by a linear isometry preserves the genuine group distance and the
existence of a special-orthogonal path from the identity. -/
theorem rotationOperatorDistance_conjugate (e : F ≃ₗᵢ[ℝ] H) (A : F →L[ℝ] F) :
    rotationOperatorDistance (e.conjStarAlgEquiv A) = rotationOperatorDistance A := by
  unfold rotationOperatorDistance
  congr 1
  ext r
  constructor
  · rintro ⟨p, h₀, h₁, hL⟩
    refine ⟨p.conjugate e.symm, ?_, ?_, (p.length_conjugate e.symm).trans hL⟩
    · change e.symm.conjStarAlgEquiv (p.value 0) = 1
      rw [h₀, map_one]
    · change e.symm.conjStarAlgEquiv (p.value 1) = A
      rw [h₁, ← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  · rintro ⟨p, h₀, h₁, hL⟩
    refine ⟨p.conjugate e, ?_, ?_, (p.length_conjugate e).trans hL⟩
    · change e.conjStarAlgEquiv (p.value 0) = 1
      rw [h₀, map_one]
    · exact congrArg e.conjStarAlgEquiv h₁

theorem has_rotationPath_conjugate_iff (e : F ≃ₗᵢ[ℝ] H) (A : F →L[ℝ] F) :
    (∃ p : SmoothRotationPath H, p.value 0 = 1 ∧ p.value 1 = e.conjStarAlgEquiv A) ↔
      ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = A := by
  constructor
  · rintro ⟨p, h₀, h₁⟩
    refine ⟨p.conjugate e.symm, ?_, ?_⟩
    · change e.symm.conjStarAlgEquiv (p.value 0) = 1
      rw [h₀, map_one]
    · change e.symm.conjStarAlgEquiv (p.value 1) = A
      rw [h₁, ← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  · rintro ⟨p, h₀, h₁⟩
    refine ⟨p.conjugate e, ?_, congrArg e.conjStarAlgEquiv h₁⟩
    change e.conjStarAlgEquiv (p.value 0) = 1
    rw [h₀, map_one]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem conjugate_planarGenerator (e : F ≃ₗᵢ[ℝ] H) (y w : F) :
    e.conjStarAlgEquiv (planarGenerator y w) = planarGenerator (e y) (e w) := by
  ext x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, planarGenerator_apply, planarGenerator_apply,
    map_sub, map_smul, map_smul]
  rw [← e.inner_map_map y (e.symm x), ← e.inner_map_map w (e.symm x), e.apply_symm_apply]

omit [FiniteDimensional ℝ H] in
theorem conjugate_exp (e : F ≃ₗᵢ[ℝ] H) (A : F →L[ℝ] F) :
    e.conjStarAlgEquiv (exp A) = exp (e.conjStarAlgEquiv A) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  exact map_exp e.conjStarAlgEquiv
    e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional A

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
/-- One can move any unit tangent direction to any other at the same base point
by an ambient linear isometry fixing the base point. -/
theorem exists_isometry_fix_base_map_tangent {y w v : F}
    (hwv : ‖w‖ = ‖v‖) (hyw : ⟪y, w⟫_ℝ = 0) (hyv : ⟪y, v⟫_ℝ = 0) :
    ∃ e : F ≃ₗᵢ[ℝ] F, e y = y ∧ e w = v := by
  let K := (ℝ ∙ (w - v))ᗮ
  have hy : y ∈ K := by
    change y ∈ (ℝ ∙ (w - v))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_right, hyw, hyv, sub_zero]
  exact ⟨K.reflection, Submodule.reflection_mem_subspace_eq_self hy, Submodule.reflection_sub hwv⟩

end

end YauGap.Rotation
