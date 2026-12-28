module

public import YauGap.Rotation.ExponentialConjugacy
public import YauGap.Rotation.ExponentialHaarKernel

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped NNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
/-- Conjugation carries one actual stabilizer onto the stabilizer of the image point. -/
def stabilizerConjugacy (e : F ≃ₗᵢ[ℝ] H) {y : F} {y' : H} (he : e y = y') :
    orthogonalStabilizer y ≃* orthogonalStabilizer y' where
  toFun U := ⟨⟨e.conjStarAlgEquiv (stabilizerValue y U), conjugate_mem_unitary e U.1.property⟩,
    by
      change e.conjStarAlgEquiv (stabilizerValue y U) y' = y'
      rw [← he, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply]
      exact congrArg e U.property⟩
  invFun V := ⟨⟨e.symm.conjStarAlgEquiv (stabilizerValue y' V), conjugate_mem_unitary e.symm V.1.property⟩,
    by
      change e.symm.conjStarAlgEquiv (stabilizerValue y' V) y = y
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm, he]
      exact (congrArg e.symm V.property).trans (by rw [← he, e.symm_apply_apply])⟩
  left_inv U := by
    apply (isometry_stabilizerValue _).injective
    change e.symm.conjStarAlgEquiv (e.conjStarAlgEquiv (stabilizerValue y U)) = _
    rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  right_inv V := by
    apply (isometry_stabilizerValue _).injective
    change e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv (stabilizerValue y' V)) = _
    rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.apply_symm_apply]
  map_mul' U V := by
    apply (isometry_stabilizerValue _).injective
    exact map_mul e.conjStarAlgEquiv (stabilizerValue y U) (stabilizerValue y V)

omit [FiniteDimensional ℝ H] in
theorem continuous_stabilizerConjugacy (e : F ≃ₗᵢ[ℝ] H) {y : F} {y' : H} (he : e y = y') :
    Continuous (stabilizerConjugacy e he) := by
  have h : Continuous (e.conjStarAlgEquiv : (F →L[ℝ] F) → (H →L[ℝ] H)) :=
    e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact ((h.comp (isometry_stabilizerValue y).continuous).subtype_mk _).subtype_mk _

theorem stabilizerConjugacy_measurableEmbedding (e : F ≃ₗᵢ[ℝ] H) {y : F} {y' : H} (he : e y = y') :
    MeasurableEmbedding (stabilizerConjugacy e he) := by
  let iso : orthogonalStabilizer y ≃ₜ orthogonalStabilizer y' :=
    { (stabilizerConjugacy e he).toEquiv with
      continuous_toFun := continuous_stabilizerConjugacy e he
      continuous_invFun :=
        continuous_stabilizerConjugacy e.symm ((congrArg e.symm he.symm).trans (e.symm_apply_apply y)) }
  exact iso.measurableEmbedding

theorem stabilizerConjugacy_measurePreserving (e : F ≃ₗᵢ[ℝ] H) {y : F} {y' : H}
    (he : e y = y') {μ : Measure (orthogonalStabilizer y)} {ν : Measure (orthogonalStabilizer y')}
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    MeasurePreserving (stabilizerConjugacy e he) μ ν :=
  (stabilizerConjugacy e he).toMonoidHom.measurePreserving
    (continuous_stabilizerConjugacy e he) (stabilizerConjugacy e he).surjective (by simp)

theorem shortRotationBall_conjugacy_preimage (e : F ≃ₗᵢ[ℝ] H) (t : ℝ) :
    (stabilizerConjugacy e (e.map_zero)) ⁻¹' shortRotationBall H t = shortRotationBall F t := by
  ext U
  change ((∃ p : SmoothRotationPath H, p.value 0 = 1 ∧
    p.value 1 = e.conjStarAlgEquiv (stabilizerValue 0 U)) ∧
      rotationOperatorDistance (e.conjStarAlgEquiv (stabilizerValue 0 U)) ≤ t) ↔
    ((∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = stabilizerValue 0 U) ∧
      rotationOperatorDistance (stabilizerValue 0 U) ≤ t)
  rw [has_rotationPath_conjugate_iff, rotationOperatorDistance_conjugate]

theorem shortFiberSection_conjugacy_preimage (e : F ≃ₗᵢ[ℝ] H) {y w : F} {y' w' : H}
    (hy : e y = y') (hw : e w = w') (t l : ℝ) :
    (stabilizerConjugacy e hy) ⁻¹' shortFiberSection y' w' t l = shortFiberSection y w t l := by
  ext U
  let A := exp (l • planarGenerator y w) * stabilizerValue y U
  have hA : stabilizerValue 0
      (planeRotation y' w' l * stabilizerInclusion y' (stabilizerConjugacy e hy U)) =
        e.conjStarAlgEquiv A := by
    change exp (l • planarGenerator y' w') * e.conjStarAlgEquiv (stabilizerValue y U) =
      e.conjStarAlgEquiv (exp (l • planarGenerator y w) * stabilizerValue y U)
    rw [map_mul, conjugate_exp, map_smul, conjugate_planarGenerator, hy, hw]
  change ((∃ p : SmoothRotationPath H, p.value 0 = 1 ∧ p.value 1 =
    stabilizerValue 0 (planeRotation y' w' l * stabilizerInclusion y' (stabilizerConjugacy e hy U))) ∧
      rotationOperatorDistance
        (stabilizerValue 0 (planeRotation y' w' l * stabilizerInclusion y' (stabilizerConjugacy e hy U))) ≤ t) ↔
    ((∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = A) ∧ rotationOperatorDistance A ≤ t)
  rw [hA, has_rotationPath_conjugate_iff, rotationOperatorDistance_conjugate]

/-- The scalar and angular Haar quantities agree after ambient conjugation, so a
comparison proved in one Euclidean model holds with the same constants. -/
theorem shortHaar_conjugacy (e : F ≃ₗᵢ[ℝ] H) {y w : F} {y' w' : H}
    (hy : e y = y') (hw : e w = w') {t l : ℝ}
    {μ : Measure (orthogonalStabilizer (0 : F))} {μ' : Measure (orthogonalStabilizer (0 : H))}
    {ν : Measure (orthogonalStabilizer y)} {ν' : Measure (orthogonalStabilizer y')}
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ'] [IsProbabilityMeasure μ']
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] [Measure.IsHaarMeasure ν'] [IsProbabilityMeasure ν']
    (hB : MeasurableSet (shortRotationBall H t)) (hS : MeasurableSet (shortFiberSection y' w' t l)) :
    shortHaarKernel μ ν w t l = shortHaarKernel μ' ν' w' t l ∧
      ∀ u z : F, shortHaarAngularAverage ν w t l u z = shortHaarAngularAverage ν' w' t l (e u) (e z) := by
  have hμ := stabilizerConjugacy_measurePreserving e e.map_zero (μ := μ) (ν := μ')
  have hν := stabilizerConjugacy_measurePreserving e hy (μ := ν) (ν := ν')
  have hPT := shortRotationBall_conjugacy_preimage e t
  have hPS := shortFiberSection_conjugacy_preimage e hy hw t l
  have hmB : μ (shortRotationBall F t) = μ' (shortRotationBall H t) := by
    rw [← hPT]
    exact hμ.measure_preimage hB.nullMeasurableSet
  have hmS : ν (shortFiberSection y w t l) = ν' (shortFiberSection y' w' t l) := by
    rw [← hPS]
    exact hν.measure_preimage hS.nullMeasurableSet
  refine ⟨by rw [shortHaarKernel, shortHaarKernel, hmB, hmS], ?_⟩
  intro u z
  let g (V : orthogonalStabilizer y') := 1 - ⟪e u, stabilizerValue y' V (e z)⟫_ℝ ^ 2
  have hg (U : orthogonalStabilizer y) :
      g (stabilizerConjugacy e hy U) = 1 - ⟪u, stabilizerValue y U z⟫_ℝ ^ 2 := by
    change 1 - ⟪e u, e.conjStarAlgEquiv (stabilizerValue y U) (e z)⟫_ℝ ^ 2 = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]
  have hI := hν.setIntegral_preimage_emb (stabilizerConjugacy_measurableEmbedding e hy) g
    (shortFiberSection y' w' t l)
  rw [hPS] at hI
  simp only [hg] at hI
  rw [shortHaarAngularAverage, shortHaarAngularAverage, hmS]
  exact congrArg (· / (ν' (shortFiberSection y' w' t l)).toReal) hI

end

end YauGap.Rotation
