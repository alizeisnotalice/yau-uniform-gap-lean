module

public import YauGap.Rotation.ExponentialFiberSection
public import YauGap.Rotation.ExponentialSphereHaar

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local notation "S" => sphere (0 : F) 1
local notation "G" => orthogonalStabilizer (0 : F)

/-- The action of the full orthogonal group on the round sphere. -/
local instance rotationSphereAction : MulAction G S where
  smul U := sphereIsometryMap (Unitary.linearIsometryEquiv U.1)
  one_smul x := by apply Subtype.ext; rfl
  mul_smul _ _ _ := by apply Subtype.ext; rfl

def rotationEvaluation (y : S) (U : G) : S := U • y

omit [FiniteDimensional ℝ F] in
theorem measurable_rotationEvaluation (y : S) : Measurable (rotationEvaluation y) :=
  ((isometry_stabilizerValue (0 : F)).continuous.clm_apply continuous_const).subtype_mk _ |>.measurable

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem measurable_stabilizerInclusion (y : F) : Measurable (stabilizerInclusion y) := by
  apply Continuous.measurable
  exact (continuous_subtypeVal.subtype_mk _)

def sphericalRotationRepresentative (y : S) (w : F) (x : S) : G := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  let U := sphereRepresentative (y : F) w (x : F)
  have hU : U ∈ unitary (F →L[ℝ] F) :=
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr
      (sphereRepresentativeGenerator_skew (y : F) w (x : F)))
  exact ⟨⟨U, hU⟩, map_zero U⟩

theorem measurable_sphericalRotationRepresentative (y : S) (w : F) :
    Measurable (sphericalRotationRepresentative y w) := by
  exact (((measurable_sphereRepresentative (y : F) w).comp measurable_subtypeVal).subtype_mk).subtype_mk

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem rotationEvaluation_sphericalRotationRepresentative (y : S) {w : F}
    (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0) (x : S) :
    rotationEvaluation y (sphericalRotationRepresentative y w x) = x := by
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hx : ‖(x : F)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  exact Subtype.ext (sphereRepresentative_apply (y : F) w (x : F) hy hw hx hyw)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem exists_spherical_stabilizer_factor (y : S) {w : F}
    (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0) (U : G) :
    ∃ V : orthogonalStabilizer (y : F),
      U = sphericalRotationRepresentative y w (rotationEvaluation y U) * stabilizerInclusion (y : F) V := by
  let R := sphericalRotationRepresentative y w (rotationEvaluation y U)
  let W : unitary (F →L[ℝ] F) := R.1⁻¹ * U.1
  have h : (stabilizerValue 0 R) (y : F) = (stabilizerValue 0 U) (y : F) := by
    exact congrArg Subtype.val (rotationEvaluation_sphericalRotationRepresentative y hw hyw
      (rotationEvaluation y U))
  have hW : (W : F →L[ℝ] F) (y : F) = y := by
    change (star (stabilizerValue 0 R)) ((stabilizerValue 0 U) (y : F)) = (y : F)
    rw [← h]
    exact congrArg (fun T : F →L[ℝ] F ↦ T (y : F)) (Unitary.mem_iff.mp R.1.property).1
  refine ⟨⟨W, hW⟩, ?_⟩
  apply Subtype.ext
  change U.1 = R.1 * (R.1⁻¹ * U.1)
  simp

/-- Pushforward to the actual round probability measure, for the ambient group used
by the short rotation-ball construction. -/
theorem rotationEvaluation_haar_map [Nontrivial F] (y : S) {w : F}
    (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ] :
    μ.map (rotationEvaluation y) = sphericalProbability F := by
  have hAction : Measurable (fun p : G × S ↦ p.1 • p.2) :=
    ((((isometry_stabilizerValue (0 : F)).continuous.comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).measurable
  have hInv (U : G) :
      MeasurePreserving (fun x : S ↦ U • x) (sphericalProbability F) (sphericalProbability F) :=
    measurePreserving_sphereIsometryMap_probability _
  have hTrans (x : S) : ∃ a : G, a • y = x :=
    ⟨sphericalRotationRepresentative y w x, rotationEvaluation_sphericalRotationRepresentative y hw hyw x⟩
  exact (invariant_probability_eq_orbit_pushforward y (measurable_rotationEvaluation y)
    hAction hInv hTrans).symm

/-- Disintegration of ambient Haar probability into the actual round probability
and probability Haar measure on each translated stabilizer. -/
theorem lintegral_rotation_haar [Nontrivial F] (y : S) {w : F}
    (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν : Measure (orthogonalStabilizer (y : F))} [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f U ∂μ) = ∫⁻ x : S, (∫⁻ V, f (sphericalRotationRepresentative y w x *
      stabilizerInclusion (y : F) V) ∂ν) ∂sphericalProbability F := by
  rw [← rotationEvaluation_haar_map y hw hyw (μ := μ)]
  exact lintegral_coset_disintegration (measurable_stabilizerInclusion (y : F))
    (measurable_rotationEvaluation y) (measurable_sphericalRotationRepresentative y w)
    (exists_spherical_stabilizer_factor y hw hyw) hf

/-- Insertion of the exact rotation-ball indicator into Haar disintegration. -/
theorem lintegral_short_rotation_haar [Nontrivial F] (y : S) {w : F}
    (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν : Measure (orthogonalStabilizer (y : F))} [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] {f : G → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (hB : MeasurableSet (shortRotationBall F t)) :
    (∫⁻ U in shortRotationBall F t, f U ∂μ) =
      ∫⁻ x : S, (∫⁻ V in (fun V ↦ sphericalRotationRepresentative y w x *
        stabilizerInclusion (y : F) V) ⁻¹' shortRotationBall F t,
        f (sphericalRotationRepresentative y w x * stabilizerInclusion (y : F) V) ∂ν)
          ∂sphericalProbability F := by
  rw [← lintegral_indicator hB, lintegral_rotation_haar y hw hyw (μ := μ) (ν := ν) (hf.indicator hB)]
  apply lintegral_congr
  intro x
  let H (V : orthogonalStabilizer (y : F)) :=
    sphericalRotationRepresentative y w x * stabilizerInclusion (y : F) V
  have hH : Measurable H := measurable_const.mul (measurable_stabilizerInclusion (y : F))
  rw [← lintegral_indicator (hH hB)]
  apply lintegral_congr
  intro V
  change (shortRotationBall F t).indicator f (H V) =
    (H ⁻¹' shortRotationBall F t).indicator (fun V ↦ f (H V)) V
  by_cases hV : H V ∈ shortRotationBall F t
  · rw [indicator_of_mem hV, indicator_of_mem (show V ∈ H ⁻¹' shortRotationBall F t from hV)]
  · rw [indicator_of_notMem hV,
      indicator_of_notMem (show V ∉ H ⁻¹' shortRotationBall F t from hV)]

end

end YauGap.Rotation
