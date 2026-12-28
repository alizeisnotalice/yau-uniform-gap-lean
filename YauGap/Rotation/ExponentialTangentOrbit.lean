module

public import YauGap.Rotation.ExponentialSphericalKernel
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F]

local notation "T" y => (ℝ ∙ y)ᗮ
local notation "ST" y => sphere (0 : T y) 1

/-- A fixed-point orthogonal transformation restricts to an orthogonal
transformation of the full perpendicular tangent space. -/
def tangentStabilizerIsometry (y : F) (U : orthogonalStabilizer y) : (T y) ≃ₗᵢ[ℝ] (T y) := by
  let e := Unitary.linearIsometryEquiv U.1
  have he : e y = y := U.property
  have hei : e.symm y = y := (congrArg e.symm he).symm.trans (e.symm_apply_apply y)
  have hr (x : T y) : e (x : F) ∈ T y := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    calc
      ⟪y, e (x : F)⟫_ℝ = ⟪e y, e (x : F)⟫_ℝ := congrArg (fun a : F ↦ ⟪a, e (x : F)⟫_ℝ) he.symm
      _ = _ := (e.inner_map_map y (x : F)).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)
  have hi (x : T y) : e.symm (x : F) ∈ T y := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    calc
      ⟪y, e.symm (x : F)⟫_ℝ = ⟪e.symm y, e.symm (x : F)⟫_ℝ :=
        congrArg (fun a : F ↦ ⟪a, e.symm (x : F)⟫_ℝ) hei.symm
      _ = _ := (e.symm.inner_map_map y (x : F)).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)
  let A : (T y) →ₗᵢ[ℝ] (T y) :=
    ⟨(e.toLinearMap.comp (T y).subtype).codRestrict (T y) hr, fun x ↦ e.norm_map (x : F)⟩
  exact LinearIsometryEquiv.ofSurjective A (fun x ↦
    ⟨⟨e.symm (x : F), hi x⟩, Subtype.ext (e.apply_symm_apply (x : F))⟩)

omit [FiniteDimensional ℝ F] in
@[simp]
theorem tangentStabilizerIsometry_apply_coe (y : F) (U : orthogonalStabilizer y) (x : T y) :
    (tangentStabilizerIsometry y U x : F) = stabilizerValue y U x := rfl

/-- Action of the fixed-pole stabilizer on the transverse unit sphere. -/
def tangentStabilizerAction (y : F) (U : orthogonalStabilizer y) (w : ST y) : ST y :=
  sphereIsometryMap (tangentStabilizerIsometry y U) w

omit [FiniteDimensional ℝ F] in
@[simp]
theorem tangentStabilizerAction_apply_coe (y : F) (U : orthogonalStabilizer y) (w : ST y) :
    ((tangentStabilizerAction y U w : T y) : F) = stabilizerValue y U (w : T y) := rfl

@[instance_reducible]
private def tangentStabilizerMulAction (y : F) : MulAction (orthogonalStabilizer y) (ST y) where
  smul := tangentStabilizerAction y
  one_smul _ := Subtype.ext (Subtype.ext rfl)
  mul_smul _ _ _ := Subtype.ext (Subtype.ext rfl)

omit [FiniteDimensional ℝ F] in
theorem continuous_tangentStabilizerAction (y : F) :
    Continuous (fun p : orthogonalStabilizer y × ST y ↦ tangentStabilizerAction y p.1 p.2) := by
  exact ((((isometry_stabilizerValue y).continuous.comp continuous_fst).clm_apply
    ((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_snd)).subtype_mk _).subtype_mk _

omit [FiniteDimensional ℝ F] in
private theorem tangentStabilizerAction_transitive (y : F) (v w : ST y) :
    ∃ U : orthogonalStabilizer y, tangentStabilizerAction y U v = w := by
  have hv : ‖((v : T y) : F)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hw : ‖((w : T y) : F)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hyv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v : T y).property
  have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : T y).property
  obtain ⟨e, he, he'⟩ := exists_isometry_fix_base_map_tangent (hv.trans hw.symm) hyv hyw
  let U : orthogonalStabilizer y := ⟨Unitary.linearIsometryEquiv.symm e, by
    change (Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm e)) y = y
    rw [Unitary.linearIsometryEquiv.apply_symm_apply]
    exact he⟩
  refine ⟨U, Subtype.ext (Subtype.ext ?_)⟩
  change (Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm e)) (v : T y) = (w : T y)
  rw [Unitary.linearIsometryEquiv.apply_symm_apply]
  exact he'

/-- On compact stabilizers, left-invariant probability Haar is also right invariant,
by uniqueness applied to the right translate. -/
theorem orthogonalStabilizer_haar_rightInvariant (y : F) (ν : Measure (orthogonalStabilizer y))
    [IsHaarMeasure ν] [IsProbabilityMeasure ν] : IsMulRightInvariant ν := by
  constructor
  intro g
  let U : PositiveCompacts (orthogonalStabilizer y) := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν' := Measure.map (· * g) ν
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.mul_const g).aemeasurable).mpr inferInstance
  have hν' : haarMeasure U = ν' := (haarMeasure_eq_iff U ν').mpr measure_univ
  have hν : haarMeasure U = ν := (haarMeasure_eq_iff U ν).mpr measure_univ
  exact hν'.symm.trans hν

variable [MeasurableSpace F] [BorelSpace F]

/-- Haar rotation of any unit tangent induces the uniform probability measure
on the transverse sphere. -/
theorem tangentStabilizer_haar_pushforward (y : F) (v : ST y)
    (ν : Measure (orthogonalStabilizer y)) [IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    ν.map (fun U ↦ tangentStabilizerAction y U v) = sphericalProbability (T y) := by
  have : Nontrivial (T y) := ⟨⟨v, 0, by
    intro hv
    have hn := mem_sphere_zero_iff_norm.mp v.property
    simp [hv] at hn⟩⟩
  have : IsMulRightInvariant ν := orthogonalStabilizer_haar_rightInvariant y ν
  let := tangentStabilizerMulAction y
  exact (invariant_probability_eq_orbit_pushforward v
    (((continuous_tangentStabilizerAction y).comp (continuous_id.prodMk continuous_const)).measurable)
    (continuous_tangentStabilizerAction y).measurable
    (fun U ↦ measurePreserving_sphereIsometryMap_probability (tangentStabilizerIsometry y U))
    (tangentStabilizerAction_transitive y v)).symm

end

end YauGap.Rotation
