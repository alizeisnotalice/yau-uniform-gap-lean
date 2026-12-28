module

public import YauGap.Rotation.ExponentialRepresentative
public import YauGap.Rotation.ExponentialHaar
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric NormedSpace Set
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]

local notation "S" => sphere (0 : F) 1

/-- The restriction of a linear isometry to the unit sphere. -/
def sphereIsometryMap (e : F ≃ₗᵢ[ℝ] F) (x : S) : S :=
  ⟨e x, by
    rw [mem_sphere, dist_zero_right, e.norm_map]
    simpa only [mem_sphere, dist_zero_right] using x.property⟩

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
@[simp]
theorem sphereIsometryMap_coe (e : F ≃ₗᵢ[ℝ] F) (x : S) :
    ((sphereIsometryMap e x : S) : F) = e x := rfl

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
theorem continuous_sphereIsometryMap (e : F ≃ₗᵢ[ℝ] F) :
    Continuous (sphereIsometryMap e) :=
  (e.continuous.comp continuous_subtypeVal).subtype_mk _

variable [MeasurableSpace F] [BorelSpace F]

omit [CompleteSpace F] in
/-- The normalized cone construction of the sphere measure is invariant under all
ambient linear isometries. -/
theorem measurePreserving_sphereIsometryMap (e : F ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereIsometryMap e) (volume : Measure F).toSphere volume.toSphere := by
  have hm := (continuous_sphereIsometryMap e).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  let C (s : Set S) : Set F := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  change volume (C (sphereIsometryMap e ⁻¹' s)) = volume (C s)
  have hC : e '' C (sphereIsometryMap e ⁻¹' s) = C s := by
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r, hr, e p, ⟨sphereIsometryMap e p, hp, rfl⟩, (e.map_smul r (p : F)).symm⟩
    · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
      let q := sphereIsometryMap e.symm p
      have hq : sphereIsometryMap e q = p := by
        apply Subtype.ext
        change e (e.symm (p : F)) = p
        exact e.apply_symm_apply _
      refine ⟨r • (q : F), ⟨r, hr, q, ⟨q, ?_, rfl⟩, rfl⟩, ?_⟩
      · change sphereIsometryMap e q ∈ s
        rwa [hq]
      · rw [e.map_smul]
        change r • ((sphereIsometryMap e q : S) : F) = _
        rw [hq]
  calc
    volume (C (sphereIsometryMap e ⁻¹' s)) =
        Measure.map e volume (e '' C (sphereIsometryMap e ⁻¹' s)) := by
      have he : MeasurableEmbedding (e : F → F) :=
        e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      rw [he.map_apply, preimage_image_eq _ e.injective]
    _ = volume (C s) := by rw [e.measurePreserving.map_eq, hC]

/-- Probability normalization of the round sphere measure. -/
def sphericalProbability (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : Measure (sphere (0 : F) 1) :=
  ((volume : Measure F).toSphere univ)⁻¹ • (volume : Measure F).toSphere

instance sphericalProbability_isProbability [Nontrivial F] :
    IsProbabilityMeasure (sphericalProbability F) where
  measure_univ := by
    have hne : (volume : Measure F).toSphere univ ≠ 0 :=
      measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure F))
    rw [sphericalProbability, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]

omit [CompleteSpace F] in
theorem measurePreserving_sphereIsometryMap_probability (e : F ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereIsometryMap e) (sphericalProbability F) (sphericalProbability F) := by
  have h := measurePreserving_sphereIsometryMap e
  refine ⟨h.measurable, ?_⟩
  rw [sphericalProbability, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

/-- The operator unitary group acts on the sphere by evaluation. -/
local instance sphereUnitaryAction : MulAction (unitary (F →L[ℝ] F)) S where
  smul U := sphereIsometryMap (Unitary.linearIsometryEquiv U)
  one_smul x := by apply Subtype.ext; rfl
  mul_smul U V x := by apply Subtype.ext; rfl

/-- The Haar evaluation pushforward is the round probability measure. -/
theorem haar_pushforward_eq_sphericalProbability [Nontrivial F] {μ : Measure (unitary (F →L[ℝ] F))}
    [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (y : S) {w : F} (hw : ‖w‖ = 1) (hyw : ⟪(y : F), w⟫_ℝ = 0) :
    μ.map (fun g : unitary (F →L[ℝ] F) ↦ g • y) = sphericalProbability F := by
  have hEval : Measurable (fun g : unitary (F →L[ℝ] F) ↦ g • y) :=
    ((continuous_subtypeVal.clm_apply continuous_const).subtype_mk _).measurable
  have hAction : Measurable (fun p : unitary (F →L[ℝ] F) × S ↦ p.1 • p.2) :=
    (((continuous_subtypeVal.comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).measurable
  have hInv (g : unitary (F →L[ℝ] F)) :
      MeasurePreserving (fun x : S ↦ g • x) (sphericalProbability F) (sphericalProbability F) :=
    measurePreserving_sphereIsometryMap_probability _
  have hTrans (x : S) : ∃ g : unitary (F →L[ℝ] F), g • y = x := by
    let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
    let g : unitary (F →L[ℝ] F) := ⟨sphereRepresentative y w x,
      exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr
        (sphereRepresentativeGenerator_skew (y : F) w (x : F)))⟩
    have hy : ‖(y : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using y.property
    have hx : ‖(x : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
    exact ⟨g, Subtype.ext (sphereRepresentative_apply (y : F) w (x : F) hy hw hx hyw)⟩
  exact (invariant_probability_eq_orbit_pushforward y hEval hAction hInv hTrans).symm

end

end YauGap.Rotation
