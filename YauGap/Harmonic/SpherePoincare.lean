module

public import YauGap.Absorption
public import YauGap.Area.Integral
public import YauGap.Geometry.ReillyFlux
public import YauGap.Poincare.Surface
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Harmonic

variable {n : ℕ}

abbrev unitSphere (n : ℕ) : Set (E (n + 2)) := {x | ‖x‖ = 1}

abbrev sphereVolume (n : ℕ) : Measure (E (n + 2)) := Absorption.sphereMeasure n

theorem isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  simpa only [unitSphere, Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E (n + 2)) 1

/-- Realize the spherical volume as the induced area of a coordinate equator. -/
theorem exists_equator_isometry (n : ℕ) :
    ∃ i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2), i '' unitSphere n = equator (n + 1) := by
  let W : Submodule ℝ (E ((n + 1) + 2)) :=
    (ℝ ∙ EuclideanSpace.basisFun (Fin ((n + 1) + 2)) ℝ 0)ᗮ
  let : Fact (Module.finrank ℝ (E ((n + 1) + 2)) = (n + 2) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hW : Module.finrank ℝ W = n + 2 := by
    apply Submodule.finrank_orthogonal_span_singleton
    exact (EuclideanSpace.basisFun (Fin ((n + 1) + 2)) ℝ).toBasis.ne_zero 0
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2) := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨i, ?_⟩
  change i '' unitSphere n = hyperplaneSphere W
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(b.repr.symm x).property, (i.norm_map x).trans hx⟩
  · intro hy
    change y ∈ W ∧ ‖y‖ = 1 at hy
    let w : W := ⟨y, hy.1⟩
    refine ⟨b.repr w, (b.repr.norm_map w).trans hy.2, ?_⟩
    change (b.repr.symm (b.repr w)).val = y
    rw [b.repr.symm_apply_apply]

theorem map_sphereVolume {i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2)}
    (hi : i '' unitSphere n = equator (n + 1)) :
    (sphereVolume n).map i = surfaceMeasure (equator (n + 1)) := by
  ext B hB
  rw [Measure.map_apply i.continuous.measurable hB]
  change ((μHE[n + 1] : Measure (E (n + 2))).restrict (unitSphere n)) (i ⁻¹' B) =
    ((μHE[n + 1] : Measure (E ((n + 1) + 2))).restrict (equator (n + 1))) B
  rw [Measure.restrict_apply (hB.preimage i.continuous.measurable),
    Measure.restrict_apply hB, ← i.isometry.euclideanHausdorffMeasure_image,
    image_preimage_inter, hi]

theorem finite_sphereVolume (n : ℕ) : IsFiniteMeasure (sphereVolume n) := by
  obtain ⟨i, hi⟩ := exists_equator_isometry n
  have hM := hypersurface_equator (n + 1) (Nat.succ_pos n)
  let : IsFiniteMeasure (surfaceMeasure (equator (n + 1))) :=
    surfaceMeasure_finite hM.1 hM.2.2.2.1
  constructor
  rw [← preimage_univ (f := (i : E (n + 2) → E ((n + 1) + 2))),
    ← Measure.map_apply i.continuous.measurable MeasurableSet.univ, map_sphereVolume hi]
  exact measure_lt_top _ _

theorem adjoint_isometry_apply (i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2)) (x : E (n + 2)) :
    i.toContinuousLinearMap.adjoint (i x) = x :=
  DFunLike.congr_fun i.adjoint_comp_self x

theorem sphereVolume_pos_of_mem_open {O : Set (E (n + 2))} (hO : IsOpen O)
    {x : E (n + 2)} (hx : x ∈ unitSphere n) (hxO : x ∈ O) : 0 < sphereVolume n O := by
  obtain ⟨i, hi⟩ := exists_equator_isometry n
  have hM := hypersurface_equator (n + 1) (Nat.succ_pos n)
  let B := i.toContinuousLinearMap.adjoint ⁻¹' O
  have hB : IsOpen B := hO.preimage i.toContinuousLinearMap.adjoint.continuous
  have hxB : i x ∈ B := by change i.toContinuousLinearMap.adjoint (i x) ∈ O; rwa [adjoint_isometry_apply]
  have hxM : i x ∈ equator (n + 1) := hi.subset ⟨x, hx, rfl⟩
  have hpos := surfaceMeasure_pos_of_mem_open hM.2.2.2.1 hB hxM hxB
  have heq : i ⁻¹' B = O := by
    ext y
    change i.toContinuousLinearMap.adjoint (i y) ∈ O ↔ y ∈ O
    rw [adjoint_isometry_apply]
  rwa [← map_sphereVolume hi, Measure.map_apply i.continuous.measurable hB.measurableSet, heq] at hpos

theorem integrable_sphereVolume_of_continuous {F : Type*} [NormedAddCommGroup F]
    {g : E (n + 2) → F} (hg : Continuous g) : Integrable g (sphereVolume n) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have h := hg.continuousOn.integrableOn_compact (μ := sphereVolume n) (isCompact_unitSphere n)
  change Integrable g ((sphereVolume n).restrict (unitSphere n)) at h
  simpa only [Absorption.sphereMeasure, unitSphere, Measure.restrict_restrict_of_subset Subset.rfl] using h

theorem continuous_roundGradient {f : E (n + 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (Geometry.roundGradient f) := by
  have h : Continuous (gradient f) :=
    (toDual ℝ (E (n + 2))).symm.continuous.comp (hf.continuous_fderiv (by simp))
  exact h.sub ((h.inner (𝕜 := ℝ) continuous_id).smul continuous_id)

private theorem gradient_comp_adjoint (i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2))
    {f : E (n + 2) → ℝ} {x : E (n + 2)} (hf : DifferentiableAt ℝ f x) :
    gradient (f ∘ i.toContinuousLinearMap.adjoint) (i x) = i (gradient f x) := by
  have hd : DifferentiableAt ℝ f (i.toContinuousLinearMap.adjoint (i x)) := by
    simpa only [adjoint_isometry_apply] using hf
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, fderiv_comp _ hd i.toContinuousLinearMap.adjoint.differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, adjoint_isometry_apply,
    ← inner_gradient_left]
  exact ContinuousLinearMap.adjoint_inner_right i.toContinuousLinearMap (gradient f x) y

theorem norm_surfaceGradient_equator_le
    {i : E (n + 2) →ₗᵢ[ℝ] E ((n + 1) + 2)} (hi : i '' unitSphere n = equator (n + 1))
    {f : E (n + 2) → ℝ} {x : E (n + 2)} (hf : DifferentiableAt ℝ f x) (hx : x ∈ unitSphere n) :
    ‖surfaceGradient (equator (n + 1)) (f ∘ i.toContinuousLinearMap.adjoint) (i x)‖ ≤
      ‖Geometry.roundGradient f x‖ := by
  have hM := hypersurface_equator (n + 1) (Nat.succ_pos n)
  obtain ⟨V, Y, hY, z, hz, hzi⟩ := hM.2.2.2.1 (i x) (hi.subset ⟨x, hx, rfl⟩)
  have hs : ∀ᶠ w in 𝓝 z, ‖Y w‖ = 1 := by
    filter_upwards [hY.1.mem_nhds hz] with w hw
    exact hM.2.2.1 _ (Area.patch_image_subset hY Subset.rfl ⟨w, hw, rfl⟩)
  have hzero : tangent Y z (i x) = 0 := by
    rw [← hzi]
    exact Geometry.tangentProjection_position_eq_zero
      ((hY.2.1.contDiffAt (hY.1.mem_nhds hz)).differentiableAt (by simp)) hs
  have hpr := surfaceTangent_eq_chart hY hz
  rw [hzi] at hpr
  rw [surfaceGradient, hpr, gradient_comp_adjoint i hf]
  calc
    ‖tangent Y z (i (gradient f x))‖ = ‖tangent Y z (i (Geometry.roundGradient f x))‖ := by
      rw [Geometry.roundGradient, Geometry.roundProjection, map_sub, map_smul, map_sub,
        map_smul, hzero, smul_zero, sub_zero]
    _ ≤ ‖i (Geometry.roundGradient f x)‖ := Submodule.norm_starProjection_apply_le _ _
    _ = ‖Geometry.roundGradient f x‖ := i.norm_map _

/-- A uniform Poincaré constant on the fixed round sphere, in its actual Hausdorff volume. -/
theorem sphere_poincare (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ,
    ContDiff ℝ ∞ f → (∫ x, f x ∂sphereVolume n) = 0 →
      (∫ x, (f x) ^ 2 ∂sphereVolume n) ≤ C * ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sphereVolume n := by
  obtain ⟨i, hi⟩ := exists_equator_isometry n
  have hM := hypersurface_equator (n + 1) (Nat.succ_pos n)
  obtain ⟨C, hC, hP⟩ := surface_poincare hM
  refine ⟨C, hC, fun f hf hmean => ?_⟩
  let F := f ∘ i.toContinuousLinearMap.adjoint
  have hF : ContDiff ℝ ∞ F := hf.comp i.toContinuousLinearMap.adjoint.contDiff
  have hmap := map_sphereVolume hi
  have hmeanF : (∫ y, F y ∂surfaceMeasure (equator (n + 1))) = 0 := by
    rw [← hmap, integral_map i.continuous.measurable.aemeasurable hF.continuous.aestronglyMeasurable]
    simpa only [F, Function.comp_apply, adjoint_isometry_apply] using hmean
  have hmass : surfaceMass (equator (n + 1)) F = ∫ x, (f x) ^ 2 ∂sphereVolume n := by
    have hF₂ : Continuous (fun y => (F y) ^ 2) := hF.continuous.pow 2
    rw [surfaceMass, ← hmap, integral_map i.continuous.measurable.aemeasurable hF₂.aestronglyMeasurable]
    simp only [F, Function.comp_apply, adjoint_isometry_apply]
  have henergy : dirichletEnergy (equator (n + 1)) F ≤
      ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sphereVolume n := by
    have hiF := integrable_surfaceGradient_sq hM (hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    rw [← hmap] at hiF
    rw [dirichletEnergy, ← hmap, integral_map i.continuous.measurable.aemeasurable hiF.aestronglyMeasurable]
    have hfI := integrable_sphereVolume_of_continuous
      ((continuous_roundGradient (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).norm.pow 2)
    have hFI := (integrable_map_measure hiF.aestronglyMeasurable i.continuous.measurable.aemeasurable).1 hiF
    refine integral_mono_ae hFI hfI ?_
    have hAE : ∀ᵐ x ∂sphereVolume n, x ∈ unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards [hAE] with x hx
    gcongr
    exact norm_surfaceGradient_equator_le hi (hf.contDiffAt.differentiableAt (by simp)) hx
  rw [← hmass]
  exact (hP F hF hmeanF).trans (mul_le_mul_of_nonneg_left henergy hC.le)

end YauGap.Harmonic
