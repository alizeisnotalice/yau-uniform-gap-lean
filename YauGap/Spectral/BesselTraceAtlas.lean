module

public import YauGap.Sampling.VolumeSphereChartTransfer
public import YauGap.Spectral.BesselTraceAngular
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open Function MeasureTheory Metric Set
open scoped InnerProductSpace NNReal

namespace YauGap.Spectral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The closed coordinate disk sits inside the uniformly Lipschitz half
disk of the spherical graph. -/
noncomputable abbrev BesselTraceDisk (x : BesselTraceSphere F) :=
  closedBall (0 : ((ℝ ∙ (x : F))ᗮ : Submodule ℝ F)) (1 / 4)

/-- Coordinates of the actual unit sphere in the trace proof. -/
noncomputable def besselTraceAtlasMap (x : BesselTraceSphere F) (u : BesselTraceDisk x) :
    BesselTraceSphere F := by
  have hx : ‖(x : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
  have hu : ‖(u : ((ℝ ∙ (x : F))ᗮ : Submodule ℝ F))‖ ≤ 1 / 4 := by
    simpa only [BesselTraceDisk, mem_closedBall, dist_zero_right] using u.property
  refine ⟨Sampling.sphereVolumeChart (x : F) (u : ((ℝ ∙ (x : F))ᗮ : Submodule ℝ F)), ?_⟩
  rw [mem_sphere, dist_zero_right]
  exact Sampling.norm_sphereVolumeChart_eq_one _ hx _ (hu.trans (by norm_num))

/-- The graph chart on its closed disk is a measurable embedding, by
compactness and the explicit orthogonal-projection left inverse. -/
theorem bessel_trace_atlas_embedding (x : BesselTraceSphere F) :
    MeasurableEmbedding (besselTraceAtlasMap x) := by
  let : CompactSpace (BesselTraceDisk x) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hChart : Continuous (Sampling.sphereVolumeChart (x : F)) := by
    unfold Sampling.sphereVolumeChart
    exact ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).smul
      continuous_const).add continuous_subtypeVal
  have hCont : Continuous (besselTraceAtlasMap x) :=
    (hChart.comp continuous_subtypeVal).subtype_mk _
  have hInj : Injective (besselTraceAtlasMap x) := by
    intro u v h
    apply Subtype.ext
    have hc := congrArg Subtype.val h
    have hP := congrArg ((ℝ ∙ (x : F))ᗮ).orthogonalProjectionOnto hc
    simpa only [besselTraceAtlasMap, Sampling.sphereVolumeChart_projection] using hP
  exact hCont.measurableEmbedding hInj

omit [MeasurableSpace F] [BorelSpace F] in
theorem bessel_trace_atlas_lipschitz (x : BesselTraceSphere F) :
    LipschitzWith 2 (besselTraceAtlasMap x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hx : ‖(x : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
  have hDisk (z : BesselTraceDisk x) :
      (z : ((ℝ ∙ (x : F))ᗮ : Submodule ℝ F)) ∈ ball 0 (1 / 2) :=
    closedBall_subset_ball (by norm_num : (1/4 : ℝ) < 1/2) z.property
  exact (Sampling.lipschitzOnWith_sphereVolumeChart (x : F) hx).dist_le_mul _ (hDisk u) _ (hDisk v)

omit [MeasurableSpace F] [BorelSpace F] in
/-- A fixed open sphere ball belongs to each corresponding closed
coordinate patch. -/
theorem bessel_trace_atlas_ball_subset (x : BesselTraceSphere F) :
    ball x (1 / 4) ⊆ range (besselTraceAtlasMap x) := by
  intro y hy
  have hx : ‖(x : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
  have h := (Sampling.sphereVolumeChart_ball_sandwich (x : F) hx
    (by norm_num : 0 < (1/4 : ℝ)) (by norm_num : (1/4 : ℝ) ≤ 1/2)).2
  obtain ⟨z, hz, heq⟩ := h (show (y : F) ∈ sphere (0 : F) 1 ∩ ball (x : F) (1/4) from ⟨y.property, hy⟩)
  exact ⟨⟨z, ball_subset_closedBall hz⟩, Subtype.ext heq⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- The concrete graph patches give a finite atlas for every unit sphere
in a finite-dimensional real Hilbert space. -/
theorem bessel_trace_atlas_finite :
    ∃ s : Finset (BesselTraceSphere F), (univ : Set (BesselTraceSphere F)) ⊆
      ⋃ x ∈ s, ball x (1 / 4) := by
  let : CompactSpace (BesselTraceSphere F) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_univ.elim_finite_subcover (fun x : BesselTraceSphere F => ball x (1 / 4))
    (fun _ => isOpen_ball) fun x _ =>
      mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- The chart has exactly one fewer coordinate than the ambient sphere
embedding, as needed in the Bessel singularity exponent. -/
theorem bessel_trace_atlas_dimension (x : BesselTraceSphere F) (n : ℕ)
    (hDim : Module.finrank ℝ F = (n + 1) + 1) :
    Module.finrank ℝ ((ℝ ∙ (x : F))ᗮ : Submodule ℝ F) = n + 1 := by
  let : Fact (Module.finrank ℝ F = (n + 1) + 1) := ⟨hDim⟩
  have hx : ‖(x : F)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
  have hx₀ : (x : F) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  exact Submodule.finrank_orthogonal_span_singleton hx₀

end YauGap.Spectral
