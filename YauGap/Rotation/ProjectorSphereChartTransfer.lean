module

public import YauGap.Sampling.VolumeSphereChartTransfer
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

namespace YauGap.Rotation

open YauGap.Sampling

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local notation "T" x => (ℝ ∙ x)ᗮ

/-- The chart transfers the restriction of an arbitrary surface measure, with
all measurable integrands, on the actual spherical graph. -/
theorem projector_sphereChart_lintegral (x : F) (μ : Measure F) (U : Set (T x))
    (g : F → ℝ≥0∞) :
    (∫⁻ u in U, g (sphereVolumeChart x u) ∂μ.comap (sphereVolumeChart x)) =
      ∫⁻ q in sphereVolumeChart x '' U, g q ∂μ := by
  let f := sphereVolumeChart x
  have hf : MeasurableEmbedding f := measurableEmbedding_sphereVolumeChart x
  change (∫⁻ u in U, g (f u) ∂μ.comap f) = ∫⁻ q in f '' U, g q ∂μ
  rw [hf.restrict_comap, ← hf.lintegral_map, hf.map_comap, Measure.restrict_restrict hf.measurableSet_range,
    inter_eq_right.mpr (image_subset_range _ _)]

/-- Growth of the hypersurface measure on the active sphere patch transfers to
growth for the true chart pullback, centered at arbitrary Euclidean points.
The factor six accounts for the graph distortion and for moving the center
to a point of the active patch. -/
theorem projector_sphereChart_growth (n : ℕ) (x : F) (hx : ‖x‖ = 1)
    (μ : Measure F) {U : Set (T x)} (hU : U ⊆ ball 0 (1 / 2))
    {r κ : ℝ}
    (hGrowth : ∀ q ∈ sphereVolumeChart x '' U, ∀ l : ℝ, 0 < l → l ≤ 6 * r →
      μ (ball q l) ≤ ENNReal.ofReal (κ * l ^ n)) :
    ∀ s : ℝ, 0 < s → s ≤ r → ∀ z : T x,
      (μ.comap (sphereVolumeChart x)).restrict U (closedBall z s) ≤
        ENNReal.ofReal ((κ * (6 : ℝ) ^ n) * s ^ n) := by
  intro s hs hsr z
  let f := sphereVolumeChart x
  have hf : MeasurableEmbedding f := measurableEmbedding_sphereVolumeChart x
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet, hf.comap_apply]
  by_cases h : (closedBall z s ∩ U).Nonempty
  · obtain ⟨u, huz, huU⟩ := h
    have hsub : f '' (closedBall z s ∩ U) ⊆ ball (f u) (6 * s) := by
      rintro _ ⟨v, hv, rfl⟩
      apply mem_ball.mpr
      have hdist : dist v u ≤ 2 * s := by
        have hh := dist_triangle v z u
        rw [dist_comm z u] at hh
        linarith only [hh, mem_closedBall.mp hv.1, mem_closedBall.mp huz]
      have hL := (lipschitzOnWith_sphereVolumeChart x hx).dist_le_mul
        v (hU hv.2) u (hU huU)
      change dist (f v) (f u) ≤ 2 * dist v u at hL
      exact hL.trans_lt (by linarith only [hdist, hs])
    refine ((measure_mono hsub).trans
      (hGrowth (f u) (mem_image_of_mem _ huU) (6 * s) (by positivity) (by linarith))).trans_eq ?_
    rw [mul_pow, mul_assoc]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, image_empty, measure_empty]
    exact bot_le

/-- In small orthogonal sphere charts the Euclidean volume integral is
controlled by the actual spherical area integral, with coefficient one. -/
theorem projector_sphereChart_volume_lower (x : F) (hx : ‖x‖ = 1) (m : ℕ)
    (hm : Module.finrank ℝ (T x) = m)
    {U : Set (T x)} (hU : U ⊆ ball 0 (1 / 2)) (g : F → ℝ≥0∞) :
    (∫⁻ u in U, g (sphereVolumeChart x u)) ≤
      ∫⁻ q in sphereVolumeChart x '' U, g q ∂(μHE[m] : Measure F) := by
  have hV := (sphereChartPullback_restrict_comparison x hx m (r := 1 / 2) le_rfl).1
  rw [← hm, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hm] at hV
  have hVU := Measure.restrict_mono_measure (s := U) hV
  rw [Measure.restrict_restrict_of_subset hU, Measure.restrict_restrict_of_subset hU] at hVU
  refine (lintegral_mono' hVU le_rfl).trans_eq ?_
  exact projector_sphereChart_lintegral x (μHE[m] : Measure F) U g

theorem projector_sphereChart_active_isFinite (x : F) (μ : Measure F)
    [IsFiniteMeasure μ] (U : Set (T x)) :
    IsFiniteMeasure ((μ.comap (sphereVolumeChart x)).restrict U) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    (measurableEmbedding_sphereVolumeChart x).comap_apply]
  exact measure_lt_top μ _

end

end YauGap.Rotation
