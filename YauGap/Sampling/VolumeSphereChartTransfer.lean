module

public import YauGap.Sampling.VolumeSphereGrowth
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Distance in the tangent chart is at most chord distance, by the
orthogonal projection inverse. -/
theorem sphereVolumeChart_dist_ge (x : F) (u v : (ℝ ∙ x)ᗮ) :
    dist u v ≤ dist (sphereVolumeChart x u) (sphereVolumeChart x v) := by
  have h := ((ℝ ∙ x)ᗮ : Submodule ℝ F).lipschitzWith_orthogonalProjectionOnto.dist_le_mul
    (sphereVolumeChart x u) (sphereVolumeChart x v)
  simpa only [sphereVolumeChart_projection, NNReal.coe_one, one_mul] using h

/-- The global graph extension is injective and Borel. Its use in the
measure pullback does not require differentiability past the hemisphere. -/
theorem measurableEmbedding_sphereVolumeChart (x : F) :
    MeasurableEmbedding (sphereVolumeChart x) := by
  have h_left : Function.LeftInverse ((ℝ ∙ x)ᗮ : Submodule ℝ F).orthogonalProjectionOnto
      (sphereVolumeChart x) := sphereVolumeChart_projection x
  have h_scalar : Continuous (fun u : (ℝ ∙ x)ᗮ => Real.sqrt (1 - ‖u‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have h_cont : Continuous (sphereVolumeChart x) :=
    (h_scalar.smul continuous_const).add continuous_subtypeVal
  exact h_cont.measurableEmbedding h_left.injective

/-- The actual spherical volume pulled back by the orthogonal graph
coordinates. On the unit tangent disk, the image lies in the sphere. -/
noncomputable def sphereChartPullback (x : F) (m : ℕ) : Measure ((ℝ ∙ x)ᗮ : Submodule ℝ F) :=
  (μHE[m] : Measure F).comap (sphereVolumeChart x)

/-- Orthogonal graph coordinates give quantitative two-sided volume
comparison on the half disk. The statement compares measures, so the
same bounds apply to every measurable integrand on the chart. -/
theorem sphereChartPullback_restrict_comparison (x : F) (hx : ‖x‖ = 1) (m : ℕ)
    {r : ℝ} (hr : r ≤ 1 / 2) :
    (μHE[m] : Measure ((ℝ ∙ x)ᗮ : Submodule ℝ F)).restrict (ball 0 r) ≤
      (sphereChartPullback x m).restrict (ball 0 r) ∧
    (sphereChartPullback x m).restrict (ball 0 r) ≤
      ((2 : ℝ≥0∞) ^ m) • (μHE[m] : Measure ((ℝ ∙ x)ᗮ : Submodule ℝ F)).restrict (ball 0 r) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  let C := sphereVolumeChart x
  let P := T.orthogonalProjectionOnto
  have h_left : Function.LeftInverse P C := sphereVolumeChart_projection x
  have h_map (s : Set T) : sphereChartPullback x m s = (μHE[m] : Measure F) (C '' s) :=
    (measurableEmbedding_sphereVolumeChart x).comap_apply _ _
  have h_lip : LipschitzOnWith 2 C (ball 0 r) :=
    (lipschitzOnWith_sphereVolumeChart x hx).mono (ball_subset_ball hr)
  constructor <;> apply Measure.le_iff.2 <;> intro s hs
  · rw [Measure.restrict_apply hs, Measure.restrict_apply hs, h_map]
    have h_im : P '' (C '' (s ∩ ball 0 r)) = s ∩ ball 0 r := by
      rw [image_image]
      change (⇑P ∘ C) '' (s ∩ ball 0 r) = s ∩ ball 0 r
      rw [h_left.comp_eq_id, image_id]
    have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
      (T.lipschitzWith_orthogonalProjectionOnto.lipschitzOnWith (s := C '' (s ∩ ball 0 r))) m
    change (μHE[m] : Measure T) (P '' (C '' (s ∩ ball 0 r))) ≤ _ at h
    simpa only [h_im, ENNReal.coe_one, one_pow, one_mul] using h
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs, h_map]
    simpa only [ENNReal.coe_ofNat] using
      euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (h_lip.mono inter_subset_right) m

end YauGap.Sampling
