module

public import YauGap.Sampling.VolumeSphereChart
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The normalizing scalar in Euclidean Hausdorff measure is independent
of the source and target spaces of the Lipschitz map. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) (m : ℕ) :
    (μHE[m] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ m * (μHE[m] : Measure X) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h' := h.hausdorffMeasure_image_le (show (0 : ℝ) ≤ m by positivity)
  rw [ENNReal.rpow_natCast] at h'
  refine (mul_le_mul_right h' _).trans_eq ?_
  ac_rfl

/-- The unit-ball normalization depends only on the chart dimension. -/
noncomputable def volumeChartUnitBall (m : ℕ) : ℝ≥0∞ :=
  (μHE[m] : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1)

theorem volumeChartUnitBall_pos (m : ℕ) : 0 < volumeChartUnitBall m := by
  rw [volumeChartUnitBall, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_ball_pos volume _ zero_lt_one

theorem volumeChartUnitBall_lt_top (m : ℕ) : volumeChartUnitBall m < ∞ := by
  rw [volumeChartUnitBall, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_ball_lt_top

/-- Balls in an arbitrary `m`-dimensional tangent hyperplane have the
same normalized Hausdorff mass as balls in Euclidean `m`-space. -/
theorem hausdorff_tangent_ball_eq_unitBall_mul_pow (x : F) (m : ℕ)
    (h_dim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ F) = m) {r : ℝ} (hr : 0 < r) :
    (μHE[m] : Measure ((ℝ ∙ x)ᗮ : Submodule ℝ F)) (ball 0 r) =
      volumeChartUnitBall m * ENNReal.ofReal (r ^ m) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  let e := (stdOrthonormalBasis ℝ T).repr
  have h_image : e '' ball 0 r = ball 0 r := by
    have h := e.toIsometryEquiv.image_ball (0 : T) r
    change e '' ball 0 r = ball (e 0) r at h
    simpa only [map_zero] using h
  have h_ball : (μHE[m] : Measure T) (ball 0 r) =
      (μHE[m] : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ T)))) (ball 0 r) := by
    rw [← h_image, e.isometry.euclideanHausdorffMeasure_image]
  rw [h_ball]
  have hm : Module.finrank ℝ T = m := h_dim
  rw [hm, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volumeChartUnitBall,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin, mul_comm]

/-- Chord balls of radius at most a half on the unit sphere have the
dimensional `r^m` growth on both sides, with uniform constants. -/
theorem euclideanHausdorff_sphere_cap_growth (x : F) (hx : ‖x‖ = 1) (m : ℕ)
    (h_dim : Module.finrank ℝ F = m + 1) {r : ℝ} (hr : 0 < r) (hr_small : r ≤ 1 / 2) :
    volumeChartUnitBall m * ENNReal.ofReal ((r / 2) ^ m) ≤
        (μHE[m] : Measure F) (sphere (0 : F) 1 ∩ ball x r) ∧
      (μHE[m] : Measure F) (sphere (0 : F) 1 ∩ ball x r) ≤
        ((2 : ℝ≥0∞) ^ m * volumeChartUnitBall m) * ENNReal.ofReal (r ^ m) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  letI : Fact (Module.finrank ℝ F = m + 1) := ⟨h_dim⟩
  have hT : Module.finrank ℝ T = m := Submodule.finrank_orthogonal_span_singleton hx0
  let cap := sphere (0 : F) 1 ∩ ball x r
  have h_sub := sphereVolumeChart_ball_sandwich x hx hr hr_small
  have h_lip : LipschitzOnWith 2 (sphereVolumeChart x) (ball 0 r) :=
    (lipschitzOnWith_sphereVolumeChart x hx).mono (ball_subset_ball hr_small)
  have h_project : ball (0 : T) (r / 2) ⊆ T.orthogonalProjectionOnto '' cap := by
    intro u hu
    exact ⟨sphereVolumeChart x u, h_sub.1 ⟨u, hu, rfl⟩, sphereVolumeChart_projection x u⟩
  constructor
  · rw [← hausdorff_tangent_ball_eq_unitBall_mul_pow x m hT (by positivity : 0 < r / 2)]
    refine (measure_mono h_project).trans ?_
    simpa only [ENNReal.coe_one, one_pow, one_mul] using
      euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
        (T.lipschitzWith_orthogonalProjectionOnto.lipschitzOnWith (s := cap)) m
  · refine (measure_mono h_sub.2).trans ?_
    have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith h_lip m
    rw [hausdorff_tangent_ball_eq_unitBall_mul_pow x m hT hr, ← mul_assoc] at h
    simpa only [ENNReal.coe_ofNat] using h

/-- Normalized Hausdorff volume as a measure on the sphere subtype. -/
noncomputable def samplingSphereVolume (m : ℕ) : Measure (sphere (0 : F) 1) :=
  (μHE[m] : Measure F).comap Subtype.val

theorem samplingSphereVolume_ball_eq_cap {m : ℕ} (x : sphere (0 : F) 1) (r : ℝ) :
    samplingSphereVolume m (ball x r) =
      (μHE[m] : Measure F) (sphere (0 : F) 1 ∩ ball x.1 r) := by
  rw [samplingSphereVolume, comap_subtypeVal_apply isClosed_sphere.measurableSet, Subtype.image_ball]
  congr 1
  exact inter_comm _ _

/-- The upper volume bound gives finiteness of the compact sphere. -/
theorem samplingSphereVolume_isFiniteMeasure (m : ℕ) (h_dim : Module.finrank ℝ F = m + 1) :
    IsFiniteMeasure (samplingSphereVolume (F := F) m) := by
  classical
  let S := sphere (0 : F) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let U (x : S) := ball x (1 / 2)
  have hu : (univ : Set S) ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.2 ⟨x, mem_ball_self (by norm_num)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_ball) hu
  refine ⟨(measure_mono hI).trans_lt <| (measure_biUnion_finset_le I U).trans_lt ?_⟩
  apply ENNReal.sum_lt_top.2
  intro x _
  have hx : ‖x.1‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using x.2
  rw [show U x = ball x (1 / 2) by rfl, samplingSphereVolume_ball_eq_cap]
  have h := (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).2
  exact h.trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) (volumeChartUnitBall_lt_top m))
    ENNReal.ofReal_lt_top

/-- Fourfold doubling of the normalized volume follows from the two
chord-ball estimates, at every scale used by the maximal function. -/
theorem samplingSphereVolume_fourBall_le (m : ℕ) (h_dim : Module.finrank ℝ F = m + 1)
    (x : sphere (0 : F) 1) {r : ℝ} (hr : 0 < r) (hr_small : 4 * r ≤ 1 / 2) :
    samplingSphereVolume m (ball x (4 * r)) ≤ (16 : ℝ≥0∞) ^ m * samplingSphereVolume m (ball x r) := by
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  simp_rw [samplingSphereVolume_ball_eq_cap]
  have h_up := (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim (by positivity : 0 < 4 * r)
    hr_small).2
  have h_lo := (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim hr (by linarith)).1
  refine h_up.trans (?_ : _ ≤ _)
  calc
    _ = (16 : ℝ≥0∞) ^ m * (volumeChartUnitBall m * ENNReal.ofReal ((r / 2) ^ m)) := by
      have hrw : (4 * r) ^ m = 8 ^ m * (r / 2) ^ m := by rw [← mul_pow]; congr 1; ring
      rw [hrw, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      conv_rhs => rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul_right h_lo _

end YauGap.Sampling
