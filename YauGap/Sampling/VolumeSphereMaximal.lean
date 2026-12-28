module

public import YauGap.Sampling.VolumeSphereGrowth
public import YauGap.Sampling.VolumeBudgetMaximal

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The subtype measure pushes to the same ambient normalization of
Hausdorff volume on the sphere. -/
theorem map_samplingSphereVolume (m : ℕ) :
    (samplingSphereVolume (F := F) m).map Subtype.val =
      (μHE[m] : Measure F).restrict (sphere (0 : F) 1) := by
  rw [samplingSphereVolume, map_comap_subtypeVal isClosed_sphere.measurableSet]

/-- Positivity of the base-ball volumes for the centered maximal
function on the sphere. The radii may tend to zero. -/
theorem samplingSphereVolume_ball_pos (m : ℕ) (h_dim : Module.finrank ℝ F = m + 1)
    (x : sphere (0 : F) 1) {r : ℝ} (hr : 0 < r) (hr_small : r ≤ 1 / 2) :
    0 < samplingSphereVolume m (ball x r) := by
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  rw [samplingSphereVolume_ball_eq_cap]
  exact (ENNReal.mul_pos (volumeChartUnitBall_pos m).ne' (ENNReal.ofReal_ne_zero_iff.2 (by positivity))).trans_le
    (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim hr hr_small).1

/-- The closed comparison balls used in the reverse-incidence argument
satisfy the same power upper bound, with a dimensional constant. -/
theorem samplingSphereVolume_closedBall_growth (m : ℕ) (h_dim : Module.finrank ℝ F = m + 1)
    (x : sphere (0 : F) 1) {r : ℝ} (hr : 0 < r) (hr_small : 2 * r ≤ 1 / 2) :
    samplingSphereVolume m (closedBall x r) ≤
      ENNReal.ofReal ((4 : ℝ) ^ m * (volumeChartUnitBall m).toReal * r ^ m) := by
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  have hsub : closedBall x r ⊆ ball x (2 * r) := closedBall_subset_ball (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [samplingSphereVolume_ball_eq_cap]
  refine (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim
    (mul_pos (by norm_num) hr) hr_small).2.trans_eq ?_
  have h_left : ENNReal.ofReal ((2 * r) ^ m) = (2 : ℝ≥0∞) ^ m * ENNReal.ofReal (r ^ m) := by
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have h_right : ENNReal.ofReal ((4 : ℝ) ^ m * (volumeChartUnitBall m).toReal * r ^ m) =
      ((4 : ℝ≥0∞) ^ m * volumeChartUnitBall m) * ENNReal.ofReal (r ^ m) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (volumeChartUnitBall_lt_top m).ne]
  rw [h_left, h_right, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]
  ac_rfl

/-- The centered maximal term in the original sphere argument is
bounded by the quadratic ambient gradient energy, with no ambient
volume comparison left as an input. -/
theorem lintegral_sphereVolumeMaximal_le_gradient_energy (m : ℕ)
    (h_dim : Module.finrank ℝ F = m + 1)
    (radius : ℕ → ℝ) (hr : ∀ j, 0 < radius j ∧ 4 * radius j ≤ 1 / 2)
    (g : sphere (0 : F) 1 → ℝ≥0∞) (hg : Measurable g) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hgL : ∀ x, g x ≤ L) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ x, centeredVolumeMaximal (samplingSphereVolume m) radius (fun y => g y ^ p) x ^ (2 / p)
      ∂samplingSphereVolume m) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (2 / p) * (2 / p)) * (16 : ℝ≥0∞) ^ m *
        ENNReal.ofReal (1 / (2 / p - 1))) *
      (∫⁻ x, g x ^ (2 : ℕ) ∂samplingSphereVolume m) := by
  letI := samplingSphereVolume_isFiniteMeasure m h_dim
  exact lintegral_volumeMaximal_rpow_two_div_le_gradient_energy (samplingSphereVolume m)
    radius (1 / 2) (fun j => ⟨(hr j).1, by linarith [(hr j).2]⟩)
    (fun x j => (samplingSphereVolume_ball_pos m h_dim x (hr j).1 (by linarith [(hr j).2])).ne')
    ((16 : ℝ≥0∞) ^ m) (fun x j => samplingSphereVolume_fourBall_le m h_dim x (hr j).1 (hr j).2)
    g hg L hL hgL hp hp2

end YauGap.Sampling
