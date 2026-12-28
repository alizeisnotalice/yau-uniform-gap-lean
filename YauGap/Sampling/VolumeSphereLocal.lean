module

public import YauGap.Sampling.VolumeSphereSmooth
public import YauGap.Sampling.VolumeSphereMaximal
public import YauGap.Sampling.VolumeSphereScales
public import YauGap.Sampling.VolumeOscillationPointwise
public import YauGap.Sampling.VolumeHeatLawGeometry

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A sphere-open-ball volume bound with the power and chart volume
constants separated. -/
theorem samplingSphereVolume_openBall_growth (m : ℕ) (h_dim : Module.finrank ℝ F = m + 1)
    (x : sphere (0 : F) 1) {r : ℝ} (hr : 0 < r) (h_small : r ≤ 1 / 2) :
    samplingSphereVolume m (ball x r) ≤
      ENNReal.ofReal ((2 : ℝ) ^ m * (volumeChartUnitBall m).toReal * r ^ m) := by
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  rw [samplingSphereVolume_ball_eq_cap]
  refine (euclideanHausdorff_sphere_cap_growth x.1 hx m h_dim hr h_small).2.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal (volumeChartUnitBall_lt_top m).ne]

/-- The dimensional Riesz coefficient for the smooth spherical chart
and its chosen actual volume average. -/
noncomputable def sphereSmoothRieszCoefficient (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) /
    ((n + 1 : ℝ) * (volumeChartUnitBall (n + 1)).toReal)) * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n)

theorem sphereSmoothRieszCoefficient_ne_top (n : ℕ) : sphereSmoothRieszCoefficient n ≠ ∞ := by
  unfold sphereSmoothRieszCoefficient
  finiteness

/-- The local actual sphere average and its Riesz estimate can be used
on the sphere subtype, which is also the domain of the volume maximal
function. The comparison radius for the kernel is doubled. -/
theorem exists_sphereSmoothAverage_subtype_riesz (n : ℕ) (hn : 0 < n)
    (h_dim : Module.finrank ℝ F = n + 1 + 1) (Z : F → ℝ) (hZ : ContDiff ℝ 1 Z)
    (x : sphere (0 : F) 1) {r : ℝ} (hr : 0 < r) (hr_small : 3 * r ≤ 1 / 2) :
    ∃ average, ∀ y ∈ ball x r, ENNReal.ofReal |Z y.1 - average| ≤
      sphereSmoothRieszCoefficient n * ∫⁻ v,
        ENNReal.ofReal ‖sphereVolumeGradient Z v.1‖ * volumeSegmentKernel n (2 * r) v y
          ∂samplingSphereVolume (n + 1) := by
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  refine ⟨(∫ v in ball 0 r, Z (sphereVolumeChart x.1 v) ∂sphereChartPullback x.1 (n + 1)) /
    (sphereChartPullback x.1 (n + 1)).real (ball 0 r), ?_⟩
  intro y hy
  have h := abs_sub_smooth_sphereChartAverage_le_surface Z hZ x.1 hx n hn h_dim hr hr_small y.1
    ⟨y.2, mem_ball.2 (mem_ball.1 hy)⟩
  let G (v : F) := ENNReal.ofReal ‖sphereVolumeGradient Z v‖ * volumeSegmentKernel n (2 * r) v y.1
  have hG : Measurable G := (continuous_sphereVolumeGradient Z hZ).norm.measurable.ennreal_ofReal.mul
    ((measurable_volumeSegmentKernel n _).comp (measurable_id.prodMk measurable_const))
  change ENNReal.ofReal |Z y.1 - _| ≤ sphereSmoothRieszCoefficient n *
    (∫⁻ v, G v.1 ∂samplingSphereVolume (n + 1))
  rw [← lintegral_map hG measurable_subtype_coe, map_samplingSphereVolume]
  exact h

/-- The constant for the squared smooth sphere estimate, after
converting the local chart radius `2Cr` to the sampling radius `r`. -/
noncomputable def spherePointwiseSmoothCoefficient (n : ℕ) (C Θ p q : ℝ) : ℝ≥0∞ :=
  let V := (volumeChartUnitBall (n + 1)).toReal
  let H := (4 : ℝ) ^ (n + 1) * V
  let A := (6 : ℝ) ^ (n + 1) * V
  let J := Θ * (4 * C) ^ n
  let Q := sphereSmoothRieszCoefficient n
  ENNReal.ofReal ((3 * (Q.toReal * (2 * H)) ^ 2 +
    12 * (heatLocalRieszCoefficient Q A J H p q).toReal ^ 2) * (2 * C) ^ 2)

/-- The pointwise heat estimate on the actual round sphere for smooth
ambient data. Only the intrinsic kernel growth and spread estimates
are used as heat inputs. The geometric oscillations and the maximal
radius list are supplied by the preceding constructions. -/
theorem pointwise_volume_sphere_smooth_from_heat
    (n : ℕ) (hn : 0 < n) (h_dim : Module.finrank ℝ F = n + 1 + 1)
    (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ]
    (κ : Kernel (sphere (0 : F) 1) (sphere (0 : F) 1)) [IsMarkovKernel κ]
    (B : Set (sphere (0 : F) 1)) (hB : MeasurableSet B) (hmass : 0 < μ B)
    (Z : F → ℝ) (hZ : ContDiff ℝ 1 Z) (x : sphere (0 : F) 1)
    {R C Θ p q : ℝ} (hR : 0 < R) (hC : 0 < C) (hΘ : 0 ≤ Θ)
    (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2) (h_small : 6 * C * R ≤ 1 / 2) (j : ℕ)
    (hz_bound : ∃ L : ℝ, ∀ y : sphere (0 : F) 1, |Z y.1| ≤ L)
    (hf_bound : ∃ L : ℝ≥0∞, L ≠ ∞ ∧
      ∀ y : sphere (0 : F) 1, ENNReal.ofReal ‖sphereVolumeGradient Z y.1‖ ≤ L)
    (h_support : B ⊆ closedBall x (3 * volumeDyadicRadius R j))
    (h_growth : ∀ (w : sphere (0 : F) 1) ρ, 0 < ρ →
      ∀ᵐ y ∂μ.restrict B, κ y (ball w ρ) ≤ ENNReal.ofReal (Θ * (ρ / volumeDyadicRadius R j) ^ n))
    (h_spread : ∀ᵐ y ∂μ.restrict B, (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ y) ≤
      ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * volumeDyadicRadius R j ^ 2)) :
    ENNReal.ofReal (Z x.1 ^ 2) ≤
      spherePointwiseSmoothCoefficient n C Θ p q * ENNReal.ofReal (volumeDyadicRadius R j ^ 2) *
        (centeredVolumeMaximal (samplingSphereVolume (n + 1)) (sphereVolumeMaximalRadii R C)
          (fun y => (ENNReal.ofReal ‖sphereVolumeGradient Z y.1‖) ^ p) x ^ (2 / p)) +
      (12 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) *
        ∫⁻ y in B, ENNReal.ofReal (Z y.1 ^ 2) + volumeHeatFluctuation κ (fun y => Z y.1) y ∂μ := by
  let S := sphere (0 : F) 1
  let ν : Measure S := samplingSphereVolume (n + 1)
  letI : IsFiniteMeasure ν := samplingSphereVolume_isFiniteMeasure (n + 1) h_dim
  let π := volumeHeatAverage κ μ B
  letI : IsProbabilityMeasure π := volumeHeatAverage_isProbabilityMeasure κ μ B hmass
  let f (v : S) := ENNReal.ofReal ‖sphereVolumeGradient Z v.1‖
  let z (v : S) := Z v.1
  let radius := sphereVolumeMaximalRadii R C
  let r := volumeDyadicRadius R j
  let V := (volumeChartUnitBall (n + 1)).toReal
  let H := (4 : ℝ) ^ (n + 1) * V
  let A := (6 : ℝ) ^ (n + 1) * V
  let J := Θ * (4 * C) ^ n
  let Q := sphereSmoothRieszCoefficient n
  have hr : 0 < r := volumeDyadicRadius_pos hR j
  have hr_le : r ≤ R := volumeDyadicRadius_le_start hR.le j
  have h2r : 0 < 2 * C * r := by positivity
  have h_W : 0 ≤ V := ENNReal.toReal_nonneg
  have h_H : 0 ≤ H := by dsimp only [H]; positivity
  have h_A : 0 ≤ A := by dsimp only [A]; positivity
  have h_J : 0 ≤ J := by dsimp only [J]; positivity
  have h_big : 6 * C * r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 6 * C)).trans h_small
  have h_half := volumeHeatAverage_real_ball_ge_half_of_spread κ μ B hB hmass x n hr hC hChoose h_support h_spread
  obtain ⟨average, hRiesz⟩ := exists_sphereSmoothAverage_subtype_riesz n hn h_dim Z hZ x
    (show 0 < C * r by positivity) (by linarith : 3 * (C * r) ≤ 1 / 2)
  have hf : Measurable f := ((continuous_sphereVolumeGradient Z hZ).norm.comp continuous_subtypeVal).measurable.ennreal_ofReal
  have hz : Measurable z := (hZ.continuous.comp continuous_subtypeVal).measurable
  obtain ⟨Lz, hLz⟩ := hz_bound
  have hz_int : Integrable z π := Integrable.of_bound hz.aestronglyMeasurable Lz
    (Eventually.of_forall (by simpa only [z, Real.norm_eq_abs] using hLz))
  have hz_sq : Integrable (fun y => z y ^ 2) π := Integrable.of_bound (hz.pow_const _).aestronglyMeasurable
    (Lz ^ 2) (Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hLz y) _))
  have h_pos (i : ℕ) : ν (ball x (radius i)) ≠ 0 := by
    have h_bounds := sphereVolumeMaximalRadii_bounds hR hC i
    exact (samplingSphereVolume_ball_pos (n + 1) h_dim x h_bounds.1 (h_bounds.2.trans h_small)).ne'
  obtain ⟨Lf, hLf, hfLf⟩ := hf_bound
  have h_max : centeredVolumeMaximal ν radius (fun y => f y ^ p) x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.pos.le hLf)
      (centeredVolumeMaximal_le_const ν radius
        (fun y i => by
          have hb := sphereVolumeMaximalRadii_bounds hR hC i
          exact (samplingSphereVolume_ball_pos (n + 1) h_dim y hb.1 (hb.2.trans h_small)).ne')
        (fun y => f y ^ p) (Lf ^ p) (fun y => ENNReal.rpow_le_rpow (hfLf y) hpq.pos.le) x)
  have h_vol (i : ℕ) (y : S) :
      ν (ball y (2 * volumeDyadicRadius (2 * C * r) i)) ≤
        ENNReal.ofReal (H * volumeDyadicRadius (2 * C * r) i ^ (n + 1)) := by
    let s := volumeDyadicRadius (2 * C * r) i
    have hs : 0 < s := volumeDyadicRadius_pos h2r i
    have hs_le : s ≤ 2 * C * r := volumeDyadicRadius_le_start h2r.le i
    have h_est := samplingSphereVolume_openBall_growth (n + 1) h_dim y
      (show 0 < 2 * s by positivity) (by linarith : 2 * s ≤ 1 / 2)
    refine h_est.trans_eq ?_
    change ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * V * (2 * s) ^ (n + 1)) = ENNReal.ofReal (H * s ^ (n + 1))
    dsimp only [H]
    rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    congr 1
    ring
  have h_large : ν (ball x (3 * (2 * C * r))) ≤ ENNReal.ofReal (A * (2 * C * r) ^ (n + 1)) := by
    have h_est := samplingSphereVolume_openBall_growth (n + 1) h_dim x
      (show 0 < 3 * (2 * C * r) by positivity) (by linarith : 3 * (2 * C * r) ≤ 1 / 2)
    refine h_est.trans_eq ?_
    dsimp only [A, V]
    rw [mul_pow (3 : ℝ) (2 * C * r), mul_mul_mul_comm,
      ← mul_pow (2 : ℝ) 3, show (2 : ℝ) * 3 = 6 by norm_num]
    simp only [mul_assoc]
  have h_heat (i : ℕ) (y : S) : π (ball y (2 * volumeDyadicRadius (2 * C * r) i)) ≤
      ENNReal.ofReal (J * volumeDyadicRadius (2 * C * r) i ^ n / (2 * C * r) ^ n) := by
    let s := volumeDyadicRadius (2 * C * r) i
    change π (ball y (2 * s)) ≤ ENNReal.ofReal (J * s ^ n / (2 * C * r) ^ n)
    have h_eq : Θ * ((2 * s) / r) ^ n = J * s ^ n / (2 * C * r) ^ n := by
      dsimp only [J]
      rw [show 4 * C = 2 * (2 * C) by ring, div_pow, mul_pow (2 : ℝ) s,
        mul_pow (2 * C) r, mul_pow (2 : ℝ) (2 * C)]
      field_simp [hC.ne', hr.ne']
      <;> ring
    rw [← h_eq]
    exact volumeHeatAverage_mass_le_of_kernel_bound_ae κ μ B _ measurableSet_ball hmass _
      (h_growth y (2 * s) (by positivity [volumeDyadicRadius_pos h2r i]))
  have h := pointwise_volume_input_of_localRiesz_and_heat ν μ κ B hmass x n (mul_pos hC hr)
    (by linarith : C * r ≤ 2 * C * r) h2r h_H h_J h_A hpq hq radius
    (fun i => ⟨2 * (j + i) + 1, sphereVolumeMaximalRadii_annulus R C j i⟩)
    ⟨2 * j, sphereVolumeMaximalRadii_large R C j⟩ h_pos h_vol h_large h_heat h_half
    f hf z hz hz_int hz_sq average Q (sphereSmoothRieszCoefficient_ne_top n) h_max (by
      simpa only [mul_assoc, z, f, ν, Q] using hRiesz)
  change ENNReal.ofReal (z x ^ 2) ≤ spherePointwiseSmoothCoefficient n C Θ p q * ENNReal.ofReal (r ^ 2) * _ + _
  rw [spherePointwiseSmoothCoefficient]
  dsimp only
  have h_rad : ENNReal.ofReal ((2 * C * r) ^ 2) = ENNReal.ofReal ((2 * C) ^ 2) * ENNReal.ofReal (r ^ 2) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [h_rad, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h
  exact h

end YauGap.Sampling
