module

public import YauGap.Sampling.VolumeSphereChartTransfer
public import YauGap.Sampling.VolumeChartAverage

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Transport of a nonnegative integral from the chart pullback to the
image region of the actual ambient sphere measure. -/
theorem setLIntegral_sphereChartPullback_eq_image (x : F) (m : ℕ)
    (D : Set ((ℝ ∙ x)ᗮ : Submodule ℝ F)) (f : F → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v in D, f (sphereVolumeChart x v) ∂sphereChartPullback x m) =
      ∫⁻ w in sphereVolumeChart x '' D, f w ∂(μHE[m] : Measure F) := by
  let C := sphereVolumeChart x
  have hE := measurableEmbedding_sphereVolumeChart x
  have h_map : Measure.map C ((sphereChartPullback x m).restrict D) =
      (μHE[m] : Measure F).restrict (C '' D) := by
    unfold sphereChartPullback
    change Measure.map C (((μHE[m] : Measure F).comap C).restrict D) = _
    rw [hE.restrict_comap, hE.map_comap, Measure.restrict_restrict hE.measurableSet_range,
      inter_eq_right.2 (image_subset_range _ _)]
  rw [← h_map, lintegral_map hf hE.measurable]

/-- The local Riesz kernel on the tangent chart is controlled by the
chord-distance kernel on the doubled ambient neighborhood. -/
theorem sphereVolumeChart_volumeSegmentKernel_le (x : F) (hx : ‖x‖ = 1) (n : ℕ)
    {r : ℝ} (h_small : 3 * r ≤ 1 / 2) (y : (ℝ ∙ x)ᗮ) (hy : y ∈ ball 0 r)
    (v : (ℝ ∙ x)ᗮ) (hv : v ∈ ball 0 (3 * r)) :
    volumeSegmentKernel n r v y ≤ (2 : ℝ≥0∞) ^ n *
      volumeSegmentKernel n (2 * r) (sphereVolumeChart x v) (sphereVolumeChart x y) := by
  classical
  let C := sphereVolumeChart x
  have hy_norm : ‖y‖ < r := by simpa only [mem_ball, dist_zero_right] using hy
  have hv_norm : ‖v‖ < 3 * r := by simpa only [mem_ball, dist_zero_right] using hv
  have hd_upper : dist (C y) (C v) ≤ 2 * dist y v := by
    have h := (lipschitzOnWith_sphereVolumeChart x hx).dist_le_mul y
      (by rw [mem_ball, dist_zero_right]; linarith [norm_nonneg y]) v
      (by rw [mem_ball, dist_zero_right]; linarith)
    exact_mod_cast h
  have hd_lower : dist y v ≤ dist (C y) (C v) := sphereVolumeChart_dist_ge x y v
  by_cases h : 0 < dist y v ∧ dist y v < 2 * r
  · have hC : 0 < dist (C y) (C v) ∧ dist (C y) (C v) < 2 * (2 * r) :=
      ⟨h.1.trans_le hd_lower, by linarith [h.2]⟩
    rw [volumeSegmentKernel, indicator_of_mem (show (v, y) ∈
      {p | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * r} from h)]
    change ENNReal.ofReal (1 / dist y v ^ n) ≤ (2 : ℝ≥0∞) ^ n * volumeSegmentKernel n (2 * r) (C v) (C y)
    rw [volumeSegmentKernel, indicator_of_mem (show (C v, C y) ∈
      {p | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * (2 * r)} from hC),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div]
    apply (div_le_div_iff₀ (pow_pos h.1 _) (pow_pos hC.1 _)).2
    rw [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hC.1.le hd_upper _
  · rw [volumeSegmentKernel, indicator_of_notMem (show (v, y) ∉
      {p | 0 < dist p.2 p.1 ∧ dist p.2 p.1 < 2 * r} from h)]
    exact zero_le

/-- The chart Riesz potential can be lifted to the ambient sphere using
only the local differential comparison. The half-disk volume lower
bound controls the passage from chart volume to spherical volume. -/
theorem lintegral_sphereChartRiesz_le_surface (x : F) (hx : ‖x‖ = 1) (n m : ℕ)
    {r : ℝ} (h_small : 3 * r ≤ 1 / 2)
    (y : (ℝ ∙ x)ᗮ) (hy : y ∈ ball 0 r)
    (a : ((ℝ ∙ x)ᗮ : Submodule ℝ F) → ℝ≥0∞) (f : F → ℝ≥0∞) (hf : Measurable f)
    (D : ℝ≥0∞)
    (h_grad : ∀ v ∈ ball 0 (3 * r), a v ≤ D * f (sphereVolumeChart x v)) :
    (∫⁻ v, a v * volumeSegmentKernel n r v y ∂(μHE[m] : Measure ((ℝ ∙ x)ᗮ : Submodule ℝ F))) ≤
      (D * (2 : ℝ≥0∞) ^ n) *
        ∫⁻ w in sphere (0 : F) 1, f w * volumeSegmentKernel n (2 * r) w (sphereVolumeChart x y)
          ∂(μHE[m] : Measure F) := by
  classical
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  let C := sphereVolumeChart x
  let U := ball (0 : T) (3 * r)
  let W (w : F) := f w * volumeSegmentKernel n (2 * r) w (C y)
  have h_W : Measurable W := hf.mul ((measurable_volumeSegmentKernel n _).comp
    (measurable_id.prodMk measurable_const))
  have h_image : C '' U ⊆ sphere (0 : F) 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have h_norm : ‖v‖ < 3 * r := by simpa only [U, mem_ball, dist_zero_right] using hv
    exact mem_sphere.2 (by rw [dist_zero_right]; exact norm_sphereVolumeChart_eq_one x hx v (by linarith))
  have h_cut (v : T) (hv : v ∉ U) : volumeSegmentKernel n r v y = 0 := by
    unfold volumeSegmentKernel
    apply indicator_of_notMem
    intro h
    change 0 < dist y v ∧ dist y v < 2 * r at h
    refine hv (mem_ball.2 ?_)
    linarith [dist_triangle v y 0, dist_comm v y, mem_ball.1 hy, h.2]
  have h_point (v : T) : a v * volumeSegmentKernel n r v y ≤
      U.indicator (fun v => (D * (2 : ℝ≥0∞) ^ n) * W (C v)) v := by
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]
      calc
        _ ≤ (D * f (C v)) * ((2 : ℝ≥0∞) ^ n * volumeSegmentKernel n (2 * r) (C v) (C y)) := by
          exact mul_le_mul' (h_grad v hv) (sphereVolumeChart_volumeSegmentKernel_le x hx n h_small y hy v hv)
        _ = _ := by dsimp only [W]; ac_rfl
    · rw [indicator_of_notMem hv, h_cut v hv, mul_zero]
  have h_μle : (μHE[m] : Measure T).restrict U ≤ (sphereChartPullback x m).restrict U :=
    (sphereChartPullback_restrict_comparison x hx m h_small).1
  calc
    _ ≤ ∫⁻ v, U.indicator (fun v => (D * (2 : ℝ≥0∞) ^ n) * W (C v)) v ∂(μHE[m] : Measure T) :=
      lintegral_mono h_point
    _ = (D * (2 : ℝ≥0∞) ^ n) * ∫⁻ v in U, W (C v) ∂(μHE[m] : Measure T) := by
      have h_m : Measurable (fun v : T => W (C v)) :=
        h_W.comp (measurableEmbedding_sphereVolumeChart x).measurable
      rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ h_m]
    _ ≤ (D * (2 : ℝ≥0∞) ^ n) * ∫⁻ v in U, W (C v) ∂sphereChartPullback x m :=
      mul_le_mul_right (lintegral_mono' h_μle le_rfl) _
    _ = (D * (2 : ℝ≥0∞) ^ n) * ∫⁻ w in C '' U, W w ∂(μHE[m] : Measure F) := by
      rw [setLIntegral_sphereChartPullback_eq_image x m U W h_W]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set h_image) _


/-- A local sphere-average Riesz estimate with dimensional coefficient.
The actual spherical volume is used on the right and in the averaging
measure. The smooth chart function can be any extension of the local
pullback with the given differential bound on the comparison disk. -/
theorem abs_sub_sphereChartAverage_le_surface
    (x : F) (hx : ‖x‖ = 1) (n : ℕ) (hn : 0 < n)
    (h_dim : Module.finrank ℝ F = n + 1 + 1)
    {r : ℝ} (hr : 0 < r) (hr_small : 3 * r ≤ 1 / 2)
    (y : (ℝ ∙ x)ᗮ) (hy : y ∈ ball 0 r)
    (z : ((ℝ ∙ x)ᗮ : Submodule ℝ F) → ℝ) (hz : ContDiff ℝ 1 z)
    (f : F → ℝ≥0∞) (hf : Measurable f) (D : ℝ≥0∞)
    (h_grad : ∀ v ∈ ball 0 (3 * r), ENNReal.ofReal ‖fderiv ℝ z v‖ ≤
      D * f (sphereVolumeChart x v)) :
    ENNReal.ofReal |z y - (∫ v in ball 0 r, z v ∂sphereChartPullback x (n + 1)) /
      (sphereChartPullback x (n + 1)).real (ball 0 r)| ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) /
        ((n + 1 : ℝ) * (volumeChartUnitBall (n + 1)).toReal)) * (D * (2 : ℝ≥0∞) ^ n)) *
      ∫⁻ w in sphere (0 : F) 1, f w * volumeSegmentKernel n (2 * r) w (sphereVolumeChart x y)
        ∂(μHE[n + 1] : Measure F) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  let ν : Measure T := μHE[n + 1]
  let η := sphereChartPullback x (n + 1)
  let B := ball (0 : T) r
  let V := (volumeChartUnitBall (n + 1)).toReal
  let W := (2 : ℝ) ^ (n + 1)
  letI : Fact (Module.finrank ℝ F = (n + 1) + 1) := ⟨h_dim⟩
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hT : Module.finrank ℝ T = n + 1 := Submodule.finrank_orthogonal_span_singleton hx0
  letI : IsAddHaarMeasure ν := by
    change (μHE[n + 1] : Measure T).IsAddHaarMeasure
    rw [← hT]
    infer_instance
  have hV : 0 < V := ENNReal.toReal_pos (volumeChartUnitBall_pos _).ne' (volumeChartUnitBall_lt_top _).ne
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcomp := sphereChartPullback_restrict_comparison x hx (n + 1) (by linarith : r ≤ 1 / 2)
  have hW_cast : ENNReal.ofReal W = (2 : ℝ≥0∞) ^ (n + 1) := by
    dsimp [W]
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have h_upper : η.restrict B ≤ ENNReal.ofReal W • ν.restrict B := by rw [hW_cast]; exact hcomp.2
  have h_lower : ν B ≤ η B := by
    simpa only [Measure.restrict_apply_univ] using hcomp.1 (univ : Set T)
  have h_fin : η B ≠ ∞ := by
    have h := h_upper (univ : Set T)
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) h
  have h_mass : V * r ^ (n + 1) ≤ η.real B := by
    have h_ball : ν B = volumeChartUnitBall (n + 1) * ENNReal.ofReal (r ^ (n + 1)) :=
      hausdorff_tangent_ball_eq_unitBall_mul_pow x (n + 1) hT hr
    have hreal := (ENNReal.toReal_le_toReal measure_ball_lt_top.ne h_fin).2 h_lower
    rw [h_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hreal
    exact hreal
  have hzν : IntegrableOn z B ν :=
    (hz.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hzη : IntegrableOn z B η := (hzν.smul_measure ENNReal.ofReal_ne_top).mono_measure h_upper
  refine (abs_sub_weighted_chart_average_le_volumeSegment ν η n hn hT z hz 0 y hr hW hV hy
    hzη h_upper h_mass).trans ?_
  have h_potential := lintegral_sphereChartRiesz_le_surface x hx n (n + 1) hr_small y hy
    (fun v => ENNReal.ofReal ‖fderiv ℝ z v‖) f hf D h_grad
  exact (mul_le_mul_right h_potential _).trans_eq (by dsimp only [W, V]; ac_rfl)

end YauGap.Sampling
