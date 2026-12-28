module

public import YauGap.Spectral.BesselTraceCutoffEnergy
public import YauGap.Spectral.BesselTracePartitionExtension

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace MeasureTheory Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem bessel_trace_chart_profile_continuous (x : E) {Z : E → ℝ} (hZ : Continuous Z) :
    Continuous (besselTraceChartProfile x Z) :=
  (besselTraceLocalCutoff x).continuous.mul
    (hZ.comp (Sampling.contDiff_sphereVolumeSmoothChart x).continuous)

/-- The value part of the chart L² estimate does not require smoothness. -/
theorem bessel_trace_chart_profile_value_le {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m)
    (Z : E → ℝ) (hZ : Measurable Z) :
    (∫⁻ v, ENNReal.ofReal (‖besselTraceChartProfile x Z v‖^2)) ≤
      ∫⁻ y in sphere (0 : E) 1, ENNReal.ofReal (‖Z y‖^2) ∂(μHE[m] : Measure E) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ E)
  let θ := besselTraceLocalCutoff x
  let U := ball (0 : T) (1/2)
  let a (v : T) := ENNReal.ofReal (‖besselTraceChartProfile x Z v‖^2)
  have hOut (v : T) (hv : v ∉ U) : a v = 0 := by
    have hv' : (1/2 : ℝ) ≤ ‖v‖ := le_of_not_gt fun h => hv (by
      simpa only [U, mem_ball, dist_zero_right] using h)
    change ENNReal.ofReal (‖θ v * Z (Sampling.sphereVolumeSmoothChart x v)‖^2) = 0
    rw [θ.zero_of_le_dist (by rw [dist_zero_right]; exact (by norm_num : (3/8:ℝ) ≤ 1/2).trans hv'),
      zero_mul, norm_zero]
    norm_num
  have hR : (∫⁻ v, a v) = ∫⁻ v in U, a v := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, hOut v hv]
  rw [show (∫⁻ v, ENNReal.ofReal (‖besselTraceChartProfile x Z v‖^2)) = ∫⁻ v, a v by rfl,
    hR, ← one_mul (∫⁻ y in sphere (0 : E) 1, ENNReal.ofReal (‖Z y‖^2) ∂(μHE[m] : Measure E))]
  apply bessel_trace_chart_volume_le hx hDim le_rfl _ _ (hZ.norm.pow_const _).ennreal_ofReal
  intro v hv
  change ENNReal.ofReal (‖θ v * Z (Sampling.sphereVolumeSmoothChart x v)‖^2) ≤ _
  rw [Sampling.sphereVolumeSmoothChart_eq x v (ball_subset_closedBall hv), norm_mul, one_mul,
    Real.norm_of_nonneg θ.nonneg]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg θ.nonneg (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) θ.le_one) 2)

theorem bessel_trace_weighted_profile_value_le {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m)
    (W Z : E → ℝ) (hW : Measurable W) (hZ : Measurable Z)
    (hW₀ : ∀ y, 0 ≤ W y ∧ W y ≤ 1) :
    (∫⁻ v, ENNReal.ofReal (‖besselTraceChartProfile x (fun y => W y * Z y) v‖^2)) ≤
      ∫⁻ y in sphere (0 : E) 1, ENNReal.ofReal (‖Z y‖^2) ∂(μHE[m] : Measure E) := by
  refine (bessel_trace_chart_profile_value_le hx hDim _ (hW.mul hZ)).trans ?_
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (‖W y*Z y‖^2) ≤ ENNReal.ofReal (‖Z y‖^2)
  rw [norm_mul, Real.norm_of_nonneg (hW₀ y).1]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (hW₀ y).1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hW₀ y).2) 2)

theorem bessel_trace_weighted_profile_sub (x : E) (W Z U : E → ℝ) :
    (fun v => besselTraceChartProfile x (fun y => W y*Z y) v -
        besselTraceChartProfile x (fun y => W y*U y) v) =
      besselTraceChartProfile x (fun y => W y * (Z y-U y)) := by
  funext v
  simp only [besselTraceChartProfile]
  ring

theorem bessel_trace_round_gradient_mul (W Z : E → ℝ) (hW : Differentiable ℝ W)
    (hZ : Differentiable ℝ Z) (y : E) :
    Sampling.sphereVolumeGradient (fun x => W x*Z x) y =
      W y • Sampling.sphereVolumeGradient Z y + Z y • Sampling.sphereVolumeGradient W y := by
  rw [Sampling.sphereVolumeGradient, gradient, fderiv_fun_mul (hW y) (hZ y)]
  simp only [Sampling.sphereVolumeGradient, gradient, map_add, map_smulₛₗ, starRingEnd_apply,
    star_trivial, inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left]
  module

/-- The weighted chart energy is controlled by the fixed spherical
L² and tangent H¹ energies, with one constant for all smooth profiles. -/
theorem bessel_trace_weighted_profile_gradient_bound {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m)
    (W : E → ℝ) (hW : ContDiff ℝ ∞ W) (hW₀ : ∀ y, 0 ≤ W y ∧ W y ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Z : E → ℝ), ContDiff ℝ ∞ Z →
      (∫⁻ v, ENNReal.ofReal (‖fderiv ℝ (besselTraceChartProfile x (fun y => W y*Z y)) v‖^2)) ≤
        C * ∫⁻ y in sphere (0 : E) 1,
          ENNReal.ofReal (‖Z y‖^2 + ‖Sampling.sphereVolumeGradient Z y‖^2) ∂(μHE[m] : Measure E) := by
  obtain ⟨A, hA, hEst⟩ := bessel_trace_cutoff_coordinate_energy hx hDim
  obtain ⟨K, hK⟩ := ((isCompact_sphere (0 : E) 1).image
    (Sampling.continuous_sphereVolumeGradient W (hW.of_le (by simp))).norm).bddAbove
  let D := 1+2*max 1 (K^2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨A * ENNReal.ofReal D, ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top, fun Z hZ => ?_⟩
  refine ((hEst _ ((hW.mul hZ).of_le (by simp))).2).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  have hGradC := (Sampling.continuous_sphereVolumeGradient Z (hZ.of_le (by simp))).norm.pow 2
  have hMeas : Measurable (fun y : E => ENNReal.ofReal (‖Z y‖^2 + ‖Sampling.sphereVolumeGradient Z y‖^2)) :=
    ((hZ.continuous.norm.pow 2).add hGradC).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' isClosed_sphere.measurableSet).mpr (ae_of_all _ fun y hy => ?_)
  have hBound : ‖Sampling.sphereVolumeGradient W y‖ ≤ K := hK ⟨y, hy, rfl⟩
  have hZ₀ : ‖W y * Z y‖ ≤ ‖Z y‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hW₀ y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW₀ y).2
  have hGrad : ‖Sampling.sphereVolumeGradient (fun y => W y*Z y) y‖ ≤
      ‖Sampling.sphereVolumeGradient Z y‖ + ‖Z y‖*K := by
    rw [bessel_trace_round_gradient_mul W Z (hW.differentiable (by simp)) (hZ.differentiable (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hW₀ y).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hW₀ y).2)
      (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hGrad 2
  have hSqZ := pow_le_pow_left₀ (norm_nonneg _) hZ₀ 2
  rw [← ENNReal.ofReal_mul hD]
  apply ENNReal.ofReal_le_ofReal
  let a := ‖Z y‖
  let b := ‖Sampling.sphereVolumeGradient Z y‖
  have hC : b^2 + (a*K)^2 ≤ max 1 (K^2)*(a^2+b^2) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left 1 (K^2)) (sq_nonneg b)
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 (K^2)) (sq_nonneg a)
    nlinarith
  change ‖W y*Z y‖^2 + ‖Sampling.sphereVolumeGradient (fun y => W y*Z y) y‖^2 ≤ D*(a^2+b^2)
  dsimp only [D]
  nlinarith [sq_nonneg (b-a*K), sq_nonneg b]

end YauGap.Spectral
