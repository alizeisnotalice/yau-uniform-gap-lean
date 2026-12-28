module

public import YauGap.Spectral.BesselTraceVolume
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def besselTraceLocalCutoff (x : E) :
    ContDiffBump (0 : ((ℝ ∙ x)ᗮ : Submodule ℝ E)) :=
  ⟨1/4, 3/8, by norm_num, by norm_num⟩

noncomputable def besselTraceChartProfile (x : E) (Z : E → ℝ)
    (v : ((ℝ ∙ x)ᗮ : Submodule ℝ E)) : ℝ :=
  besselTraceLocalCutoff x v * Z (Sampling.sphereVolumeSmoothChart x v)

omit [MeasurableSpace E] [BorelSpace E] in
theorem bessel_trace_chart_profile_smooth (x : E) {Z : E → ℝ} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (besselTraceChartProfile x Z) :=
  (besselTraceLocalCutoff x).contDiff.mul (hZ.comp (Sampling.contDiff_sphereVolumeSmoothChart x))

omit [MeasurableSpace E] [BorelSpace E] in
theorem bessel_trace_chart_profile_compact (x : E) (Z : E → ℝ) :
    HasCompactSupport (besselTraceChartProfile x Z) := by
  apply (besselTraceLocalCutoff x).hasCompactSupport.of_isClosed_subset isClosed_closure
  exact closure_mono (fun v hv hb => hv (show besselTraceChartProfile x Z v = 0 from by
    rw [besselTraceChartProfile, hb, zero_mul]))

/-- The chart profile and its derivative have controlled Euclidean
energies in terms of the actual sphere (L^2) and tangent energies. -/
theorem bessel_trace_cutoff_coordinate_energy {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (Z : E → ℝ), ContDiff ℝ 1 Z →
      (∫⁻ v, ENNReal.ofReal (‖besselTraceChartProfile x Z v‖^2)) ≤
        (∫⁻ y in sphere (0 : E) 1, ENNReal.ofReal (‖Z y‖^2) ∂(μHE[m] : Measure E)) ∧
      (∫⁻ v, ENNReal.ofReal (‖fderiv ℝ (besselTraceChartProfile x Z) v‖^2)) ≤
        C * ∫⁻ y in sphere (0 : E) 1,
          ENNReal.ofReal (‖Z y‖^2 + ‖Sampling.sphereVolumeGradient Z y‖^2) ∂(μHE[m] : Measure E) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ E)
  let θ := besselTraceLocalCutoff x
  let ψ := Sampling.sphereVolumeChart x
  let U := ball (0 : T) (1/2)
  have hθ : ContDiff ℝ 1 θ := θ.contDiff
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : T) (1/2)).image
    (hθ.continuous_fderiv (by norm_num)).norm).bddAbove
  let L := max (K^2) 4
  refine ⟨ENNReal.ofReal (2*L), ENNReal.ofReal_ne_top, fun Z hZ => ?_⟩
  let f := besselTraceChartProfile x Z
  have hψs : ContDiff ℝ 1 (Sampling.sphereVolumeSmoothChart x) :=
    (Sampling.contDiff_sphereVolumeSmoothChart x).of_le (by simp)
  have hfOut (v : T) (hv : v ∉ U) : f =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
    have hv' : (1/2 : ℝ) ≤ ‖v‖ := le_of_not_gt fun h => hv (by
      simpa only [U, mem_ball, dist_zero_right] using h)
    have hl : θ.rOut < ‖v‖ := (by norm_num : (3/8 : ℝ) < 1/2).trans_le hv'
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hl] with w hw
    change θ w * Z (Sampling.sphereVolumeSmoothChart x w) = 0
    rw [θ.zero_of_le_dist (by simpa only [dist_zero_right] using hw.le), zero_mul]
  have hRestrict (a : T → ℝ≥0∞) (ha : ∀ v ∉ U, a v = 0) : (∫⁻ v, a v) = ∫⁻ v in U, a v := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, ha v hv]
  constructor
  · change (∫⁻ v, ENNReal.ofReal (‖f v‖^2)) ≤ _
    rw [hRestrict _ (fun v hv => by
      rw [(hfOut v hv).self_of_nhds, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero])]
    rw [← one_mul (∫⁻ y in sphere (0 : E) 1, ENNReal.ofReal (‖Z y‖^2) ∂(μHE[m] : Measure E))]
    apply bessel_trace_chart_volume_le hx hDim le_rfl _
      (fun y => ENNReal.ofReal (‖Z y‖^2)) (hZ.continuous.norm.pow 2).measurable.ennreal_ofReal
    intro v hv
    change ENNReal.ofReal (‖θ v * Z (Sampling.sphereVolumeSmoothChart x v)‖^2) ≤ _
    rw [Sampling.sphereVolumeSmoothChart_eq x v (ball_subset_closedBall hv), norm_mul, one_mul,
      Real.norm_of_nonneg θ.nonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg θ.nonneg (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) θ.le_one) 2)
  · change (∫⁻ v, ENNReal.ofReal (‖fderiv ℝ f v‖^2)) ≤ _
    rw [hRestrict _ (fun v hv => by
      rw [(hfOut v hv).fderiv_eq, fderiv_const_apply]
      change ENNReal.ofReal (‖(0 : T →L[ℝ] ℝ)‖^2) = 0
      rw [ContinuousLinearMap.opNorm_zero]
      norm_num)]
    have hGrad := Sampling.continuous_sphereVolumeGradient Z hZ
    have hMeas : Measurable (fun y =>
        ENNReal.ofReal (‖Z y‖^2 + ‖Sampling.sphereVolumeGradient Z y‖^2)) :=
      ((hZ.continuous.norm.pow 2).add (hGrad.norm.pow 2)).measurable.ennreal_ofReal
    apply bessel_trace_chart_volume_le hx hDim le_rfl _ _ hMeas
    intro v hv
    have hKbound : ‖fderiv ℝ θ v‖ ≤ K := hK ⟨v, ball_subset_closedBall hv, rfl⟩
    let vZ := ‖Z (ψ v)‖
    let vG := ‖Sampling.sphereVolumeGradient Z (ψ v)‖
    have hΨ := Sampling.norm_fderiv_sphereVolumeSmoothChart_comp_le Z hZ x hx v hv
    have hPoint : ‖fderiv ℝ f v‖ ≤ K * vZ + 2 * vG := by
      change ‖fderiv ℝ (fun w => θ w * (Z ∘ Sampling.sphereVolumeSmoothChart x) w) v‖ ≤ _
      rw [fderiv_fun_mul (hθ.differentiable (by norm_num) v)
        ((hZ.comp hψs).differentiable (by norm_num) v)]
      refine (norm_add_le (θ v • fderiv ℝ (Z ∘ Sampling.sphereVolumeSmoothChart x) v)
        ((Z ∘ Sampling.sphereVolumeSmoothChart x) v • fderiv ℝ θ v)).trans ?_
      refine (add_le_add
        (ContinuousLinearMap.opNorm_smul_le (θ v) (fderiv ℝ (Z ∘ Sampling.sphereVolumeSmoothChart x) v))
        (ContinuousLinearMap.opNorm_smul_le ((Z ∘ Sampling.sphereVolumeSmoothChart x) v)
          (fderiv ℝ θ v))).trans ?_
      rw [Real.norm_of_nonneg (θ.nonneg (x := v))]
      change θ v * ‖fderiv ℝ (Z ∘ Sampling.sphereVolumeSmoothChart x) v‖ +
        ‖Z (Sampling.sphereVolumeSmoothChart x v)‖ * ‖fderiv ℝ θ v‖ ≤ _
      rw [Sampling.sphereVolumeSmoothChart_eq x v (ball_subset_closedBall hv)]
      have hLeft := mul_le_mul_of_nonneg_left hKbound (norm_nonneg (Z (ψ v)))
      have hRight := (mul_le_of_le_one_left (norm_nonneg
        (fderiv ℝ (Z ∘ Sampling.sphereVolumeSmoothChart x) v)) (θ.le_one (x := v))).trans hΨ
      simpa only [add_comm, mul_comm, vZ, vG] using add_le_add hLeft hRight
    have hP : (K * vZ + 2 * vG)^2 ≤ (2*L) * (vZ^2 + vG^2) := by
      calc
        _ ≤ 2 * ((K*vZ)^2 + (2*vG)^2) := by nlinarith [sq_nonneg (K*vZ-2*vG)]
        _ = 2 * (K^2 * vZ^2 + 4 * vG^2) := by ring
        _ ≤ 2 * (L*vZ^2 + L*vG^2) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = _ := by ring
    rw [← ENNReal.ofReal_mul (by dsimp [L]; positivity : 0 ≤ 2*L)]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ (norm_nonneg (fderiv ℝ f v)) hPoint 2).trans hP)

end YauGap.Spectral
