module

public import YauGap.Sampling.VolumeSphereSmooth

@[expose] public section

open Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual chart pullback controls integrals of any nonnegative
coordinate budget pointwise dominated by a spherical budget. -/
theorem bessel_trace_chart_volume_le {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m)
    {r : ℝ} (hr : r ≤ 1/2) (a : ((ℝ ∙ x)ᗮ : Submodule ℝ E) → ℝ≥0∞)
    (f : E → ℝ≥0∞) (hf : Measurable f) (C : ℝ≥0∞)
    (hPoint : ∀ v ∈ ball 0 r, a v ≤ C * f (Sampling.sphereVolumeChart x v)) :
    (∫⁻ v in ball 0 r, a v) ≤ C *
      ∫⁻ y in sphere (0 : E) 1, f y ∂(μHE[m] : Measure E) := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ E)
  let ψ := Sampling.sphereVolumeChart x
  let U := ball (0 : T) r
  have hImage : ψ '' U ⊆ sphere (0 : E) 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have h : ‖v‖ < r := by simpa only [U, mem_ball, dist_zero_right] using hv
    rw [mem_sphere, dist_zero_right]
    exact Sampling.norm_sphereVolumeChart_eq_one x hx v (by linarith)
  have hμ : (volume : Measure T).restrict U ≤ (Sampling.sphereChartPullback x m).restrict U := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hDim]
    exact (Sampling.sphereChartPullback_restrict_comparison x hx m hr).1
  have hMeas : Measurable (fun v : T => f (ψ v)) :=
    hf.comp (Sampling.measurableEmbedding_sphereVolumeChart x).measurable
  calc
    _ ≤ ∫⁻ v in U, C * f (ψ v) :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
        (ae_of_all _ hPoint))
    _ ≤ ∫⁻ v in U, C * f (ψ v) ∂Sampling.sphereChartPullback x m :=
      lintegral_mono' hμ le_rfl
    _ = C * ∫⁻ y in ψ '' U, f y ∂(μHE[m] : Measure E) := by
      rw [lintegral_const_mul _ hMeas, Sampling.setLIntegral_sphereChartPullback_eq_image x m U f hf]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hImage) _

/-- The real derivative after pulling back a smooth ambient function is
the pairing of the spherical tangential gradient with the chart
tangent. This identifies coordinate weak jets through strong (L^2)
approximants. -/
theorem bessel_trace_chart_derivative (Z : E → ℝ) (hZ : ContDiff ℝ 1 Z)
    {x : E} (hx : ‖x‖ = 1) (v : ((ℝ ∙ x)ᗮ : Submodule ℝ E))
    (hv : v ∈ ball 0 (1/2)) (w : ((ℝ ∙ x)ᗮ : Submodule ℝ E)) :
    fderiv ℝ (Z ∘ Sampling.sphereVolumeChart x) v w =
      ⟪Sampling.sphereVolumeGradient Z (Sampling.sphereVolumeChart x v),
        fderiv ℝ (Sampling.sphereVolumeChart x) v w⟫_ℝ := by
  have hv' : ‖v‖ < 1/2 := by simpa only [mem_ball, dist_zero_right] using hv
  have hd := (Sampling.contDiffAt_sphereVolumeChart x v (by linarith)).differentiableAt (by simp)
  rw [((hZ.differentiable (by norm_num) (Sampling.sphereVolumeChart x v)).hasFDerivAt.comp
    v hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  rw [Sampling.sphereVolumeGradient, inner_sub_left, real_inner_smul_left,
    Sampling.inner_sphereVolumeChart_fderiv_eq_zero x hx v hv w, mul_zero, sub_zero,
    inner_gradient_left]

/-- Coordinate (L^2) error of an actual line derivative is bounded
by the surface (L^2) error of the tangential gradient approximant. -/
theorem bessel_trace_chart_derivative_error (Z : E → ℝ) (hZ : ContDiff ℝ 1 Z)
    (G : E → E) (hG : Measurable G)
    {x : E} (hx : ‖x‖ = 1) {m : ℕ}
    (hDim : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ E) = m)
    (w : ((ℝ ∙ x)ᗮ : Submodule ℝ E)) :
    (∫⁻ v in ball 0 (1/2), ENNReal.ofReal
      (‖fderiv ℝ (Z ∘ Sampling.sphereVolumeChart x) v w -
          ⟪G (Sampling.sphereVolumeChart x v),
            fderiv ℝ (Sampling.sphereVolumeChart x) v w⟫_ℝ‖^2)) ≤
      ENNReal.ofReal ((2 * ‖w‖)^2) *
        ∫⁻ y in sphere (0 : E) 1,
          ENNReal.ofReal (‖Sampling.sphereVolumeGradient Z y - G y‖^2) ∂(μHE[m] : Measure E) := by
  let ψ := Sampling.sphereVolumeChart x
  have hMeas : Measurable (fun y =>
      ENNReal.ofReal (‖Sampling.sphereVolumeGradient Z y - G y‖^2)) :=
    (((Sampling.continuous_sphereVolumeGradient Z hZ).measurable.sub hG).norm.pow_const _).ennreal_ofReal
  apply bessel_trace_chart_volume_le hx hDim le_rfl _ _ hMeas
  intro v hv
  rw [bessel_trace_chart_derivative Z hZ hx v hv w, ← inner_sub_left]
  have hNorm : ‖fderiv ℝ ψ v‖ ≤ 2 := by
    exact_mod_cast norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hv)
      (Sampling.lipschitzOnWith_sphereVolumeChart x hx)
  have hW : ‖fderiv ℝ ψ v w‖ ≤ 2 * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hInner := (abs_real_inner_le_norm
    (Sampling.sphereVolumeGradient Z (ψ v) - G (ψ v)) (fderiv ℝ ψ v w)).trans
      (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
  rw [← ENNReal.ofReal_mul (sq_nonneg (2 * ‖w‖)), ← mul_pow, mul_comm]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs, ψ] using hInner) 2)

end YauGap.Spectral
