module

public import YauGap.Sampling.VolumeSphereRiesz
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace MeasureTheory Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The orthogonal hemisphere chart is smooth where the square-root
argument is strictly positive. -/
theorem contDiffAt_sphereVolumeChart (x : F) (u : (ℝ ∙ x)ᗮ) (hu : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ (sphereVolumeChart x) u := by
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h_sq : ContDiffAt ℝ ∞ (fun v : (ℝ ∙ x)ᗮ => 1 - ‖v‖ ^ 2) u :=
    contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have h_sqrt := (Real.contDiffAt_sqrt hpos.ne').comp u h_sq
  have h_coe : ContDiffAt ℝ ∞ (fun v : (ℝ ∙ x)ᗮ => (v : F)) u :=
    ((ℝ ∙ x)ᗮ : Submodule ℝ F).subtypeL.contDiff.contDiffAt
  exact (h_sqrt.smul contDiffAt_const).add h_coe

/-- A smooth global extension of the small coordinate disk, for use
in the Euclidean integral estimate. It agrees with the actual graph
on the closed half disk. -/
noncomputable def sphereVolumeChartBump (x : F) : ContDiffBump (0 : (ℝ ∙ x)ᗮ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def sphereVolumeSmoothChart (x : F) (u : (ℝ ∙ x)ᗮ) : F :=
  sphereVolumeChartBump x u • sphereVolumeChart x u

theorem sphereVolumeSmoothChart_eq (x : F) (u : (ℝ ∙ x)ᗮ) (hu : u ∈ closedBall 0 (1 / 2)) :
    sphereVolumeSmoothChart x u = sphereVolumeChart x u := by
  rw [sphereVolumeSmoothChart, (sphereVolumeChartBump x).one_of_mem_closedBall hu, one_smul]

theorem contDiff_sphereVolumeSmoothChart (x : F) : ContDiff ℝ ∞ (sphereVolumeSmoothChart x) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 1
  · exact ((sphereVolumeChartBump x).contDiffAt.smul (contDiffAt_sphereVolumeChart x u hu))
  · have h_open : IsOpen {v : (ℝ ∙ x)ᗮ | 3 / 4 < ‖v‖} :=
      isOpen_lt continuous_const continuous_norm
    have h_mem : u ∈ {v : (ℝ ∙ x)ᗮ | 3 / 4 < ‖v‖} :=
      lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 1) (le_of_not_gt hu)
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [h_open.mem_nhds h_mem] with v hv
    have h_zero : sphereVolumeChartBump x v = 0 := (sphereVolumeChartBump x).zero_of_le_dist (by
      change 3 / 4 ≤ dist v 0
      rw [dist_zero_right]
      exact hv.le)
    simp [sphereVolumeSmoothChart, h_zero]

/-- On the small disk, derivatives of the chart have no radial
component, since its image lies on the unit sphere there. -/
theorem inner_sphereVolumeChart_fderiv_eq_zero (x : F) (hx : ‖x‖ = 1)
    (u : (ℝ ∙ x)ᗮ) (hu : u ∈ ball 0 (1 / 2)) (v : (ℝ ∙ x)ᗮ) :
    ⟪sphereVolumeChart x u, fderiv ℝ (sphereVolumeChart x) u v⟫_ℝ = 0 := by
  let C := sphereVolumeChart x
  have h_u : ‖u‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hu
  have hd := (contDiffAt_sphereVolumeChart x u (by linarith)).differentiableAt (by simp)
  have h_inner := hd.hasFDerivAt.inner ℝ hd.hasFDerivAt
  have h_eq : (fun w => ⟪C w, C w⟫_ℝ) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    rw [real_inner_self_eq_norm_sq, norm_sphereVolumeChart_eq_one x hx w
      (by linarith [show ‖w‖ < 1 / 2 by simpa only [mem_ball, dist_zero_right] using hw]), one_pow]
  have h_zero := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u).congr_of_eventuallyEq h_eq).fderiv
  have h_app := congrArg (fun L : (ℝ ∙ x)ᗮ →L[ℝ] ℝ => L v) (h_inner.fderiv.symm.trans h_zero)
  change ⟪C u, fderiv ℝ C u v⟫_ℝ + ⟪fderiv ℝ C u v, C u⟫_ℝ = 0 at h_app
  rw [real_inner_comm (fderiv ℝ C u v) (C u)] at h_app
  rw [real_inner_comm]
  exact add_self_eq_zero.1 h_app

/-- The tangential part of the ambient gradient on the unit sphere. -/
noncomputable def sphereVolumeGradient (z : F → ℝ) (y : F) : F :=
  gradient z y - ⟪gradient z y, y⟫_ℝ • y

theorem continuous_sphereVolumeGradient (z : F → ℝ) (hz : ContDiff ℝ 1 z) :
    Continuous (sphereVolumeGradient z) := by
  have h_grad : Continuous (gradient z) :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp (hz.continuous_fderiv (by norm_num))
  exact h_grad.sub ((h_grad.inner continuous_id).smul continuous_id)

/-- The pullback of an ambiently smooth sphere function has a gradient
bounded by twice the actual sphere-tangential gradient. -/
theorem norm_fderiv_sphereVolumeSmoothChart_comp_le (Z : F → ℝ) (hZ : ContDiff ℝ 1 Z)
    (x : F) (hx : ‖x‖ = 1) (u : (ℝ ∙ x)ᗮ) (hu : u ∈ ball 0 (1 / 2)) :
    ‖fderiv ℝ (Z ∘ sphereVolumeSmoothChart x) u‖ ≤
      2 * ‖sphereVolumeGradient Z (sphereVolumeChart x u)‖ := by
  let C := sphereVolumeChart x
  have hu_norm : ‖u‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hu
  have hd := (contDiffAt_sphereVolumeChart x u (by linarith)).differentiableAt (by simp)
  have h_eq : (Z ∘ sphereVolumeSmoothChart x) =ᶠ[𝓝 u] Z ∘ C := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    change Z (sphereVolumeSmoothChart x v) = Z (C v)
    exact congrArg Z (sphereVolumeSmoothChart_eq x v (ball_subset_closedBall hv))
  have hderiv : fderiv ℝ (Z ∘ C) u = (fderiv ℝ Z (C u)).comp (fderiv ℝ C u) :=
    ((hZ.differentiable (by norm_num) (C u)).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
  have h_chart_norm : ‖fderiv ℝ C u‖ ≤ 2 := by
    exact_mod_cast norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hu)
      (lipschitzOnWith_sphereVolumeChart x hx)
  rw [h_eq.fderiv_eq, hderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := fderiv ℝ C u v
  have h_orth : ⟪C u, w⟫_ℝ = 0 := inner_sphereVolumeChart_fderiv_eq_zero x hx u hu v
  have h_eq_tan : fderiv ℝ Z (C u) w = ⟪sphereVolumeGradient Z (C u), w⟫_ℝ := by
    rw [sphereVolumeGradient, inner_sub_left, real_inner_smul_left, h_orth, mul_zero, sub_zero,
      inner_gradient_left]
  have h_w : ‖w‖ ≤ 2 * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h_chart_norm (norm_nonneg _))
  change |fderiv ℝ Z (C u) w| ≤ (2 * ‖sphereVolumeGradient Z (C u)‖) * ‖v‖
  rw [h_eq_tan]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h_w (norm_nonneg _)).trans_eq
    (by ring))

variable [MeasurableSpace F] [BorelSpace F]

/-- The local oscillation bound on the actual unit sphere for a smooth
ambient extension, expressed in terms of the tangential gradient. -/
theorem abs_sub_smooth_sphereChartAverage_le_surface
    (Z : F → ℝ) (hZ : ContDiff ℝ 1 Z) (x : F) (hx : ‖x‖ = 1) (n : ℕ) (hn : 0 < n)
    (h_dim : Module.finrank ℝ F = n + 1 + 1) {r : ℝ} (hr : 0 < r) (hr_small : 3 * r ≤ 1 / 2)
    (y : F) (hy : y ∈ sphere (0 : F) 1 ∩ ball x r) :
    ENNReal.ofReal |Z y - (∫ v in ball 0 r, Z (sphereVolumeChart x v) ∂sphereChartPullback x (n + 1)) /
      (sphereChartPullback x (n + 1)).real (ball 0 r)| ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) /
        ((n + 1 : ℝ) * (volumeChartUnitBall (n + 1)).toReal)) * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n)) *
      ∫⁻ w in sphere (0 : F) 1, ENNReal.ofReal ‖sphereVolumeGradient Z w‖ * volumeSegmentKernel n (2 * r) w y
        ∂(μHE[n + 1] : Measure F) := by
  let z := Z ∘ sphereVolumeSmoothChart x
  let f (w : F) := ENNReal.ofReal ‖sphereVolumeGradient Z w‖
  have hz : ContDiff ℝ 1 z := hZ.comp ((contDiff_sphereVolumeSmoothChart x).of_le (by simp))
  have hf : Measurable f := (continuous_sphereVolumeGradient Z hZ).norm.measurable.ennreal_ofReal
  have h_r : r ≤ 1 / 2 := by linarith
  obtain ⟨u, hu, rfl⟩ := (sphereVolumeChart_ball_sandwich x hx hr h_r).2 hy
  have hGrad (v : (ℝ ∙ x)ᗮ) (hv : v ∈ ball 0 (3 * r)) :
      ENNReal.ofReal ‖fderiv ℝ z v‖ ≤ 2 * f (sphereVolumeChart x v) := by
    have h_v := ball_subset_ball hr_small hv
    have h := ENNReal.ofReal_le_ofReal (norm_fderiv_sphereVolumeSmoothChart_comp_le Z hZ x hx v h_v)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
    exact h
  have h := abs_sub_sphereChartAverage_le_surface x hx n hn h_dim hr hr_small u hu z hz f hf 2 hGrad
  have h_eq (v : (ℝ ∙ x)ᗮ) (hv : v ∈ ball 0 r) : z v = Z (sphereVolumeChart x v) :=
    congrArg Z (sphereVolumeSmoothChart_eq x v (ball_subset_closedBall (ball_subset_ball h_r hv)))
  rw [h_eq u hu, setIntegral_congr_fun measurableSet_ball h_eq] at h
  exact h

end YauGap.Sampling
