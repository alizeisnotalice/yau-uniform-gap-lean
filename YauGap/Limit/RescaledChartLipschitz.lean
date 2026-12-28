module

public import YauGap.Limit.RescaledPoissonLimits
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section

open scoped ContDiff NNReal Topology
open Filter Function Metric Set

namespace YauGap.Limit

variable {n : ℕ} {K : Set (E (n + 1))}

/-- On the fixed compact convex chart window, physical distances between rescaled
points are bounded by twice the length scale times the coordinate distance. -/
theorem SphericalPoissonChartData.lipschitzOn_chart_eventually
    (D : ℕ → SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (hX : ContDiff ℝ 1 X) (hX₀ : ∀ w, ‖fderiv ℝ X 0 w‖ = ‖w‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    {W : Set (E (n + 1))} (hW : Bornology.IsBounded W) (hConv : Convex ℝ W) (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, LipschitzOnWith ⟨2 * (D i).radius, mul_nonneg (by norm_num) (D i).radius_pos.le⟩ (D i).chart.point W := by
  have hXd := hX.differentiable (by simp)
  have hTol := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dilate_of_continuousAt hW (hX.continuous_fderiv (by simp)).continuousAt hr)
    1 zero_lt_one
  filter_upwards [hTol] with i hi
  let P := fderiv ℝ (B i ∘ X) 0
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have he : fderiv ℝ (B i ∘ X) 0 = (B i).toContinuousLinearMap ∘L fderiv ℝ X 0 :=
      ((B i).toContinuousLinearMap.hasFDerivAt.comp 0 (hXd 0).hasFDerivAt).fderiv
    change ‖(fderiv ℝ (B i ∘ X) 0) v‖ ≤ _
    rw [he, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      (B i).norm_map, hX₀, one_mul]
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => ((D i).chart.smooth_point.differentiable (by simp)) x) ?_ hConv
  intro x hx
  have hDiff : ‖(D i).unscaledDerivative x - P‖ ≤ 1 := by
    change ‖(D i).unscaledDerivative x - fderiv ℝ (B i ∘ X) 0‖ ≤ 1
    rw [(D i).unscaledDerivative_eq_rotated (B i) (hPoint i),
      norm_fderiv_comp_isometry_sub_center hXd]
    exact le_of_lt (by simpa only [dist_comm, dist_eq_norm] using hi x hx)
  have hA : ‖(D i).unscaledDerivative x‖ ≤ 2 :=
    (norm_le_norm_add_norm_sub' _ _).trans (by simpa only [one_add_one_eq_two] using add_le_add hP hDiff)
  have hDy : ‖fderiv ℝ (D i).chart.point x‖ ≤ 2 * (D i).radius := by
    rw [(D i).derivative_eq x, norm_smul, Real.norm_of_nonneg (D i).radius_pos.le, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hA (D i).radius_pos.le
  exact_mod_cast hDy

end YauGap.Limit
