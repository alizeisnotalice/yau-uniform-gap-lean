module

public import YauGap.Limit.RescaledCompactArea
public import YauGap.Limit.RescaledMovingChart
public import YauGap.Limit.RescaledCoefficient

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function InnerProductSpace Metric Set

namespace YauGap.Limit

open Geometry

variable {n : ℕ}

/-- Uniform convergence of the Euclidean norms of the actual conormals at moving
centers. On the interface this uses the geometric unit tangent normals; elsewhere
the prescribed fill is already a unit vector. -/
theorem tendstoUniformlyOn_filledChartConormal_rotated
    {X : E (n + 1) → E (n + 2)} (hX : ContDiff ℝ 1 X)
    (hXreg : ∀ x, Injective (fderiv ℝ X x)) (hXSphere : ∀ x, ‖X x‖ = 1)
    (hX₀ : ∀ v, ‖fderiv ℝ X 0 v‖ = ‖v‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) {K : Set (E (n + 1))} (hK : Bornology.IsBounded K)
    (M : ℕ → Set (E (n + 2))) (ν : ℕ → E (n + 2) → E (n + 2))
    (hν : ∀ i q, q ∈ M i → ‖ν i q‖ = 1 ∧ ν i q ∈ sphereTangentPlane q)
    (e : sphere (0 : E (n + 1)) 1) :
    TendstoUniformlyOn
      (fun i x => ‖filledChartConormal (M i) (fun y => B i (X (r i • y)))
        (fun y => fderiv ℝ (B i ∘ X) (r i • y)) (ν i) e x‖) (fun _ => 1) atTop K := by
  have hXd := hX.differentiable (by simp)
  have hD := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dilate_of_continuousAt hK (hX.continuous_fderiv (by simp)).continuousAt hr)
  have hdf (i : ℕ) (x : E (n + 1)) :
      fderiv ℝ (B i ∘ X) x = (B i).toContinuousLinearMap ∘L fderiv ℝ X x :=
    ((B i).toContinuousLinearMap.hasFDerivAt.comp x (hXd x).hasFDerivAt).fderiv
  have h₀ (i : ℕ) (v : E (n + 1)) : ‖fderiv ℝ (B i ∘ X) 0 v‖ = ‖v‖ := by
     rw [hdf,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, (B i).norm_map, hX₀]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hD ε hε] with i hi x hx
  let q := B i (X (r i • x))
  classical
  by_cases hq : q ∈ M i
  · have hbase : Injective (fderiv ℝ (B i ∘ X) (r i • x)) := by
      rw [hdf]
      exact (B i).injective.comp (hXreg _)
    have hSphere : ∀ᶠ y in 𝓝 (r i • x), ‖(B i ∘ X) y‖ = 1 :=
      Eventually.of_forall fun y => ((B i).norm_map (X y)).trans (hXSphere y)
    have hTan := range_fderiv_eq_sphereTangentPlane
      ((B i).toContinuousLinearMap.differentiableAt.comp _ (hXd _)) hSphere hbase
    have hMem : ν i q ∈ range (fderiv ℝ (B i ∘ X) (r i • x)) := by
      change ν i q ∈ LinearMap.range (fderiv ℝ (B i ∘ X) (r i • x)).toLinearMap
      exact hTan.symm ▸ (hν i q hq).2
    have hdiff : ‖fderiv ℝ (B i ∘ X) (r i • x) - fderiv ℝ (B i ∘ X) 0‖ < ε := by
      rw [norm_fderiv_comp_isometry_sub_center hXd]
      simpa only [dist_comm, dist_eq_norm] using hi x hx
    have hBound := abs_norm_adjoint_normal_sub_one_le _ _ (h₀ i) _ (hν i q hq).1 hMem
    have he :
        filledChartConormal (M i) (fun y => B i (X (r i • y)))
          (fun y => fderiv ℝ (B i ∘ X) (r i • y)) (ν i) e x =
          ContinuousLinearMap.adjoint (fderiv ℝ (B i ∘ X) (r i • x)) (ν i q) := by
      exact piecewise_eq_of_mem _ _ _ hq
    simpa only [he, Real.dist_eq, abs_sub_comm] using hBound.trans_lt hdiff
  · have he :
        filledChartConormal (M i) (fun y => B i (X (r i • y)))
          (fun y => fderiv ℝ (B i ∘ X) (r i • y)) (ν i) e x = e.val := by
      exact piecewise_eq_of_notMem _ _ _ hq
    rw [he, mem_sphere_zero_iff_norm.mp e.property, dist_self]
    exact hε

end YauGap.Limit
