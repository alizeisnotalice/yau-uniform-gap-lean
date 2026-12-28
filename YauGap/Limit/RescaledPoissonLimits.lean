module

public import YauGap.Limit.RescaledPoissonEnergy
public import YauGap.Limit.RescaledConormalControl
public import YauGap.Limit.RescaledConnectionTest

@[expose] public noncomputable section

open scoped BigOperators ContDiff NNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {K : Set (E (n + 1))}

/-- For charts obtained by moving one reference chart, the normalization by the
length scale removes its full volume factor. The remaining density converges uniformly
on bounded coordinate windows. -/
theorem SphericalPoissonChartData.density_tendsto_rotated
    (D : ℕ → SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (hX : ContDiff ℝ 1 X) (hGram : Area.chartGram X 0 = 1)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hK : Bornology.IsBounded K) (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i => (D i).density) (fun _ => 1) atTop K := by
  have hEq (i : ℕ) (x : E (n + 1)) :
      (D i).density x = Area.jacobian (B i ∘ X) ((D i).radius • x) := by
    unfold SphericalPoissonChartData.density
    rw [hPoint]
    change ((D i).radius ^ (n + 1))⁻¹ *
      Area.jacobian (fun y => (B i ∘ X) ((D i).radius • y)) x = _
    rw [chartJacobian_dilate _ _ (D i).radius_pos.le, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (D i).radius_pos.ne'), one_mul]
  rw [show (fun i => (D i).density) =
      (fun i x => Area.jacobian (B i ∘ X) ((D i).radius • x)) from funext fun i => funext (hEq i)]
  exact rotated_rescaled_chartJacobian_tendsto hX hGram B hK hr


theorem SphericalPoissonChartData.unscaledDerivative_eq_rotated
    (D : SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (B : E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : D.chart.point = fun x => B (X (D.radius • x))) (x : E (n + 1)) :
    D.unscaledDerivative x = fderiv ℝ (B ∘ X) (D.radius • x) := by
  unfold SphericalPoissonChartData.unscaledDerivative
  rw [hPoint]
  change D.radius⁻¹ • fderiv ℝ (fun y => (B ∘ X) (D.radius • y)) x = _
  rw [fderiv_comp_smul, inv_smul_smul₀ D.radius_pos.ne']

/-- The actual conormal in each sequential Poisson chart is the one computed from the
undilated rotated differential and the geometric interface normal. -/
theorem SphericalPoissonChartData.conormal_tendsto_rotated
    (D : ℕ → SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (hX : ContDiff ℝ 1 X) (hXreg : ∀ x, Injective (fderiv ℝ X x))
    (hXSphere : ∀ x, ‖X x‖ = 1)
    (hX₀ : ∀ v, ‖fderiv ℝ X 0 v‖ = ‖v‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hK : Bornology.IsBounded K) (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0))
    (e : sphere (0 : E (n + 1)) 1) :
    TendstoUniformly (fun i z => ‖(D i).conormal e z‖) (fun _ => 1) atTop := by
  have hDer (i : ℕ) := (D i).unscaledDerivative_eq_rotated (B i) (hPoint i)
  have hNormal (i : ℕ) (q : E (n + 2)) (hq : q ∈ (D i).interface) :
      ‖(D i).normal q‖ = 1 ∧ (D i).normal q ∈ sphereTangentPlane q := by
    rw [(D i).normal_eq hq]
    have h := outwardSphereNormal_spec (D i).hypersurface (D i).separation hq
    exact ⟨h.1, h.2.2.1⟩
  have h := tendstoUniformlyOn_filledChartConormal_rotated hX hXreg hXSphere hX₀ B hr hK
    (fun i => (D i).interface) (fun i => (D i).normal) hNormal e
  have hEq (i : ℕ) (x : K) :
      (D i).conormal e x = filledChartConormal (D i).interface
        (fun y => B i (X ((D i).radius • y)))
        (fun y => fderiv ℝ (B i ∘ X) ((D i).radius • y)) (D i).normal e x.val := by
    unfold SphericalPoissonChartData.conormal
    rw [hPoint, funext (hDer i)]
  simp only [hEq]
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h

private theorem chartCovector_apply_connection
    (X : E (n + 1) → E (n + 2)) (x v : E (n + 1)) (p : E (n + 1) →L[ℝ] ℝ) :
    p (WithLp.toLp 2 (chartConnectionCoord X x v)) =
      ∑ j, chartConnectionCoord X x v j * p (coordinateVector j) := by
  have he := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr
    (WithLp.toLp 2 (chartConnectionCoord X x v))
  rw [← he, map_sum]
  simp [coordinateVector, smul_eq_mul]

/-- Off the null interface, the connection correction is the actual derivative of
the glued coordinate potential applied to the Christoffel vector. -/
theorem SphericalPoissonChartData.ae_christoffel_eq_sum
    (D : SphericalPoissonChartData n K) (hK : MeasurableSet K) (v : E (n + 1)) :
    (D.christoffel v) =ᵐ[volume.restrict K] (fun x =>
      ∑ j, chartConnectionCoord D.chart.point x v j * fderiv ℝ D.value x (coordinateVector j)) := by
  filter_upwards [ae_chart_avoids_spherical_interface D.hypersurface
    D.chart.smooth_point.continuous D.chart.regular hK (subset_univ K)] with x hx
  have hBoth : D.chart.point x ∈ region D.interface D.sides false ∪ region D.interface D.sides true := by
    rw [region_union]
    exact ⟨by simpa [Round, unitSphere, Metric.mem_sphere] using D.chart.sphere_point x, hx⟩
  have hside (s : Bool) (hs : D.chart.point x ∈ region D.interface D.sides s) :
      D.christoffel v x = ∑ j, chartConnectionCoord D.chart.point x v j *
        fderiv ℝ D.value x (coordinateVector j) := by
    obtain ⟨O, hO, hreg⟩ := D.separation.region_open D.hypersurface s
    have hN := D.chart.smooth_point.continuous.continuousAt.tendsto.eventually
      (hO.mem_nhds ((hreg ▸ hs).2))
    have heq : D.value =ᶠ[𝓝 x] D.chambers s ∘ D.chart.point := by
      filter_upwards [hN] with y hy
      exact eqOn_glueSphereRegions D.chambers s (hreg.symm ▸
        ⟨by simpa [Round, unitSphere, Metric.mem_sphere] using D.chart.sphere_point y, hy⟩)
    change glueSphereRegions D.interface D.sides (fun s _ => fderiv ℝ (D.chambers s ∘ D.chart.point)
      x (WithLp.toLp 2 (chartConnectionCoord D.chart.point x v))) (D.chart.point x) = _
    rw [eqOn_glueSphereRegions (fun s _ => fderiv ℝ (D.chambers s ∘ D.chart.point)
      x (WithLp.toLp 2 (chartConnectionCoord D.chart.point x v))) s hs, heq.fderiv_eq,
      chartCovector_apply_connection]
  exact hBoth.elim (hside false) (hside true)

/-- The local Lipschitz estimate of the actual coordinate potentials and the
moving chart Christoffel estimate give the lower order smallness in the blow-up. -/
theorem SphericalPoissonChartData.christoffel_eventually_small_rotated
    (D : ℕ → SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (hX : ContDiff ℝ 2 X) (hGram : Area.chartGram X 0 = 1)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hK : Bornology.IsBounded K) (hKm : MeasurableSet K)
    (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0))
    {U : Set (E (n + 1))} (hU : IsOpen U) (hKU : K ⊆ U)
    {L : ℝ≥0} (hLip : ∀ᶠ i in atTop, LipschitzOnWith L (D i).value U)
    (v : E (n + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict K, ‖(D i).christoffel v x‖ ≤ ε := by
  let Γ (j : Fin (n + 1)) (i : ℕ) (x : E (n + 1)) :=
    chartConnectionCoord (D i).chart.point x v j
  let p (i : ℕ) (x : E (n + 1)) := fderiv ℝ (D i).value x
  have hΓ (j : Fin (n + 1)) : TendstoUniformlyOn (Γ j) (fun _ => 0) atTop K := by
    simpa only [Γ, hPoint] using rotated_rescaled_chartConnection_tendsto hX hGram B hK hr
      (Eventually.of_forall fun i => (D i).radius_pos.ne') v j
  have hp : ∀ᶠ i in atTop, ∀ᵐ x ∂volume.restrict K, ‖p i x‖ ≤ (L : ℝ) := by
    filter_upwards [hLip] with i hi
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hKm] with x hx
    exact norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds (hKU hx)) hi
  have h := chartConnection_contraction_eventually_small (volume : Measure (E (n + 1))) hKm hΓ hp ε hε
  filter_upwards [h] with i hi
  filter_upwards [hi, (D i).ae_christoffel_eq_sum hKm v] with x hx hEq
  rw [hEq]
  exact hx

/-- A single fixed tangent model controls the rescaled chart differentials at the
moving centers. -/
theorem SphericalPoissonChartData.unscaledDerivative_eventually_le
    (D : ℕ → SphericalPoissonChartData n K) {X : E (n + 1) → E (n + 2)}
    (hX : ContDiff ℝ 1 X) (hX₀ : ∀ w, ‖fderiv ℝ X 0 w‖ = ‖w‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hK : Bornology.IsBounded K) (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0)) (v : E (n + 1)) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ‖(D i).unscaledDerivative x v‖ ≤ 2 * ‖v‖ := by
  have hXd := hX.differentiable (by simp)
  have hTol := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_dilate_of_continuousAt hK (hX.continuous_fderiv (by simp)).continuousAt hr)
    1 zero_lt_one
  filter_upwards [hTol] with i hi x hx
  let P := fderiv ℝ (B i ∘ X) 0
  have hP : ‖P v‖ = ‖v‖ := by
    have he : fderiv ℝ (B i ∘ X) 0 = (B i).toContinuousLinearMap ∘L fderiv ℝ X 0 :=
      ((B i).toContinuousLinearMap.hasFDerivAt.comp 0 (hXd 0).hasFDerivAt).fderiv
    change ‖(fderiv ℝ (B i ∘ X) 0) v‖ = _
    rw [he, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      (B i).norm_map, hX₀]
  have hDiff : ‖(D i).unscaledDerivative x - P‖ ≤ 1 := by
    change ‖(D i).unscaledDerivative x - fderiv ℝ (B i ∘ X) 0‖ ≤ 1
    rw [(D i).unscaledDerivative_eq_rotated (B i) (hPoint i),
      norm_fderiv_comp_isometry_sub_center hXd]
    exact le_of_lt (by simpa only [dist_comm, dist_eq_norm] using hi x hx)
  calc
    _ ≤ ‖P v‖ + ‖((D i).unscaledDerivative x - P) v‖ := by
      simpa only [sub_apply] using norm_le_norm_add_norm_sub' ((D i).unscaledDerivative x v) (P v)
    _ ≤ ‖v‖ + 1 * ‖v‖ := by
      rw [hP]
      exact add_le_add le_rfl (((D i).unscaledDerivative x - P).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right hDiff (norm_nonneg v)))
    _ = _ := by ring

/-- Actual rotated chart data meet the covariant blow-up interface under the physical
energy and local Lipschitz bounds. The metric, normal, residual, and weak-test fields
are supplied by the sphere and its actual Poisson equation. -/
def covariantBlowupTests_of_rotated_sphericalPoisson {θ : ℝ} (hθ : 0 < θ)
    (D : ℕ → SphericalPoissonChartData n (jointOuterBall n θ)) (hn : 1 ≤ n)
    (e : sphere (0 : E (n + 1)) 1)
    {X : E (n + 1) → E (n + 2)} (hX : ContDiff ℝ 2 X) (hGram : Area.chartGram X 0 = 1)
    (hXreg : ∀ x, Injective (fderiv ℝ X x)) (hXSphere : ∀ x, ‖X x‖ = 1)
    (hX₀ : ∀ v, ‖fderiv ℝ X 0 v‖ = ‖v‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0))
    {U : Set (E (n + 1))} (hU : IsOpen U) (hKU : jointOuterBall n θ ⊆ U)
    {L : ℝ≥0} (hLip : ∀ᶠ i in atTop, LipschitzOnWith L (D i).value U)
    (hRad : ∀ i s q, q ∈ closure (region (D i).interface (D i).sides s) →
      ∀ᶠ y in 𝓝 q, fderiv ℝ ((D i).chambers s) y y = 0)
    (hScaled : Tendsto (fun i => (D i).radius ^ ((3 : ℤ) - n) *
      ∫ q in (D i).chart.point '' jointOuterBall n θ, glueSphereRegions (D i).interface (D i).sides
        (sphereHessianSquared ∘ (D i).chambers) q ∂sphereVolume n) atTop (𝓝 0)) :
    CovariantBlowupTests n θ (fun i => (D i).measure)
      (fun i => (D i).measure_ne_top (isClosed_closedBall.measurableSet))
      (fun i => (D i).value) (fun i => (D i).V) := by
  have hK : IsCompact (jointOuterBall n θ) := isCompact_closedBall _ _
  have hX' : ContDiff ℝ 1 X := hX.of_le (by norm_num)
  have hDensity := SphericalPoissonChartData.density_tendsto_rotated D hX' hGram B hPoint hK.isBounded hr
  have hNormal := SphericalPoissonChartData.conormal_tendsto_rotated D hX' hXreg hXSphere hX₀ B hPoint
    hK.isBounded hr e
  have hConnection := SphericalPoissonChartData.christoffel_eventually_small_rotated D hX hGram B hPoint
    hK.isBounded hK.measurableSet hr hU hKU hLip
  refine covariantBlowupTests_of_sphericalPoisson hθ D hn e hDensity hNormal ?_ hConnection
  intro v
  have hBound := SphericalPoissonChartData.unscaledDerivative_eventually_le D hX' hX₀ B hPoint
    hK.isBounded hr v
  exact SphericalPoissonChartData.hess_energy_tendsto_of_physical D hK hDensity hRad hScaled
    v hBound

end YauGap.Limit
