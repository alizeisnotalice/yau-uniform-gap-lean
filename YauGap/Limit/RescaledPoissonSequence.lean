module

public import YauGap.Limit.RescaledWindowTests
public import YauGap.Limit.RescaledBlowup

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

/-- Physical data of one Poisson potential represented on a sphere chart. The
potential is the actual mean-zero variational solution for its interface load. -/
structure SphericalPoissonChartData (n : ℕ) (K : Set (E (n + 1))) where
  interface : Set (E (n + 2))
  sides : Round n → Bool
  hypersurface : Hypersurface interface
  separation : GlobalSides (wall interface) sides
  chart : SphereChartWindow n
  radius : ℝ
  normalization : ℝ
  areaFactor : ℝ
  radius_pos : 0 < radius
  normalization_pos : 0 < normalization
  areaFactor_nonneg : 0 ≤ areaFactor
  charge : Lp ℝ 2 (surfaceMeasure interface)
  chambers : Bool → E (n + 2) → ℝ
  smooth_chambers : ∀ s q, q ∈ closure (region interface sides s) → ContDiffAt ℝ ∞ (chambers s) q
  same_trace : EqOn (chambers false) (chambers true) interface
  gradient_rep :
    glueSphereRegions interface sides (roundGradient ∘ chambers) =ᵐ[sphereVolume n]
      (sideGradientL2 (unitSphere n) (spherePoissonJet hypersurface charge).val : E (n + 2) → E (n + 2))
  V : E (n + 1) → ℝ
  measurable_V : Measurable V
  charge_rep : ∀ᵐ q ∂surfaceMeasure interface, q ∈ chart.point '' K →
    charge q = (areaFactor / normalization) * V (chart.coord q)

namespace SphericalPoissonChartData

variable {n : ℕ} {K : Set (E (n + 1))} (D : SphericalPoissonChartData n K)

def measure : Measure (E (n + 1)) :=
  rescaledSphereArea (surfaceMeasure D.interface) D.chart.point D.chart.coord K
    (ENNReal.ofReal (D.areaFactor / (D.normalization * D.radius ^ (n - 1))))

theorem measure_ne_top (hK : MeasurableSet K) : D.measure K ≠ ⊤ := by
  let : IsFiniteMeasure (surfaceMeasure D.interface) :=
    surfaceMeasure_finite D.hypersurface.1 D.hypersurface.2.2.2.1
  rw [measure, rescaledSphereArea_mass D.chart.measurable_coord hK D.chart.coord_point]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.measure_ne_top _ _)

def density (x : E (n + 1)) : ℝ :=
  (D.radius ^ (n + 1))⁻¹ * Area.jacobian D.chart.point x

theorem chartJacobian_eq : Area.jacobian D.chart.point = fun x => D.radius ^ (n + 1) * D.density x := by
  funext x
  rw [density, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ D.radius_pos.ne'), one_mul]

theorem smooth_density : ContDiff ℝ ∞ D.density := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact contDiffAt_const.mul (contDiffAt_inducedVolumeDensity D.chart.smooth_point.contDiffAt
    (D.chart.regular.2.2.1 x (mem_univ _)))

theorem density_ne_zero (x : E (n + 1)) : D.density x ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ D.radius_pos.ne'))
    (Area.jacobian_pos D.chart.regular (mem_univ x)).ne'

def unscaledDerivative (x : E (n + 1)) : E (n + 1) →L[ℝ] E (n + 2) :=
  D.radius⁻¹ • fderiv ℝ D.chart.point x

theorem derivative_eq (x : E (n + 1)) :
    fderiv ℝ D.chart.point x = D.radius • D.unscaledDerivative x := by
  rw [unscaledDerivative, smul_inv_smul₀ D.radius_pos.ne']

theorem measurable_unscaledDerivative : Measurable D.unscaledDerivative := by
  change Measurable ((fun _ : E (n + 1) => D.radius⁻¹) • fderiv ℝ D.chart.point)
  exact measurable_const.smul (measurable_fderiv ℝ D.chart.point)

def normal : E (n + 2) → E (n + 2) :=
  (exists_measurable_outwardSphereNormal D.hypersurface D.separation).choose

theorem measurable_normal : Measurable D.normal :=
  (exists_measurable_outwardSphereNormal D.hypersurface D.separation).choose_spec.1

theorem normal_eq : EqOn D.normal (outwardSphereNormal D.interface D.sides) D.interface :=
  (exists_measurable_outwardSphereNormal D.hypersurface D.separation).choose_spec.2

def conormal (e : sphere (0 : E (n + 1)) 1) (x : K) : E (n + 1) :=
  filledChartConormal D.interface D.chart.point D.unscaledDerivative D.normal e x.val

theorem measurable_conormal (e : sphere (0 : E (n + 1)) 1) : Measurable (D.conormal e) :=
  (measurable_filledChartConormal D.hypersurface.1.measurableSet D.chart.smooth_point.continuous.measurable
    D.measurable_unscaledDerivative D.measurable_normal e).comp measurable_subtypeVal

abbrev value := D.chart.pullbackValue D.interface D.sides D.chambers

abbrev grad := D.chart.pullbackDirectional D.interface D.sides D.chambers

abbrev hess := D.chart.regularHessianDirectional D.interface D.sides D.chambers

abbrev christoffel := D.chart.directionalConnectionTerm D.interface D.sides D.chambers

end SphericalPoissonChartData

/-- The analytical fields of the covariant blow-up interface come from the real
sphere Poisson tests and change of variables. Uniform geometric and energy
estimates are the remaining inputs of this constructor. -/
def covariantBlowupTests_of_sphericalPoisson {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (D : ℕ → SphericalPoissonChartData n (jointOuterBall n θ)) (hn : 1 ≤ n)
    (e : sphere (0 : E (n + 1)) 1)
    (hDensity : TendstoUniformlyOn (fun i => (D i).density) (fun _ => 1) atTop (jointOuterBall n θ))
    (hNormal : TendstoUniformly (fun i z => ‖(D i).conormal e z‖) (fun _ => 1) atTop)
    (hEnergy : ∀ v, Tendsto (fun i => ∫ x in jointOuterBall n θ, (D i).hess v x ^ 2) atTop (𝓝 0))
    (hConnection : ∀ v ε, 0 < ε → ∀ᶠ i in atTop,
      ∀ᵐ x ∂volume.restrict (jointOuterBall n θ), ‖(D i).christoffel v x‖ ≤ ε) :
    CovariantBlowupTests n θ (fun i => (D i).measure)
      (fun i => (D i).measure_ne_top (isClosed_closedBall.measurableSet))
      (fun i => (D i).value) (fun i => (D i).V) := by
  have hK : IsCompact (jointOuterBall n θ) := isCompact_closedBall _ _
  have hSub : jointInnerBall n θ ⊆ jointOuterBall n θ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine
    { density := fun i => (D i).density
      conormal := fun i => (D i).conormal e
      grad := fun v i => (D i).grad v
      hess := fun v i => (D i).hess v
      christoffel := fun v i => (D i).christoffel v
      measurable_density := fun i => (D i).smooth_density.continuous.measurable
      smooth_density := fun i _ _ => (D i).smooth_density.contDiffAt
      density_ne_zero := fun i x _ => (D i).density_ne_zero x
      density_limit := hDensity
      measurable_conormal := fun i => (D i).measurable_conormal e
      conormal_limit := hNormal
      hess_L2 := fun v i => (D i).chart.memLp_regularHessianDirectional
        (D i).hypersurface (D i).separation hK (D i).smooth_chambers v
      hess_energy := hEnergy
      christoffel_small := hConnection
      weak_first := ?_
      weak_covariant := ?_ }
  · intro v i ψ hψ _ hs
    let d := D i
    exact d.chart.weak_first d.hypersurface d.separation d.smooth_chambers d.same_trace v hK hψ (hs.trans hSub)
  · intro v i ψ hψ _ hs
    let d := D i
    exact d.chart.weak_covariant d.hypersurface d.separation
      (spherePoissonJet_weak_of_hypersurface d.hypersurface d.charge)
      d.smooth_chambers d.same_trace d.gradient_rep d.radius_pos d.areaFactor_nonneg
      d.normalization_pos hn d.smooth_density d.chartJacobian_eq d.measurable_unscaledDerivative
      v hK (fun x _ => d.derivative_eq x) d.measurable_normal d.normal_eq e d.measurable_V d.charge_rep
      (d.measure_ne_top hK.measurableSet) hψ (hs.trans hSub)

end YauGap.Limit
