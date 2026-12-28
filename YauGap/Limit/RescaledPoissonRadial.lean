module

public import YauGap.Limit.RescaledPoissonSequence
public import YauGap.Geometry.ReillyRadialNormalization

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

variable {n : ℕ} {K : Set (E (n + 1))}

/-- Radial normalization of the one-sided smooth representatives preserves the
actual potential, common trace, and variational spherical gradient. -/
def SphericalPoissonChartData.toRadial (D : SphericalPoissonChartData n K) :
    SphericalPoissonChartData n K := by
  refine
    { D with
      chambers := radialExtension ∘ D.chambers
      smooth_chambers := ?_
      same_trace := ?_
      gradient_rep := ?_ }
  · intro s q hq
    have hSphere : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp (closure_minimal
      ((region_subset D.interface D.sides s).trans sdiff_subset) isClosed_sphere hq)
    have hq₀ : q ≠ 0 := by
      intro h
      simp [h] at hSphere
    change ContDiffAt ℝ ∞ (radialExtension (D.chambers s)) q
    refine contDiffAt_radialExtension hq₀ ?_
    rw [radialRetraction_eq_self_of_norm_eq_one hSphere]
    exact D.smooth_chambers s q hq
  · intro q hq
    change radialExtension (D.chambers false) q = radialExtension (D.chambers true) q
    rw [radialExtension_eq_on_unit _ (D.hypersurface.2.2.1 q hq),
      radialExtension_eq_on_unit _ (D.hypersurface.2.2.1 q hq), D.same_trace hq]
  · refine EventuallyEq.trans ?_ D.gradient_rep
    have hAway : ∀ᵐ q ∂sphereVolume n, q ∉ D.interface :=
      measure_eq_zero_iff_ae_notMem.mp (sphereVolume_interface_null D.hypersurface)
    filter_upwards [hAway,
      ae_restrict_mem (μ := (μHE[n + 1] : Measure (E (n + 2)))) (isCompact_unitSphere n).measurableSet]
      with q hqM hqS
    have hBoth : q ∈ region D.interface D.sides false ∪ region D.interface D.sides true := by
      rw [region_union]
      exact ⟨mem_sphere_zero_iff_norm.mpr hqS, hqM⟩
    have hside (s : Bool) (hq : q ∈ region D.interface D.sides s) :
        glueSphereRegions D.interface D.sides (roundGradient ∘ (radialExtension ∘ D.chambers)) q =
          glueSphereRegions D.interface D.sides (roundGradient ∘ D.chambers) q := by
      rw [eqOn_glueSphereRegions (roundGradient ∘ (radialExtension ∘ D.chambers)) s hq,
        eqOn_glueSphereRegions (roundGradient ∘ D.chambers) s hq]
      change sphereProjectedGradient (radialExtension (D.chambers s)) q =
        sphereProjectedGradient (D.chambers s) q
      rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (fderiv_radialExtension_self _ _)]
      exact gradient_radialExtension_eq_sphereProjectedGradient hqS
        ((D.smooth_chambers s q (subset_closure hq)).differentiableAt (by simp))
    exact hBoth.elim (hside false) (hside true)

theorem SphericalPoissonChartData.toRadial_value (D : SphericalPoissonChartData n K) :
    D.toRadial.value = D.value := by
  funext x
  classical
  have hS : ‖D.chart.point x‖ = 1 := D.chart.sphere_point x
  change glueSphereRegions D.interface D.sides (radialExtension ∘ D.chambers) (D.chart.point x) =
    glueSphereRegions D.interface D.sides D.chambers (D.chart.point x)
  by_cases hx : D.chart.point x ∈ region D.interface D.sides false <;>
    simp [glueSphereRegions, hx, radialExtension_eq_on_unit _ hS]

theorem SphericalPoissonChartData.toRadial_fderiv_self (D : SphericalPoissonChartData n K)
    (s : Bool) (q : E (n + 2)) : fderiv ℝ (D.toRadial.chambers s) q q = 0 :=
  fderiv_radialExtension_self _ _

end YauGap.Limit
