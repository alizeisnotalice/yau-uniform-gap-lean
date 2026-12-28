module

public import YauGap.Limit.RescaledPoissonRadial
public import YauGap.Limit.RescaledMassWindow
public import YauGap.Limit.RescaledMovingChart
public import YauGap.Geometry.ReillyClassicalEigenvalue

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic Separation

/-- Physical fields before choosing a blow-up chart. The extension `V` agrees with
the normalized Poisson charge on the portion of the interface being examined. -/
structure SphericalPoissonData (n : ℕ) where
  interface : Set (E (n + 2))
  sides : Round n → Bool
  hypersurface : Hypersurface interface
  separation : GlobalSides (wall interface) sides
  normalization : ℝ
  areaFactor : ℝ
  normalization_pos : 0 < normalization
  areaFactor_nonneg : 0 ≤ areaFactor
  charge : Lp ℝ 2 (surfaceMeasure interface)
  chambers : Bool → E (n + 2) → ℝ
  smooth_chambers : ∀ s q, q ∈ closure (region interface sides s) → ContDiffAt ℝ ∞ (chambers s) q
  same_trace : EqOn (chambers false) (chambers true) interface
  gradient_rep :
    glueSphereRegions interface sides (roundGradient ∘ chambers) =ᵐ[sphereVolume n]
      (sideGradientL2 (unitSphere n) (spherePoissonJet hypersurface charge).val : E (n + 2) → E (n + 2))
  V : E (n + 2) → ℝ
  measurable_V : Measurable V

namespace SphericalPoissonData

variable {n : ℕ} (D : SphericalPoissonData n)

abbrev value := glueSphereRegions D.interface D.sides D.chambers

def area : Measure (E (n + 2)) := ENNReal.ofReal D.areaFactor • surfaceMeasure D.interface

def hessianEnergyDensity : E (n + 2) → ℝ :=
  glueSphereRegions D.interface D.sides (sphereHessianSquared ∘ (radialExtension ∘ D.chambers))

/-- Pull back an actual spherical potential and put its smooth representatives in
the radial convention used for the spherical Hessian. -/
def toChart {K : Set (E (n + 1))} (C : SphereChartWindow n) {r : ℝ} (hr : 0 < r)
    {S : Set (E (n + 2))} (hKS : C.point '' K ⊆ S)
    (hSource : ∀ᵐ q ∂surfaceMeasure D.interface, q ∈ S →
      D.charge q = (D.areaFactor / D.normalization) * D.V q) : SphericalPoissonChartData n K := by
  apply SphericalPoissonChartData.toRadial
  refine ⟨D.interface, D.sides, D.hypersurface, D.separation, C, r, D.normalization,
    D.areaFactor, hr, D.normalization_pos, D.areaFactor_nonneg, D.charge, D.chambers,
    D.smooth_chambers, D.same_trace, D.gradient_rep, D.V ∘ C.point,
    D.measurable_V.comp C.smooth_point.continuous.measurable, ?_⟩
  filter_upwards [hSource] with q hq hqK
  rcases hqK with ⟨x, hx, rfl⟩
  rw [Function.comp_apply, C.coord_point x]
  exact hq (hKS ⟨x, hx, rfl⟩)

theorem toChart_value {K : Set (E (n + 1))} (C : SphereChartWindow n) {r : ℝ} (hr : 0 < r)
    {S : Set (E (n + 2))} (hKS : C.point '' K ⊆ S)
    (hSource : ∀ᵐ q ∂surfaceMeasure D.interface, q ∈ S →
      D.charge q = (D.areaFactor / D.normalization) * D.V q) :
    (D.toChart C hr hKS hSource).value = D.value ∘ C.point := by
  unfold toChart
  rw [SphericalPoissonChartData.toRadial_value]
  rfl

theorem toChart_differentiation_radial {K : Set (E (n + 1))} (C : SphereChartWindow n) {r : ℝ}
    (hr : 0 < r) {S : Set (E (n + 2))} (hKS : C.point '' K ⊆ S)
    (hSource : ∀ᵐ q ∂surfaceMeasure D.interface, q ∈ S →
      D.charge q = (D.areaFactor / D.normalization) * D.V q) (s : Bool) (q : E (n + 2)) :
    fderiv ℝ ((D.toChart C hr hKS hSource).chambers s) q q = 0 :=
  fderiv_radialExtension_self _ _

/-- The radial convention gives the same potential at each spherical point. -/
theorem value_radial_eq (q : E (n + 2)) (hq : ‖q‖ = 1) :
    glueSphereRegions D.interface D.sides (radialExtension ∘ D.chambers) q = D.value q := by
  by_cases hs : q ∈ region D.interface D.sides false <;>
    simp [value, glueSphereRegions, hs, radialExtension_eq_on_unit _ hq]

theorem smooth_radial_chambers (s : Bool) (q : E (n + 2))
    (hq : q ∈ closure (region D.interface D.sides s)) :
    ContDiffAt ℝ ∞ (radialExtension (D.chambers s)) q := by
  have hS : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp (closure_minimal
    ((region_subset D.interface D.sides s).trans sdiff_subset) isClosed_sphere hq)
  have hq₀ : q ≠ 0 := by
    intro h
    simp [h] at hS
  refine contDiffAt_radialExtension hq₀ ?_
  rw [radialRetraction_eq_self_of_norm_eq_one hS]
  exact D.smooth_chambers s q hq

theorem ae_hessianEnergyDensity_nonneg : 0 ≤ᵐ[sphereVolume n] D.hessianEnergyDensity := by
  have hAway : ∀ᵐ q ∂sphereVolume n, q ∉ D.interface :=
    measure_eq_zero_iff_ae_notMem.mp (sphereVolume_interface_null D.hypersurface)
  filter_upwards [hAway,
    ae_restrict_mem (μ := (μHE[n + 1] : Measure (E (n + 2)))) (isCompact_unitSphere n).measurableSet]
    with q hqM hqS
  have hSphere : ‖q‖ = 1 := hqS
  have hBoth : q ∈ region D.interface D.sides false ∪ region D.interface D.sides true := by
    rw [region_union]
    exact ⟨mem_sphere_zero_iff_norm.mpr hSphere, hqM⟩
  have hSide (s : Bool) (hs : q ∈ region D.interface D.sides s) : 0 ≤ D.hessianEnergyDensity q := by
    unfold hessianEnergyDensity
    rw [eqOn_glueSphereRegions (sphereHessianSquared ∘ (radialExtension ∘ D.chambers)) s hs]
    exact sphereHessianSquared_nonneg hSphere
      ((D.smooth_radial_chambers s q (subset_closure hs)).of_le (by simp))
      (Eventually.of_forall (fderiv_radialExtension_self _))
  exact hBoth.elim (hSide false) (hSide true)

end SphericalPoissonData

theorem rotated_tangentFrame {n : ℕ} {p q : E (n + 2)}
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val)
    (B : E (n + 2) ≃ₗᵢ[ℝ] E (n + 2)) (hB : B p = q) :
    (∀ x, ⟪q, (B.toLinearIsometry.comp A) x⟫_ℝ = 0) ∧
      (∀ z : (ℝ ∙ (-q))ᗮ, ∃ x, (B.toLinearIsometry.comp A) x = z.val) := by
  constructor
  · intro x
    rw [← hB]
    exact (B.inner_map_map p (A x)).trans (hA x)
  · intro z
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
    have hz' : B.symm z.val ∈ (ℝ ∙ (-p))ᗮ := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [← B.inner_map_map]
      simpa only [map_neg, hB, B.apply_symm_apply] using hz
    obtain ⟨x, hx⟩ := honto ⟨B.symm z.val, hz'⟩
    refine ⟨x, ?_⟩
    change B (A x) = z.val
    rw [hx]
    exact B.apply_symm_apply _

end YauGap.Limit
