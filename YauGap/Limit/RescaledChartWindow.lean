module

public import YauGap.Limit.RescaledStereoChart
public import YauGap.Harmonic.SpherePoincare

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Geometry Harmonic

/-- A sphere chart on all coordinate space with a smooth inverse on an ambient open
neighborhood of its image and coordinate vector fields in that same neighborhood. -/
structure SphereChartWindow (n : ℕ) where
  point : E (n + 1) → E (n + 2)
  coord : E (n + 2) → E (n + 1)
  domain : Set (E (n + 2))
  frame : E (n + 1) → E (n + 2) → E (n + 2)
  smooth_point : ContDiff ℝ ∞ point
  regular : Area.Regular univ point
  open_domain : IsOpen domain
  measurable_coord : Measurable coord
  smooth_coord : ContDiffOn ℝ ∞ coord domain
  sphere_point : ∀ x, point x ∈ unitSphere n
  domain_point : ∀ x, point x ∈ domain
  coord_point : LeftInverse coord point
  point_coord : ∀ q ∈ unitSphere n ∩ domain, point (coord q) = q
  smooth_frame : ∀ v, ContDiffOn ℝ ∞ (frame v) domain
  tangent_frame : ∀ v q, ‖q‖ = 1 → ⟪frame v q, q⟫_ℝ = 0
  frame_point : ∀ v x, frame v (point x) = fderiv ℝ point x v

/-- The actual scaled inverse stereographic chart, with the differential of its length
scale used for the ambient coordinate frame. -/
def SphereChartWindow.stereographic {n : ℕ} {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val) {r : ℝ} (hr : r ≠ 0) :
    SphereChartWindow n := by
  let X := sphericalCoordinateChart p A
  let Q := sphericalCoordinateInverse p A
  let Y := fun x => X (r • x)
  have hX := contDiff_sphericalCoordinateChart p A
  have hY : ContDiff ℝ ∞ Y := hX.comp (r • ContinuousLinearMap.id ℝ (E (n + 1))).contDiff
  have hReg := regular_sphericalCoordinateChart hp hA
  have hYL : LeftInverse (fun q => r⁻¹ • Q q) Y := by
    intro x
    change r⁻¹ • Q (X (r • x)) = x
    have hInv : Q (X (r • x)) = r • x := sphericalCoordinateInverse_leftInverse hp hA _
    rw [hInv, inv_smul_smul₀ hr]
  have hMeas : Measurable (fun q => r⁻¹ • Q q) :=
    ((continuous_const : Continuous (fun _ : E (n + 1) => r⁻¹)).smul continuous_id).measurable.comp
      (measurable_sphericalCoordinateInverse p A)
  refine ⟨Y, fun q => r⁻¹ • Q q, sphericalCoordinateDomain p,
    fun v q => r • sphericalCoordinateFrame p A v q, hY, ?_, isOpen_sphericalCoordinateDomain p,
    hMeas, ?_, ?_,
    fun x => sphericalCoordinateChart_mem_domain hp hA (r • x), hYL, ?_, ?_, ?_,
    sphericalCoordinateFrame_eq_rescaled_fderiv hp hA r⟩
  · refine ⟨isOpen_univ, hY.contDiffOn, fun x _ => ?_, hYL.injective.injOn⟩
    change Injective (fderiv ℝ (fun y => X (r • y)) x)
    rw [fderiv_comp_smul]
    intro a b h
    have h' : r • (fderiv ℝ X (r • x)) a = r • (fderiv ℝ X (r • x)) b := by
      simpa only [smul_apply] using h
    exact hReg.2.2.1 (r • x) (mem_univ _) ((smul_right_injective _ hr) h')
  · change ContDiffOn ℝ ∞ ((fun _ : E (n + 2) => r⁻¹) • Q) (sphericalCoordinateDomain p)
    exact contDiffOn_const.smul (contDiffOn_sphericalCoordinateInverse p A)
  · intro x
    simpa only [Y, X, unitSphere, mem_ofPred_eq, mem_sphere_zero_iff_norm] using
      sphericalCoordinateChart_mem_sphere hp hA (r • x)
  · intro q hq
    change X (r • r⁻¹ • Q q) = q
    rw [smul_inv_smul₀ hr]
    exact sphericalCoordinateChart_inverse_of_mem_domain hp hA honto hq.1 hq.2
  · intro v
    change ContDiffOn ℝ ∞ ((fun _ : E (n + 2) => r) • sphericalCoordinateFrame p A v)
      (sphericalCoordinateDomain p)
    exact contDiffOn_const.smul (contDiffOn_sphericalCoordinateFrame p A v)
  · intro v q hq
    rw [real_inner_smul_left, real_inner_comm q (sphericalCoordinateFrame p A v q),
      sphericalCoordinateFrame_tangent p A v hq, mul_zero]

end YauGap.Limit
