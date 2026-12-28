module

public import YauGap.Limit.RescaledSphereRegular
public import YauGap.Geometry.ReillySphereChart

/-! # Genuine smooth tangent fields for constant blow-up coordinates -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Filter Set Function
open YauGap.Geometry
open scoped Topology ContDiff InnerProductSpace

variable {n m : ℕ}

/-- The ambient extension of a constant coordinate vector,
made tangent at every unit-sphere point. -/
def sphericalCoordinateFrame (p : YauGap.E m) (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m)
    (v : YauGap.E n) (q : YauGap.E m) : YauGap.E m :=
  roundProjection q (fderiv ℝ (sphericalCoordinateChart p A) (sphericalCoordinateInverse p A q) v)

theorem sphericalCoordinateFrame_tangent (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) (v : YauGap.E n) {q : YauGap.E m} (hq : ‖q‖ = 1) :
    ⟪q, sphericalCoordinateFrame p A v q⟫_ℝ = 0 :=
  inner_roundProjection_eq_zero hq _

theorem sphericalCoordinateFrame_eq_fderiv {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) (v x : YauGap.E n) :
    sphericalCoordinateFrame p A v (sphericalCoordinateChart p A x) =
      fderiv ℝ (sphericalCoordinateChart p A) x v := by
  let Y := sphericalCoordinateChart p A
  have hInv : sphericalCoordinateInverse p A (Y x) = x :=
    sphericalCoordinateInverse_leftInverse hp hA x
  have hS : ∀ᶠ y in 𝓝 x, ‖Y y‖ = 1 :=
    Eventually.of_forall fun y => mem_sphere_zero_iff_norm.mp (sphericalCoordinateChart_mem_sphere hp hA y)
  have hD := (contDiff_sphericalCoordinateChart p A).differentiable (by simp) x
  change roundProjection (Y x) (fderiv ℝ Y (sphericalCoordinateInverse p A (Y x)) v) = _
  rw [hInv]
  apply roundProjection_of_tangent
  rw [real_inner_comm]
  exact inner_chart_position_derivative_eq_zero hD hS

theorem contDiffAt_sphericalCoordinateFrame {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) (v x : YauGap.E n) :
    ContDiffAt ℝ ∞ (sphericalCoordinateFrame p A v) (sphericalCoordinateChart p A x) := by
  have hD := (contDiff_sphericalCoordinateChart p A).fderiv_right (m := ∞) (by simp)
  have hV := (hD.comp_contDiffAt (sphericalCoordinateChart p A x)
      (contDiffAt_sphericalCoordinateInverse_image hp hA x)).clm_apply
    (contDiffAt_const (c := v))
  exact hV.sub ((hV.inner ℝ contDiffAt_id).smul contDiffAt_id)

/-- The differential of the physically dilated sphere chart is the
constructed ambient tangent field multiplied by the dilation radius. -/
theorem sphericalCoordinateFrame_eq_rescaled_fderiv {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (r : ℝ) (v x : YauGap.E n) :
    r • sphericalCoordinateFrame p A v (sphericalCoordinateChart p A (r • x)) =
      fderiv ℝ (fun y => sphericalCoordinateChart p A (r • y)) x v := by
  rw [sphericalCoordinateFrame_eq_fderiv hp hA, fderiv_comp_smul]
  rfl

end YauGap.Limit
