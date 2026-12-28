module
public import YauGap.Rotation.ExponentialParallelFormula
public import YauGap.Rotation.RootWedgeAnnulus

@[expose] public noncomputable section
open scoped InnerProductSpace
open Metric Set
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "S" => sphere (0:F) 1

/-- Squared norm of the actual Euclidean exterior product of two vectors,
expressed by its Gram determinant. -/
def rootWedgeSquared (u v:F):ℝ:=‖u‖^2*‖v‖^2-⟪u,v⟫_ℝ^2

/-- Tangential projection perpendicular to a unit source normal. -/
def rootWedgeTangential (N v:F):F:=v-⟪N,v⟫_ℝ • N

theorem root_wedge_unit_projection {N v:F} (hN:‖N‖=1) :
    rootWedgeSquared N v=‖rootWedgeTangential N v‖^2 := by
  unfold rootWedgeSquared rootWedgeTangential
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hN,mul_one,sq_abs,real_inner_smul_right,real_inner_comm v N]
  ring

/-- The normal transported forward and the volume derivative transported
back give the exact same inner product, with no angle surrogate. -/
theorem root_wedge_transport_inner (y x:S) {N v:F}
    (hy:⟪(y:F),N⟫_ℝ=0) (hx:⟪(x:F),v⟫_ℝ=0) :
    ⟪directSphereTransport (y:F) (x:F) N,v⟫_ℝ =
      ⟪N,directSphereTransport (x:F) (y:F) v⟫_ℝ := by
  unfold directSphereTransport
  have hNy : ⟪N,(y:F)⟫_ℝ=0 := (real_inner_comm _ _).trans hy
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,hx,zero_add,hNy,zero_add,
    real_inner_comm N (x:F),real_inner_comm (y:F) (x:F)]
  ring

/-- The wedge contribution of the transported actual unit normal is exactly
only the tangential part of the back-transported volume gradient. -/
theorem root_wedge_transport_projected (y x:S) {N v:F}
    (hN:‖N‖=1) (hy:⟪(y:F),N⟫_ℝ=0) (hx:⟪(x:F),v⟫_ℝ=0) :
    rootWedgeSquared (directSphereTransport (y:F) (x:F) N) v =
      ‖rootWedgeTangential N (directSphereTransport (x:F) (y:F) v)‖^2 := by
  rw [← root_wedge_unit_projection hN]
  unfold rootWedgeSquared
  rw [directSphereTransport_norm y x hy,directSphereTransport_norm x y hx,
    root_wedge_transport_inner y x hy hx]

/-- The exact scalar derivative multiplier scales the normal wedge squared. -/
theorem root_wedge_scaled_normal (c:ℝ) (y x:S) {N v:F}
    (hN:‖N‖=1) (hy:⟪(y:F),N⟫_ℝ=0) (hx:⟪(x:F),v⟫_ℝ=0) :
    rootWedgeSquared (c • directSphereTransport (y:F) (x:F) N) v =
      c^2*‖rootWedgeTangential N (directSphereTransport (x:F) (y:F) v)‖^2 := by
  rw [←root_wedge_transport_projected y x hN hy hx]
  unfold rootWedgeSquared
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,mul_pow]
  ring

end YauGap.Rotation
