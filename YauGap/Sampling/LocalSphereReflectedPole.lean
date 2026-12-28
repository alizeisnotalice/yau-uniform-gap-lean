module

public import YauGap.Sampling.LocalSphereConformalFundamental
public import YauGap.Sampling.LocalGreenFormula

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Hodge
open Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- Reflection through the boundary of the actual spherical cap,
written entirely in the ambient Euclidean vector coordinates. -/
noncomputable def localSphereReflectionFactor (p x : E (n+2)) (τ : ℝ) : ℝ :=
  (1-τ^2)/(1+τ^2-2*τ*⟪p,x⟫_ℝ)

noncomputable def localSphereReflection (p x : E (n+2)) (τ : ℝ) : E (n+2) :=
  let α:=localSphereReflectionFactor p x τ
  α • x+((1-α)/τ) • p

theorem localSphereReflectionFactor_gt_one (p x : E (n+2))
    (hp : ‖p‖=1) (hx : ‖x‖=1) {τ : ℝ}
    (hτ : 0<τ) (hτ1 : τ<1) (ht : τ<⟪p,x⟫_ℝ) :
      1<localSphereReflectionFactor p x τ := by
  have ht1 : ⟪p,x⟫_ℝ≤1 := by
    simpa only [hp,hx,mul_one] using real_inner_le_norm p x
  have hD : 0<1+τ^2-2*τ*⟪p,x⟫_ℝ := by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ1),mul_nonneg hτ.le (sub_nonneg.mpr ht1)]
  unfold localSphereReflectionFactor
  apply (lt_div_iff₀ hD).2
  nlinarith [mul_pos hτ (sub_pos.mpr ht)]

theorem localSphereReflection_norm (p x : E (n+2))
    (hp : ‖p‖=1) (hx : ‖x‖=1) {τ : ℝ}
    (hτ : 0<τ) (hτ1 : τ<1) :
    ‖localSphereReflection p x τ‖=1 := by
  let t:=⟪p,x⟫_ℝ
  let D:=1+τ^2-2*τ*t
  have ht1 : t≤1 := by simpa only [t,hp,hx,mul_one] using real_inner_le_norm p x
  have hD : 0<D := by dsimp [D];nlinarith [sq_pos_of_pos (sub_pos.mpr hτ1),mul_nonneg hτ.le (sub_nonneg.mpr ht1)]
  have hsq : ‖localSphereReflection p x τ‖^2=1 := by
    rw [localSphereReflection,norm_add_sq_real, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hp,hx,
      mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm p x]
    change ((1-τ^2)/D)^2+2*(((1-τ^2)/D)*(((1-(1-τ^2)/D)/τ)*t))+
      ((1-(1-τ^2)/D)/τ)^2=1
    field_simp [hτ.ne',hD.ne']
    dsimp [D]
    ring
  nlinarith [norm_nonneg (localSphereReflection p x τ)]

theorem localSphereReflection_chord (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    {τ : ℝ} (hτ : 0<τ) (hτ1 : τ<1) (ht : τ<⟪p,x⟫_ℝ) :
    localChordCoordinate (localSphereReflection p x τ) y/
      localSphereReflectionFactor p x τ =
      localChordCoordinate x y+4*(⟪p,x⟫_ℝ-τ)*(⟪p,y⟫_ℝ-τ)/(1-τ^2) := by
  let t:=⟪p,x⟫_ℝ
  let D:=1+τ^2-2*τ*t
  have ht1 : t≤1 := by simpa only [t,hp,hx,mul_one] using real_inner_le_norm p x
  have hD : 0<D := by dsimp [D];nlinarith [sq_pos_of_pos (sub_pos.mpr hτ1),mul_nonneg hτ.le (sub_nonneg.mpr ht1)]
  have h0 : 0<1-τ^2 := by nlinarith [mul_pos (sub_pos.mpr hτ1) (show 0<1+τ by positivity)]
  unfold localChordCoordinate localSphereReflection
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  change (2-2*((1-τ^2)/D*⟪x,y⟫_ℝ+((1-(1-τ^2)/D)/τ)*⟪p,y⟫_ℝ))/((1-τ^2)/D)=_
  field_simp [hτ.ne',hD.ne',h0.ne']
  dsimp [D]
  ring

end YauGap.Sampling
