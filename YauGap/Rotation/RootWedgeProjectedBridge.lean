module
public import YauGap.Rotation.RootWedgeNormalGrouped
public import YauGap.Rotation.ProjectedGradientDistanceFinite
public import Mathlib.Analysis.Real.Pi.Bounds


@[expose] public noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology ContDiff
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V"=>LocalAmbient n
local notation "S"=>sphere (0:V) 1

/-- Companion to the true chord-angle lower comparison. On the unit sphere
arc distance is at most pi/2 times chord distance. -/
theorem root_wedge_angle_le_two_chord (x y:S):sphericalRotationDistance y x≤2*dist x y:=by
  have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  let l:=sphericalRotationDistance y x
  have ha:|⟪(y:V),(x:V)⟫_ℝ|≤1:=by simpa [Real.norm_eq_abs,hx,hy] using norm_inner_le_norm (𝕜:=ℝ) (y:V) (x:V)
  have hl:0≤l:=Real.arccos_nonneg _
  have hπ:l≤Real.pi:=Real.arccos_le_pi _
  have hc:Real.cos l=⟪(y:V),(x:V)⟫_ℝ:=Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  have hc':Real.cos l=⟪(x:V),(y:V)⟫_ℝ:=hc.trans (real_inner_comm _ _)
  have hs : 0≤Real.sin (l/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hcs : Real.cos l=1-2*(Real.sin (l/2))^2:=by rw [←Real.cos_two_mul_eq_one_sub (l/2),show 2*(l/2)=l by ring]
  have H : (dist x y)^2=(2*Real.sin (l/2))^2:=by
    change (dist (x:V) (y:V))^2=_
    rw [dist_eq_norm,norm_sub_sq_real,hx,hy,←hc',hcs];ring
  have he:dist x y=2*Real.sin (l/2):=le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) H.le)
    (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg H.ge)
  have hSin:=Real.mul_le_sin (show 0≤l/2 by positivity) (show l/2≤Real.pi/2 by linarith)
  have hdl:l≤(Real.pi/2)*dist x y:=by
    rw [he]
    have h:=mul_le_mul_of_nonneg_left hSin Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at h
    nlinarith
  exact hdl.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) dist_nonneg)

/-- Direct rational parallel transport sends tangent vectors to tangent
vectors at the other endpoint (including the totalized antipode). -/
theorem root_wedge_transport_tangent (x y:S){v:V}(hx:⟪(x:V),v⟫_ℝ=0):
    ⟪(y:V),directSphereTransport (x:V) (y:V) v⟫_ℝ=0:=by
  have hy : ‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  let c:=1+⟪(y:V),(x:V)⟫_ℝ
  have he:⟪(y:V),(y:V)+(x:V)⟫_ℝ=c:=by rw [inner_add_right,real_inner_self_eq_norm_sq,hy,one_pow]
  unfold directSphereTransport
  change ⟪(y:V),v-(⟪(y:V),v⟫_ℝ/c) • ((y:V)+(x:V))⟫_ℝ=0
  rw [inner_sub_right,real_inner_smul_right,he]
  by_cases hc:c=0
  · have hxY: (x:V)=-(y:V):=by
      have hxy:⟪(y:V),(x:V)⟫_ℝ= -1:=by dsimp[c] at hc;linarith
      have hnorm:‖(y:V)+(x:V)‖^2=0:=by
        rw [norm_add_sq_real,hy,mem_sphere_zero_iff_norm.mp x.property,hxy];norm_num
      have hz:(y:V)+(x:V)=0:=norm_eq_zero.mp (by nlinarith only [hnorm,norm_nonneg ((y:V)+(x:V))])
      exact eq_neg_of_add_eq_zero_right hz
    have h:⟪(y:V),v⟫_ℝ=0:=by rw [hxY,inner_neg_left,neg_eq_zero] at hx;exact hx
    simp [hc,h]
  · rw [div_mul_cancel₀ _ hc,sub_self]

/-- The actual trace tangent projector equals the normal-complement
projection on a vector tangent to the ambient sphere. -/
theorem root_wedge_normal_complement_eq_surface {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {y:V}(hy:y∈M)(w:V)(hTan:⟪y,w⟫_ℝ=0):
    rootWedgeTangential (rootWedgeNormalExt M c y) w=surfaceTangent M y w:=by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  have hXd:=(hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)
  have hs:∀ᶠ z in 𝓝 u,‖X z‖=1:=(show ∀ᶠ z in 𝓝 u,z∈U from hX.1.mem_nhds hu).mono fun z hz=>
    hM.2.2.1 _ (Area.patch_image_subset hX Subset.rfl ⟨z,hz,rfl⟩)
  have hν:=outwardSphereNormal_spec hM hc hy
  have hN:outwardSphereNormal M c (X u)∈sphericalNormalSpace X u:=
    (normalComponents_at_chart hX hu _).mp ⟨hν.2.1,hν.2.2.1⟩
  have hD:=sphereTangent_decompose hXd hs (hX.2.2.1 u hu) hν.1 hN ((real_inner_comm _ _).trans hTan)
  rw [root_wedge_normalExt_eq hy,rootWedgeTangential,surfaceTangent_eq_chart hX hu]
  exact sub_eq_iff_eq_add.mpr hD

theorem root_wedge_projected_eq_actual_energy {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (ψ:V→ℝ)(x y:S)(hy:(y:V)∈M):
    rootWedgeProjected (fun y:S=>rootWedgeNormalExt M c y) (fun x:S=>gradient (radialExtension ψ) x) x y ^2=
      projectedGradientEnergy M ψ y x:=by
  unfold rootWedgeProjected projectedGradientEnergy
  rw [root_wedge_normal_complement_eq_surface hM hc hy _
    (root_wedge_transport_tangent x y (radialGradient_tangent_projDist ψ x))]

end YauGap.Rotation
