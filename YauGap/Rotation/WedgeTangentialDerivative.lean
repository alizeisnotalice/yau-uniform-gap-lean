module

public import YauGap.Rotation.WedgeTangentialKernel
public import YauGap.Hodge.TraceGradient

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

def wedgeAngularDirection (x y:V):V :=
  (-(1/Real.sqrt (1-⟪x,y⟫_ℝ^2))) • roundProjection x y

theorem wedge_direction_norm {x y:V} (hx:‖x‖=1) (hy:‖y‖=1)
    (hlo:-1<⟪x,y⟫_ℝ) (hhi:⟪x,y⟫_ℝ<1) :
    ‖wedgeAngularDirection x y‖=1 := by
  let s:=⟪x,y⟫_ℝ
  have hs:0<1-s^2:=by dsimp [s];nlinarith [mul_pos (sub_pos.mpr hhi) (by linarith : 0<1+⟪x,y⟫_ℝ)]
  have hsqrt:0<Real.sqrt (1-s^2):=Real.sqrt_pos.2 hs
  have hP:‖roundProjection x y‖^2=1-s^2:=by
    unfold roundProjection
    have hxy:⟪y,x⟫_ℝ=s:=real_inner_comm _ _
    rw [hxy,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hx,hy,real_inner_smul_right,hxy,mul_one,sq_abs]
    ring
  have hnorm:‖roundProjection x y‖=Real.sqrt (1-s^2):=by rw [←hP,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  unfold wedgeAngularDirection
  change ‖(-(1/Real.sqrt (1-s^2))) • roundProjection x y‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),hnorm]
  field_simp [hsqrt.ne']

theorem wedge_direction_transport {x y:V} (hx:‖x‖=1) (hy:‖y‖=1)
    (hlo:-1<⟪x,y⟫_ℝ) :
    directSphereTransport y x (wedgeAngularDirection y x)=-wedgeAngularDirection x y := by
  let s:=⟪x,y⟫_ℝ
  have hxy:⟪y,x⟫_ℝ=s:=real_inner_comm _ _
  have hden:1+s≠0:=by dsimp [s];linarith
  have hProj : directSphereTransport y x (roundProjection y x)=-roundProjection x y := by
    unfold directSphereTransport roundProjection
    rw [show ⟪x,y⟫_ℝ=s from rfl,hxy,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hx,one_pow,show ⟪x,y⟫_ℝ=s from rfl]
    have he:(1-s*s)/(1+s)=1-s:=by field_simp [hden] <;> ring
    rw [he]
    module
  have hsmul (a:ℝ) (z:V) : directSphereTransport y x (a•z)=a•directSphereTransport y x z := by
    unfold directSphereTransport
    rw [real_inner_smul_right,smul_sub,smul_smul]
    congr 1
    ring
  unfold wedgeAngularDirection
  rw [hxy,show ⟪x,y⟫_ℝ=s from rfl,hsmul,hProj,smul_neg]

theorem wedge_angular_gradient_formula {x y:V} {K:ℝ→ℝ}
    (hlo:-1<⟪x,y⟫_ℝ) (hhi:⟪x,y⟫_ℝ<1)
    (hK:HasDerivAt K (deriv K (Real.arccos ⟪x,y⟫_ℝ)) (Real.arccos ⟪x,y⟫_ℝ)) :
    roundGradient (fun z:V=>K (Real.arccos ⟪x,z⟫_ℝ)) y=
      deriv K (Real.arccos ⟪x,y⟫_ℝ) • wedgeAngularDirection y x := by
  have hA:= (Real.hasDerivAt_arccos (ne_of_gt hlo) (ne_of_lt hhi)).comp_hasFDerivAt y
    ((innerSL ℝ x).hasFDerivAt (x:=y))
  have hD:=hK.comp_hasFDerivAt y hA
  have hGradient : gradient (fun z:V=>K (Real.arccos ⟪x,z⟫_ℝ)) y=
      (deriv K (Real.arccos ⟪x,y⟫_ℝ)*(-(1/Real.sqrt (1-⟪x,y⟫_ℝ^2)))) • x := by
    apply ext_inner_right ℝ
    intro u
    have hD' : HasFDerivAt (fun z:V=>K (Real.arccos ⟪x,z⟫_ℝ)) _ y := hD
    rw [inner_gradient_left,hD'.fderiv,real_inner_smul_left,smul_smul]
    rfl
  rw [roundGradient,hGradient]
  unfold wedgeAngularDirection roundProjection
  rw [show ⟪y,x⟫_ℝ=⟪x,y⟫_ℝ from real_inner_comm _ _,real_inner_smul_left,smul_sub,smul_smul]
  module

theorem wedge_radialDerivative_positive {weight t l:ℝ} {k:ℝ→ℝ}
    (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hl:0<l) :
    HasDerivAt (radialCompactGreen n weight t k)
      (deriv (radialCompactGreen n weight t k) l) l := by
  have h:=wedge_radialGreen_C1 n hw ht htπ hI
  exact ((h.contDiffAt (Ioi_mem_nhds hl)).differentiableAt (by simp)).hasDerivAt

theorem wedge_roundGradient_transport {x y:V} (hx:‖x‖=1) (hy:‖y‖=1)
    (hlo:-1<⟪x,y⟫_ℝ) (hhi:⟪x,y⟫_ℝ<1)
    {K:ℝ→ℝ} (hK:HasDerivAt K (deriv K (Real.arccos ⟪x,y⟫_ℝ)) (Real.arccos ⟪x,y⟫_ℝ)) :
    roundGradient (fun z:V=>K (Real.arccos ⟪y,z⟫_ℝ)) x=
      -directSphereTransport y x (roundGradient (fun z:V=>K (Real.arccos ⟪x,z⟫_ℝ)) y) := by
  have hh:⟪y,x⟫_ℝ=⟪x,y⟫_ℝ:=real_inner_comm _ _
  have hK':HasDerivAt K (deriv K (Real.arccos ⟪y,x⟫_ℝ)) (Real.arccos ⟪y,x⟫_ℝ):=by rwa [hh]
  rw [wedge_angular_gradient_formula hlo hhi hK,
    wedge_angular_gradient_formula (by rwa [hh]) (by rwa [hh]) hK',hh]
  have hsmul (a:ℝ) (z:V) : directSphereTransport y x (a•z)=a•directSphereTransport y x z := by
    unfold directSphereTransport
    rw [real_inner_smul_right,smul_sub,smul_smul]
    congr 1
    ring
  rw [hsmul,wedge_direction_transport hx hy hlo,smul_neg,neg_neg]

theorem wedge_source_gradient_decompose {M:Set V} (hM:Hypersurface M) {c:Round n→Bool}
    (hc:GlobalSides (wall M) c) {y:V} (hy:y∈M) (g:V→ℝ) :
    roundGradient g y=surfaceGradient M g y+
      ⟪outwardSphereNormal M c y,roundGradient g y⟫_ℝ • outwardSphereNormal M c y := by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  have hXd:=(hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)
  have hs:∀ᶠ z in 𝓝 u,‖X z‖=1:=(show ∀ᶠ z in 𝓝 u,z∈U from hX.1.mem_nhds hu).mono fun z hz=>
    hM.2.2.1 _ (Area.patch_image_subset hX Subset.rfl ⟨z,hz,rfl⟩)
  have hN:=outwardSphereNormal_spec hM hc hy
  have hν:outwardSphereNormal M c (X u)∈sphericalNormalSpace X u:=
    (normalComponents_at_chart hX hu _).mp ⟨hN.2.1,hN.2.2.1⟩
  have ht:⟪roundGradient g (X u),X u⟫_ℝ=0:=(real_inner_comm _ _).trans
    (inner_roundProjection_eq_zero hs.self_of_nhds _)
  have hD:=sphereTangent_decompose hXd hs (hX.2.2.1 u hu) hN.1 hν ht
  have he:surfaceTangent M (X u) (roundGradient g (X u))=surfaceGradient M g (X u):=by
    rw [roundGradient,roundProjection,map_sub,map_smul,surfaceTangent_position_zero hM hy,smul_zero,sub_zero]
    rfl
  rw [surfaceTangent_eq_chart hX hu] at he
  rw [←he]
  exact hD

end YauGap.Rotation
