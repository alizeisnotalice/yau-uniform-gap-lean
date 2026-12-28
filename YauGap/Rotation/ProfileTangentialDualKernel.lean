module
public import YauGap.Rotation.ProfileTangentialDualSize

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact Euclidean adjoint of the signed parallel transport factor, on
the effective short-angle support. It works for arbitrary output tests;
source gradients are already tangent to the sphere. -/
def profileTangentialAdjoint (x y v:V):V:=v-wedgeTransportCoeff x v y•x

theorem profileTangentialAdjoint_pair {x y:V}(u v:V)(hs:⟪x,y⟫_ℝ∈Icc 0 1):
    ⟪directSphereTransport y x u,v⟫_ℝ=⟪u,profileTangentialAdjoint x y v⟫_ℝ:=by
  rw [wedge_transport_pair_algebra v hs]
  unfold profileTangentialAdjoint
  rw [inner_sub_right,real_inner_smul_right]

theorem profileTangentialAdjoint_size {x y v:V}(hx:‖x‖=1)(hy:‖y‖=1)(hs:⟪x,y⟫_ℝ∈Icc 0 1):
    ‖profileTangentialAdjoint x y v‖≤3*‖v‖:=by
  unfold profileTangentialAdjoint
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hx,mul_one]
  linarith [(wedgeTransportCoeff_bounds hx hy v 0 hs).1]

theorem profileTangentialAdjoint_smooth (x v:V):
    ContDiff ℝ ∞ (fun y=>profileTangentialAdjoint x y v):=
  contDiff_const.sub ((wedgeTransportCoeff_smooth x v).smul contDiff_const)

theorem profileTangentialAdjoint_deriv_size {x y v:V}(hx:‖x‖=1)(hy:‖y‖=1)
    (hs:⟪x,y⟫_ℝ∈Icc 0 1)(w:V):
    ‖fderiv ℝ (fun z=>profileTangentialAdjoint x z v) y w‖≤4*‖v‖*‖w‖:=by
  have hh:=((wedgeTransportCoeff_smooth x v).differentiable (by simp) y).hasFDerivAt.smul_const x
  have hD:HasFDerivAt (fun z=>profileTangentialAdjoint x z v) _ y:=(hasFDerivAt_const (𝕜:=ℝ) v y).sub hh
  rw [hD.fderiv]
  change ‖0-fderiv ℝ (wedgeTransportCoeff x v) y w • x‖≤_
  rw [zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,hx,mul_one]
  exact (wedgeTransportCoeff_bounds hx hy v w hs).2

def profileFarDualKernel (weight t δ:ℝ)(k:ℝ→ℝ)(x y v:V):V:=
  profileFarAngle n weight t δ k ⟪x,y⟫_ℝ • profileTangentialAdjoint x y v

theorem profileFarDualKernel_C1 {weight t δ:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {Z:V→V}(hZ:ContDiff ℝ 1 Z):
    ContDiff ℝ 1 (fun p:V×V=>profileFarDualKernel weight t δ k p.2 p.1 (Z p.2)):=by
  have hφ:=profileFarAngle_C1 (n:=n) hw ht htπ hδ hI
  have hD:=wedgeTransportDenom_smooth.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))
  have hs:ContDiff ℝ 1 (fun p:V×V=>⟪p.2,p.1⟫_ℝ):=contDiff_snd.inner ℝ contDiff_fst
  have hN:ContDiff ℝ 1 (fun p:V×V=>⟪Z p.2,p.2⟫_ℝ+⟪Z p.2,p.1⟫_ℝ):=
    ((hZ.comp contDiff_snd).inner ℝ contDiff_snd).add ((hZ.comp contDiff_snd).inner ℝ contDiff_fst)
  have hA:ContDiff ℝ 1 (fun p:V×V=>wedgeTransportCoeff p.2 (Z p.2) p.1):=
    hN.div (hD.comp hs) (fun _=>(wedgeTransportDenom_pos _).ne')
  exact (hφ.comp hs).smul ((hZ.comp contDiff_snd).sub (hA.smul contDiff_snd))

theorem profileFarDualKernel_zero {weight t δ:ℝ}{k:ℝ→ℝ}(htπ:t≤π/2)
    {x y:V}(h:Real.arccos ⟪x,y⟫_ℝ≥t)(v:V):
    profileFarDualKernel weight t δ k x y v=0:=by
  unfold profileFarDualKernel
  rw [profileFarAngle_support htπ h,zero_smul]

theorem profileFarDualKernel_deriv_formula {weight t δ:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (x y v w:V):
    fderiv ℝ (fun z=>profileFarDualKernel weight t δ k x z v) y w=
      (deriv (profileFarAngle n weight t δ k) ⟪x,y⟫_ℝ*⟪x,w⟫_ℝ)•
        profileTangentialAdjoint x y v+
      profileFarAngle n weight t δ k ⟪x,y⟫_ℝ•
        fderiv ℝ (fun z=>profileTangentialAdjoint x z v) y w:=by
  have hφ:=profileFarAngle_C1 (n:=n) hw ht htπ hδ hI
  have hA:=profileTangentialAdjoint_smooth x v
  have hh:=((hφ.differentiable_one _).hasDerivAt.comp_hasFDerivAt y
    (innerSL ℝ x).hasFDerivAt).smul ((hA.differentiable (by simp) y).hasFDerivAt)
  have h:HasFDerivAt (fun z=>profileFarDualKernel weight t δ k x z v) _ y:=hh
  rw [h.fderiv]
  change (profileFarAngle n weight t δ k ⟪x,y⟫_ℝ)•
        fderiv ℝ (fun z=>profileTangentialAdjoint x z v) y w+
        (deriv (profileFarAngle n weight t δ k) ⟪x,y⟫_ℝ*⟪x,w⟫_ℝ)•
        profileTangentialAdjoint x y v=_
  exact add_comm _ _

theorem profileFarDualKernel_deriv_zero {weight t δ:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(h:Real.arccos ⟪x,y⟫_ℝ≥t)(v w:V):
    fderiv ℝ (fun z=>profileFarDualKernel weight t δ k x z v) y w=0:=by
  rw [profileFarDualKernel_deriv_formula hw ht htπ hδ hI,
    profileFarAngle_deriv_support hw ht htπ hδ hI h,profileFarAngle_support htπ h,
    zero_mul,zero_smul,zero_smul,zero_add]

/-- True signed cutoff kernel pointwise size and C¹ tangential derivative.
The constants are uniform in the surface and in the output test. -/
theorem profileFarDualKernel_size_deriv {weight t δ D E B:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)(hδ1:δ≤1)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {x y:V}(hx:‖x‖=1)(hy:‖y‖=1)(v w:V)(hwT:⟪y,w⟫_ℝ=0):
    ‖profileFarDualKernel weight t δ k x y v‖≤(3*D/δ^(n-1))*‖v‖ ∧
    ‖fderiv ℝ (fun z=>profileFarDualKernel weight t δ k x z v) y w‖≤
      ((3*(2*B*D+E)+4*D)/δ^n)*‖v‖*‖w‖:=by
  by_cases h:Real.arccos ⟪x,y⟫_ℝ<t
  · have hs0:0≤⟪x,y⟫_ℝ:=by
      by_contra! hs0
      have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos hs0.le
      exact not_lt_of_ge (htπ.trans hA) h
    have hs1:⟪x,y⟫_ℝ≤1:=by simpa [hx,hy] using real_inner_le_norm x y
    have hs:⟪x,y⟫_ℝ∈Icc 0 1:=⟨hs0,hs1⟩
    have hSize:=profileFar_angle_size hn hδ hD hK hx hy
    have hDeriv:=profileFar_angle_derivative_tangent hn hw ht htπ hδ hD hE hB hI hK hKd hDer hx hy hwT
    have hA:=profileTangentialAdjoint_size (v:=v) hx hy hs
    have hAd:=profileTangentialAdjoint_deriv_size (v:=v) hx hy hs w
    constructor
    · unfold profileFarDualKernel
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul hSize hA (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [profileFarDualKernel_deriv_formula hw ht htπ hδ hI]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hDen:D/δ^(n-1)≤D/δ^n:=by
        have h1:δ^n≤δ^(n-1):=by
          rw [show δ^n=δ^(n-1)*δ by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤n)]]
          exact mul_le_of_le_one_right (by positivity) hδ1
        exact div_le_div_of_nonneg_left hD (pow_pos hδ _) h1
      exact (add_le_add (mul_le_mul hDeriv hA (norm_nonneg _) (by positivity))
        (mul_le_mul (hSize.trans hDen) hAd (norm_nonneg _) (by positivity))).trans_eq (by ring)
  · rw [profileFarDualKernel_zero htπ (le_of_not_gt h),profileFarDualKernel_deriv_zero hw ht htπ hδ hI (le_of_not_gt h),norm_zero]
    constructor <;> positivity

end YauGap.Rotation
