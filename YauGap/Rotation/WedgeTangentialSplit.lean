module

public import YauGap.Rotation.WedgeTangentialPotential

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem wedgeActualGreen_zero_germ {weight t:ℝ} {k:ℝ→ℝ} (htπ:t≤π/2)
    {x y:V} (hs:⟪x,y⟫_ℝ<0) :
    wedgeActualGreen weight t k x=ᶠ[𝓝 y] fun _=>0 := by
  have hN : ∀ᶠ z in 𝓝 y,⟪x,z⟫_ℝ<0:=
    (innerSL ℝ x).continuous.continuousAt.tendsto (Iio_mem_nhds hs)
  filter_upwards [hN] with z hz
  have hA:π/2≤Real.arccos ⟪x,z⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos hz.le
  exact radialCompactGreen_outer n weight t k (htπ.trans hA)

theorem wedgeActualGreen_gradient_zero {weight t:ℝ} {k:ℝ→ℝ} (htπ:t≤π/2)
    {x y:V} (hs:⟪x,y⟫_ℝ<0) :
    roundGradient (wedgeActualGreen weight t k x) y=0 := by
  have h: fderiv ℝ (wedgeActualGreen weight t k x) y=0 :=
    (wedgeActualGreen_zero_germ (n:=n) (weight:=weight) (k:=k) htπ hs).fderiv_eq.trans
      (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv
  simp [roundGradient,roundProjection,gradient,h]

theorem wedgeActualGreen_gradient_direction {weight t:ℝ} {k:ℝ→ℝ}
    (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V} (hx:‖x‖=1) (hy:‖y‖=1) (hne:x≠y) :
    roundGradient (wedgeActualGreen weight t k x) y=
      deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ) • wedgeAngularDirection y x := by
  have hhi:=wedge_inner_lt_one_of_off hx hy hne
  by_cases hlo:(-1:ℝ)<⟪x,y⟫_ℝ
  · exact wedge_angular_gradient_formula hlo hhi
      (wedge_radialDerivative_positive hw ht htπ hI (Real.arccos_pos.mpr hhi))
  · have hs:⟪x,y⟫_ℝ<0:=by linarith [le_of_not_gt hlo]
    have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos hs.le
    rw [wedgeActualGreen_gradient_zero htπ hs,
      wedge_radialGreen_derivative_outer n hw ht htπ hI (htπ.trans hA),zero_smul]

theorem wedge_actualGradient_transport {weight t:ℝ} {k:ℝ→ℝ}
    (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V} (hx:‖x‖=1) (hy:‖y‖=1) (hne:x≠y) :
    roundGradient (wedgeActualGreen weight t k y) x=
      -directSphereTransport y x (roundGradient (wedgeActualGreen weight t k x) y) := by
  have hhi:=wedge_inner_lt_one_of_off hx hy hne
  by_cases hlo:(-1:ℝ)<⟪x,y⟫_ℝ
  · exact wedge_roundGradient_transport hx hy hlo hhi
      (wedge_radialDerivative_positive hw ht htπ hI (Real.arccos_pos.mpr hhi))
  · have hs:⟪x,y⟫_ℝ<0:=by linarith [le_of_not_gt hlo]
    have hs':⟪y,x⟫_ℝ<0:=by rwa [real_inner_comm]
    rw [wedgeActualGreen_gradient_zero htπ hs,wedgeActualGreen_gradient_zero htπ hs']
    simp [directSphereTransport]

/-- The genuine normal angle factor in the transported derivative. -/
def wedgeNormalAngle (x y N:V):ℝ:= -⟪N,wedgeAngularDirection y x⟫_ℝ

theorem wedgeNormalAngle_abs_le_one {x y N:V} (hx:‖x‖=1) (hy:‖y‖=1) (hN:‖N‖=1) :
    |wedgeNormalAngle x y N|≤1 := by
  have hAbs:=abs_real_inner_le_norm y x
  rw [hx,hy,mul_one] at hAbs
  by_cases hlow:(-1:ℝ)<⟪y,x⟫_ℝ
  · by_cases hhigh:⟪y,x⟫_ℝ<1
    · unfold wedgeNormalAngle
      rw [abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hN,wedge_direction_norm hy hx hlow hhigh,one_mul])
    · have he:⟪y,x⟫_ℝ=1:=le_antisymm (le_trans (le_abs_self _) hAbs) (le_of_not_gt hhigh)
      simp [wedgeNormalAngle,wedgeAngularDirection,he]
  · have he:⟪y,x⟫_ℝ= -1:=le_antisymm (le_of_not_gt hlow) ((abs_le.mp hAbs).1)
    simp [wedgeNormalAngle,wedgeAngularDirection,he]

def wedgeNormalCoefficient (weight t:ℝ) (k:ℝ→ℝ) (x y N:V):ℝ :=
  deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ)*wedgeNormalAngle x y N

theorem wedgeNormalCoefficient_abs_bound {weight t:ℝ} {k:ℝ→ℝ}
    {x y N:V} (hx:‖x‖=1) (hy:‖y‖=1) (hN:‖N‖=1) :
    |wedgeNormalCoefficient weight t k x y N|≤
      |deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ)| := by
  rw [wedgeNormalCoefficient,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (wedgeNormalAngle_abs_le_one hx hy hN)

theorem wedgeNormalCoefficient_eq_inner {weight t:ℝ} {k:ℝ→ℝ}
    (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V} (hx:‖x‖=1) (hy:‖y‖=1) (hne:x≠y) (N:V) :
    wedgeNormalCoefficient weight t k x y N=
      -⟪N,roundGradient (wedgeActualGreen weight t k x) y⟫_ℝ := by
  rw [wedgeActualGreen_gradient_direction hw ht htπ hI hx hy hne,wedgeNormalCoefficient,
    wedgeNormalAngle,real_inner_smul_right]
  ring

/-- Exact signed split at each true source point. The compact differentiated
kernel has no hidden projection or second-fundamental-form error. -/
theorem wedge_actual_gradient_split {M:Set V} (hM:Hypersurface M) {c:Round n→Bool}
    (hc:GlobalSides (wall M) c)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V} (hx:‖x‖=1) (hxM:x∉M) (hy:y∈M) :
    roundGradient (wedgeActualGreen weight t k y) x=
      -directSphereTransport y x (surfaceGradient M (wedgeActualGreen weight t k x) y)+
        wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y) •
          directSphereTransport y x (outwardSphereNormal M c y) := by
  have hne:x≠y:=fun h=>hxM (h.symm ▸ hy)
  rw [wedge_actualGradient_transport hw ht htπ hI hx (hM.2.2.1 y hy) hne,
    wedgeNormalCoefficient_eq_inner hw ht htπ hI hx (hM.2.2.1 y hy) hne]
  have hsmul (a:ℝ) (z:V) : directSphereTransport y x (a•z)=a•directSphereTransport y x z := by
    unfold directSphereTransport
    rw [real_inner_smul_right,smul_sub,smul_smul]
    congr 1
    ring
  have hadd (u v:V) : directSphereTransport y x (u+v)=
      directSphereTransport y x u+directSphereTransport y x v:=by
    unfold directSphereTransport
    rw [inner_add_right,add_div,add_smul]
    abel
  conv_lhs => rw [wedge_source_gradient_decompose hM hc hy,hadd,hsmul]
  module

end YauGap.Rotation
