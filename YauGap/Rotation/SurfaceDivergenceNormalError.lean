module
public import YauGap.Rotation.SurfaceDivergenceCutoff

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_projected_normal_global {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {C:NNReal}(hC:LipschitzOnWith C (outwardSphereNormal M c) M)
    {x y:V}(hx:x∈M)(hy:y∈M):
    ‖surfaceTangent M x (directSphereTransport y x (outwardSphereNormal M c y))‖≤
      ((C:ℝ)+2)*dist x y:=by
  by_cases hd:dist x y≤1
  · exact surfaceDivergence_projected_normal_bound hM hc hC hx hy hd
  · have hνY:=outwardSphereNormal_spec hM hc hy
    let X:sphere (0:V) 1:=⟨x,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 x hx)⟩
    let Y:sphere (0:V) 1:=⟨y,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 y hy)⟩
    have h:=directSphereTransport_norm Y X (z:=outwardSphereNormal M c y)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνY.2.2.1)
    exact (wedge_surfaceTangent_norm_le hM hx _).trans
      (by rw [show ‖directSphereTransport y x (outwardSphereNormal M c y)‖=1 from h.trans hνY.1]
          nlinarith only [show 0≤(C:ℝ) by positivity,lt_of_not_ge hd,mul_nonneg (show 0≤(C:ℝ) by positivity) (dist_nonneg (x:=x) (y:=y))])

theorem surfaceDivergence_normal_chord_inner {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {x y:V}(hy:y∈M):
    |⟪outwardSphereNormal M c y,x⟫_ℝ|≤dist x y:=by
  have hν:=outwardSphereNormal_spec hM hc hy
  have ho:⟪outwardSphereNormal M c y,y⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_left.mp hν.2.2.1
  rw [←show ⟪outwardSphereNormal M c y,x-y⟫_ℝ=⟪outwardSphereNormal M c y,x⟫_ℝ by rw [inner_sub_right,ho,sub_zero]]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hν.1,one_mul,←dist_eq_norm])

theorem surfaceDivergence_angle_normal_coeff {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(hx:x∈M)(hy:y∈M)(hne:x≠y):
    deriv (wedgeAngleScalar n weight t k) ⟪x,y⟫_ℝ * ⟪outwardSphereNormal M c y,x⟫_ℝ =
      -wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y):=by
  let N:=outwardSphereNormal M c y
  have hν:=outwardSphereNormal_spec hM hc hy
  have hN:⟪N,y⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_left.mp hν.2.2.1
  have hhi:=wedge_inner_lt_one_of_off (hM.2.2.1 x hx) (hM.2.2.1 y hy) hne
  have hD:=((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hhi)).differentiableAt_one.hasDerivAt.comp_hasFDerivAt
      y (innerSL ℝ x).hasFDerivAt
  have he:gradient (wedgeActualGreen weight t k x) y=
      deriv (wedgeAngleScalar n weight t k) ⟪x,y⟫_ℝ • x:=by
    apply ext_inner_right ℝ
    intro z
    have hd:HasFDerivAt (wedgeActualGreen weight t k x) _ y:=hD
    rw [inner_gradient_left,hd.fderiv,real_inner_smul_left]
    rfl
  rw [wedgeNormalCoefficient_eq_inner hw ht htπ hI (hM.2.2.1 x hx) (hM.2.2.1 y hy) hne]
  simp only [neg_neg,roundGradient,he,roundProjection,inner_sub_right,real_inner_smul_right,real_inner_smul_left,show ⟪outwardSphereNormal M c y,y⟫_ℝ=0 from hN,mul_zero,sub_zero]

def surfaceKernelNormalError (M:Set V)(c:Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(j:ℕ)(x y:V):V:=
  -(deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ *
      ⟪outwardSphereNormal M c y,x⟫_ℝ) •
      surfaceTangent M x (directSphereTransport y x (outwardSphereNormal M c y))

def surfaceKernelNormalLimit (M:Set V)(c:Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(x y:V):V:=
  wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y) •
    surfaceTangent M x (directSphereTransport y x (outwardSphereNormal M c y))

theorem surfaceKernelNormalError_eventually_eq {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(hx:x∈M)(hy:y∈M)(hne:x≠y):
    ∀ᶠ j:ℕ in atTop,surfaceKernelNormalError M c weight t k j x y=
      surfaceKernelNormalLimit M c weight t k x y:=by
  let s:=⟪x,y⟫_ℝ
  have hs:s<1:=wedge_inner_lt_one_of_off (hM.2.2.1 x hx) (hM.2.2.1 y hy) hne
  filter_upwards [surfaceKernelCutoff_eventually_one hs,surfaceKernelCutoff_deriv_eventually_zero hs] with j hj hj'
  have hD:deriv (surfaceRegularizedAngle n weight t k j) s=
      deriv (wedgeAngleScalar n weight t k) s:=by
    unfold surfaceRegularizedAngle
    rw [deriv_fun_mul ((surfaceKernelCutoff_smooth j).differentiable (by simp) s)
      ((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs)).differentiableAt_one,
      hj,hj',zero_mul,one_mul,zero_add]
  unfold surfaceKernelNormalError surfaceKernelNormalLimit
  change -(deriv (surfaceRegularizedAngle n weight t k j) s*_)•_=_
  rw [hD,surfaceDivergence_angle_normal_coeff hM hc hw ht htπ hI hx hy hne,neg_neg]

end YauGap.Rotation
