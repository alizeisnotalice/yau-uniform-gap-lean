module
public import YauGap.Rotation.ProfileTangentialDualRemainder

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileFarCutoff (δ s:ℝ):ℝ:=Real.smoothTransition ((1-s)/δ^2-1)

theorem profileFarCutoff_smooth (δ:ℝ):ContDiff ℝ ∞ (profileFarCutoff δ):=
  (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).comp
    (((show ContDiff ℝ ∞ (fun s:ℝ=>1-s) from contDiff_const.sub contDiff_id).div_const _).sub contDiff_const)

theorem profileFarCutoff_bounds (δ s:ℝ):
    0≤profileFarCutoff δ s∧profileFarCutoff δ s≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem profileFarCutoff_zero {δ s:ℝ}(hδ:0<δ)(hs:1-s≤δ^2):
    profileFarCutoff δ s=0:=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (sq_pos_of_pos hδ)).mpr hs))

theorem profileFarCutoff_one {δ s:ℝ}(hδ:0<δ)(hs:2*δ^2≤1-s):
    profileFarCutoff δ s=1:=
  Real.smoothTransition.one_of_one_le (by
    have h:2≤(1-s)/δ^2:=(le_div_iff₀ (sq_pos_of_pos hδ)).mpr hs
    linarith)

theorem profileFarCutoff_deriv (δ s:ℝ):
    deriv (profileFarCutoff δ) s=
      (-1/δ^2)*deriv Real.smoothTransition ((1-s)/δ^2-1):=by
  have hD:HasDerivAt (fun z:ℝ=>(1-z)/δ^2-1) (-1/δ^2) s:=by
    have hh:=(((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).div_const (δ^2)).sub_const 1
    convert hh using 1 <;> simp
  have h:HasDerivAt (profileFarCutoff δ) _ s:=
    ((show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).differentiable_one _).hasDerivAt.comp s hD
  rw [h.deriv,mul_comm]

theorem profileFarCutoff_deriv_support {δ s:ℝ}(hδ:0<δ)
    (h:deriv (profileFarCutoff δ) s≠0):
    δ^2≤1-s∧1-s≤2*δ^2:=by
  constructor
  · by_contra! hs
    have hE:profileFarCutoff δ=ᶠ[𝓝 s] fun _=>0:=by
      have hC:Continuous (fun z:ℝ=>1-z):=continuous_const.sub continuous_id
      filter_upwards [hC.continuousAt.tendsto (Iio_mem_nhds hs)] with z hz
      exact profileFarCutoff_zero hδ (show 1-z<δ^2 from hz).le
    exact h (hE.deriv_eq.trans (deriv_const _ _))
  · by_contra! hs
    have hE:profileFarCutoff δ=ᶠ[𝓝 s] fun _=>1:=by
      have hC:Continuous (fun z:ℝ=>1-z):=continuous_const.sub continuous_id
      filter_upwards [hC.continuousAt.tendsto (Ioi_mem_nhds hs)] with z hz
      exact profileFarCutoff_one hδ (show 2*δ^2<1-z from hz).le
    exact h (hE.deriv_eq.trans (deriv_const _ _))

def profileFarAngle (n:ℕ)(weight t δ:ℝ)(k:ℝ→ℝ)(s:ℝ):ℝ:=
  profileFarCutoff δ s*wedgeAngleScalar n weight t k s

theorem profileFarAngle_C1 {weight t δ:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)):
    ContDiff ℝ 1 (profileFarAngle n weight t δ k):=by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs:s<1
  · exact ((profileFarCutoff_smooth δ).of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contDiffAt.mul
      ((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs))
  · have hlt:1-s<δ^2:=lt_of_le_of_lt (sub_nonpos.mpr (le_of_not_gt hs)) (sq_pos_of_pos hδ)
    have hC:Continuous (fun z:ℝ=>1-z):=continuous_const.sub continuous_id
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hC.continuousAt.tendsto (Iio_mem_nhds hlt)] with z hz
    unfold profileFarAngle
    rw [profileFarCutoff_zero hδ (show 1-z<δ^2 from hz).le,zero_mul]

theorem profileFarAngle_support {weight t δ:ℝ}{k:ℝ→ℝ}(htπ:t≤π/2)
    {x y:V}(h:Real.arccos ⟪x,y⟫_ℝ≥t):
    profileFarAngle n weight t δ k ⟪x,y⟫_ℝ=0:=by
  simp [profileFarAngle,wedgeAngleScalar,radialCompactGreen_outer n weight t k h]

theorem profileFarAngle_deriv_support {weight t δ:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {s:ℝ}(h:Real.arccos s≥t):
    deriv (profileFarAngle n weight t δ k) s=0:=by
  by_cases hs:s<0
  · have he:profileFarAngle n weight t δ k=ᶠ[𝓝 s] fun _=>0:=by
      filter_upwards [Iio_mem_nhds hs] with z hz
      have ht':π/2≤Real.arccos z:=by rw [←arccos_zero];exact arccos_le_arccos (show z<0 from hz).le
      simp [profileFarAngle,wedgeAngleScalar,radialCompactGreen_outer n weight t k (htπ.trans ht')]
    rw [he.deriv_eq,deriv_const]
  · have hhi:s<1:=by
      by_contra! hhi
      have hA:Real.arccos s=0:=Real.arccos_eq_zero.mpr hhi
      rw [hA] at h;linarith
    have hD:=((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hhi)).differentiableAt_one
    have hK:deriv (wedgeAngleScalar n weight t k) s=0:=by
      have hD':HasDerivAt (wedgeAngleScalar n weight t k) _ s:=
        (wedge_radialDerivative_positive hw ht htπ hI (Real.arccos_pos.mpr hhi)).comp s
          (Real.hasDerivAt_arccos (by linarith [le_of_not_gt hs]) hhi.ne)
      rw [hD'.deriv,wedge_radialGreen_derivative_outer n hw ht htπ hI h,zero_mul]
    unfold profileFarAngle
    rw [deriv_fun_mul ((profileFarCutoff_smooth δ).differentiable (by simp) s) hD,
      hK,show wedgeAngleScalar n weight t k s=0 from radialCompactGreen_outer n weight t k h,mul_zero,mul_zero,zero_add]

end YauGap.Rotation
