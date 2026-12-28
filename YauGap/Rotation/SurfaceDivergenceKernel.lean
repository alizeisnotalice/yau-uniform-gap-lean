module
public import YauGap.Rotation.SurfaceDivergence
public import YauGap.Rotation.WedgeTangentialPotential
public import YauGap.Rotation.ExponentialGreenTruncate
public import YauGap.Absorption

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def surfaceKernelBump (n:ℕ):ContDiffBump (0:LocalAmbient n):=
  ⟨3/2,2,by norm_num,by norm_num⟩

/-- Diagonal cutoff in the angular inner-product variable. It vanishes on an
open neighborhood of the singular hyperplane, not only at the pole. -/
def surfaceKernelCutoff (j:ℕ) (s:ℝ):ℝ:=
  Real.smoothTransition ((1-s)*((j:ℝ)+1)-1)

theorem surfaceKernelCutoff_smooth (j:ℕ):ContDiff ℝ ∞ (surfaceKernelCutoff j):=
  (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).comp
    (((show ContDiff ℝ ∞ (fun s:ℝ=>1-s) from contDiff_const.sub contDiff_id).mul contDiff_const).sub contDiff_const)

theorem surfaceKernelCutoff_bounds (j:ℕ) (s:ℝ):
    0≤surfaceKernelCutoff j s ∧ surfaceKernelCutoff j s≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem surfaceKernelCutoff_eventually_one {s:ℝ}(hs:s<1):
    ∀ᶠ j:ℕ in atTop,surfaceKernelCutoff j s=1:=by
  obtain ⟨N,hN⟩:=exists_nat_ge (2/(1-s))
  filter_upwards [eventually_ge_atTop N] with j hj
  apply Real.smoothTransition.one_of_one_le
  have hle:2/(1-s)≤(j:ℝ)+1:=hN.trans (by exact_mod_cast Nat.le_succ_of_le hj)
  have h := (div_le_iff₀ (sub_pos.mpr hs)).mp hle
  nlinarith only [h]

def surfaceKernelRegularized (weight t:ℝ)(k:ℝ→ℝ)(x:V)(j:ℕ)(y:V):ℝ:=
  surfaceKernelBump n y*surfaceKernelCutoff j ⟪x,y⟫_ℝ*wedgeActualGreen weight t k x y

theorem surfaceKernelRegularized_C1 {weight t:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)) (x:V)(j:ℕ):
    ContDiff ℝ 1 (surfaceKernelRegularized weight t k x j):=by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy:⟪x,y⟫_ℝ<1
  · have hK:=wedge_angularGreen_C1 hw ht htπ hI x
    have hO:IsOpen {z:V|⟪x,z⟫_ℝ<1}:=isOpen_lt (innerSL ℝ x).continuous continuous_const
    apply ContDiffAt.mul
    · exact ((show ContDiff ℝ 1 (surfaceKernelBump n : V→ℝ) from (surfaceKernelBump n).contDiff)).contDiffAt.mul
        (((surfaceKernelCutoff_smooth j).comp (innerSL ℝ x).contDiff).of_le (by simp)).contDiffAt
    · exact hK.contDiffAt (hO.mem_nhds hy)
  · have hlt:(1-⟪x,y⟫_ℝ)*((j:ℝ)+1)-1<0:=by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hy))
        (show 0≤(j:ℝ)+1 by positivity)]
    have hc:Continuous (fun z:V=>(1-⟪x,z⟫_ℝ)*((j:ℝ)+1)-1):=
      ((continuous_const.sub (innerSL ℝ x).continuous).mul_const _).sub continuous_const
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.tendsto (Iio_mem_nhds hlt)] with z hz
    unfold surfaceKernelRegularized surfaceKernelCutoff
    rw [Real.smoothTransition.zero_of_nonpos hz.le,mul_zero,zero_mul]

theorem surfaceKernelRegularized_compact (weight t:ℝ)(k:ℝ→ℝ)(x:V)(j:ℕ):
    HasCompactSupport (surfaceKernelRegularized weight t k x j):=
  (surfaceKernelBump n).hasCompactSupport.mul_right.mul_right

theorem surfaceKernelRegularized_support {weight t:ℝ}{k:ℝ→ℝ}
    (htπ:t≤π/2) (x y:V)(j:ℕ)(hs:⟪x,y⟫_ℝ<0):
    surfaceKernelRegularized weight t k x j y=0 ∧
      fderiv ℝ (surfaceKernelRegularized weight t k x j) y=0:=by
  have he:surfaceKernelRegularized weight t k x j=ᶠ[𝓝 y] fun _=>0:=by
    filter_upwards [(innerSL ℝ x).continuous.continuousAt.tendsto (Iio_mem_nhds hs)] with z hz
    have hz':⟪x,z⟫_ℝ<0:=hz
    have hA:π/2≤Real.arccos ⟪x,z⟫_ℝ:=by rw [←arccos_zero]; exact arccos_le_arccos hz'.le
    simp [surfaceKernelRegularized,wedgeActualGreen,radialCompactGreen_outer n weight t k (htπ.trans hA)]
  exact ⟨he.self_of_nhds,he.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv)⟩

theorem surfaceKernelRegularized_abs_le (weight t:ℝ)(k:ℝ→ℝ)(x y:V)(j:ℕ):
    |surfaceKernelRegularized weight t k x j y|≤|wedgeActualGreen weight t k x y|:=by
  unfold surfaceKernelRegularized
  rw [abs_mul,abs_mul,abs_of_nonneg (surfaceKernelBump n).nonneg,
    abs_of_nonneg (surfaceKernelCutoff_bounds _ _).1]
  have h:surfaceKernelBump n y*surfaceKernelCutoff j ⟪x,y⟫_ℝ≤1:=
    (mul_le_of_le_one_left (surfaceKernelCutoff_bounds _ _).1 (surfaceKernelBump n).le_one).trans
      (surfaceKernelCutoff_bounds _ _).2
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem surfaceKernelRegularized_ae_tendsto {M:Set V}(hM:Hypersurface M)(hn:0<n)
    (weight t:ℝ)(k:ℝ→ℝ)(x:V)(hx:‖x‖=1):
    ∀ᵐ y∂surfaceMeasure M,Tendsto (fun j=>surfaceKernelRegularized weight t k x j y) atTop
      (𝓝 (wedgeActualGreen weight t k x y)):=by
  have hne:∀ᵐ y∂surfaceMeasure M,y≠x:=by
    rw [ae_iff]
    simpa using Absorption.surfaceMeasure_singleton hn M x
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet,hne] with y hy hxy
  have hy1:=hM.2.2.1 y hy
  have hs:⟪x,y⟫_ℝ<1:=wedge_inner_lt_one_of_off hx hy1 hxy.symm
  have hb:surfaceKernelBump n y=1:=by
    apply (surfaceKernelBump n).one_of_mem_closedBall
    change dist y 0≤3/2
    rw [dist_zero_right,hy1]; norm_num
  apply tendsto_const_nhds.congr'
  filter_upwards [surfaceKernelCutoff_eventually_one hs] with j hj
  simp [surfaceKernelRegularized,hj,hb]

end YauGap.Rotation
