module

public import YauGap.Rotation.WedgeTangentialKernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

def wedgeTransportBump : ContDiffBump (1/2:ℝ) :=
  ⟨3/4,1,by norm_num,by norm_num⟩

/-- Globally smooth positive denominator, identical with 1+s near [0,1]. -/
def wedgeTransportDenom (s:ℝ):ℝ:=1+wedgeTransportBump s*s

theorem wedgeTransportDenom_pos (s:ℝ) : 0<wedgeTransportDenom s := by
  have hb0:=wedgeTransportBump.nonneg (x:=s)
  have hb1:=wedgeTransportBump.le_one (x:=s)
  by_cases hs:(-1/2:ℝ)<s
  · by_cases h0:0≤s
    · unfold wedgeTransportDenom
      nlinarith [mul_nonneg hb0 h0]
    · have hmul : s≤wedgeTransportBump s*s:=by
        nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (neg_nonneg.mpr (le_of_not_ge h0))]
      unfold wedgeTransportDenom
      linarith
  · have hzero : wedgeTransportBump s=0 := by
      apply wedgeTransportBump.zero_of_le_dist
      change 1≤dist s (1/2:ℝ)
      rw [Real.dist_eq,abs_of_nonpos (by linarith : s-1/2≤0)]
      linarith
    simp [wedgeTransportDenom,hzero]

theorem wedgeTransportDenom_smooth : ContDiff ℝ ∞ wedgeTransportDenom :=
  contDiff_const.add (wedgeTransportBump.contDiff.mul contDiff_id)

def wedgeTransportCoeff (x v:V) (y:V):ℝ:=
  (⟪v,x⟫_ℝ+⟪v,y⟫_ℝ)/wedgeTransportDenom ⟪x,y⟫_ℝ

theorem wedgeTransportCoeff_smooth (x v:V) : ContDiff ℝ ∞ (wedgeTransportCoeff x v) :=
  (contDiff_const.add (innerSL ℝ v).contDiff).div
    (wedgeTransportDenom_smooth.comp (innerSL ℝ x).contDiff)
    (fun y=> (wedgeTransportDenom_pos _).ne')

theorem wedgeTransportCoeff_eventuallyEq {x y:V} (v:V) (hs:⟪x,y⟫_ℝ∈Icc 0 1) :
    wedgeTransportCoeff x v=ᶠ[𝓝 y] fun z=>(⟪v,x⟫_ℝ+⟪v,z⟫_ℝ)/(1+⟪x,z⟫_ℝ) := by
  have hBall : ⟪x,y⟫_ℝ∈ball (1/2:ℝ) (3/4:ℝ) := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hN : ∀ᶠ z in 𝓝 y,⟪x,z⟫_ℝ∈ball (1/2:ℝ) (3/4:ℝ) :=
    (innerSL ℝ x).continuous.continuousAt.tendsto (isOpen_ball.mem_nhds hBall)
  filter_upwards [hN] with z hz
  unfold wedgeTransportCoeff wedgeTransportDenom
  rw [wedgeTransportBump.one_of_mem_closedBall (ball_subset_closedBall hz : ⟪x,z⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ)),one_mul]

theorem wedgeTransportCoeff_value {x y:V} (v:V) (hs:⟪x,y⟫_ℝ∈Icc 0 1) :
    wedgeTransportCoeff x v y=(⟪v,x⟫_ℝ+⟪v,y⟫_ℝ)/(1+⟪x,y⟫_ℝ) :=
  (wedgeTransportCoeff_eventuallyEq v hs).self_of_nhds

theorem wedgeTransportCoeff_derivative {x y:V} (v u:V) (hs:⟪x,y⟫_ℝ∈Icc 0 1) :
    fderiv ℝ (wedgeTransportCoeff x v) y u=
      ((1+⟪x,y⟫_ℝ)*⟪v,u⟫_ℝ-(⟪v,x⟫_ℝ+⟪v,y⟫_ℝ)*⟪x,u⟫_ℝ)/(1+⟪x,y⟫_ℝ)^2 := by
  have hden : (1+⟪x,y⟫_ℝ)≠0:=by linarith [hs.1]
  have hA : HasFDerivAt (fun z:V=>⟪v,x⟫_ℝ+⟪v,z⟫_ℝ) (innerSL ℝ v) y :=
    (innerSL ℝ v).hasFDerivAt.const_add _
  have hB : HasFDerivAt (fun z:V=>1+⟪x,z⟫_ℝ) (innerSL ℝ x) y :=
    (innerSL ℝ x).hasFDerivAt.const_add _
  have hC := ((wedgeTransportCoeff_smooth x v).differentiable (by simp) y).hasFDerivAt
  have hprod := hC.mul hB
  have hE : (fun z=>wedgeTransportCoeff x v z*(1+⟪x,z⟫_ℝ))=ᶠ[𝓝 y]
      fun z=>⟪v,x⟫_ℝ+⟪v,z⟫_ℝ := by
    filter_upwards [wedgeTransportCoeff_eventuallyEq v hs,
      (innerSL ℝ x).continuous.continuousAt.tendsto
        (show Ioi (-1:ℝ)∈𝓝 ⟪x,y⟫_ℝ from Ioi_mem_nhds (by linarith [hs.1]))]
      with z hz hz'
    rw [hz]
    exact div_mul_cancel₀ _ (by have hh : -1<⟪x,z⟫_ℝ:=hz'; linarith)
  have hd := (hprod.congr_of_eventuallyEq hE.symm).unique hA
  have he := DFunLike.congr_fun hd u
  change wedgeTransportCoeff x v y*⟪x,u⟫_ℝ+
     (1+⟪x,y⟫_ℝ)*fderiv ℝ (wedgeTransportCoeff x v) y u=⟪v,u⟫_ℝ at he
  rw [wedgeTransportCoeff_value v hs] at he
  field_simp [hden] at he ⊢
  nlinarith [he]
theorem wedgeTransportCoeff_bounds {x y:V} (hx:‖x‖=1) (hy:‖y‖=1)
    (v u:V) (hs:⟪x,y⟫_ℝ∈Icc 0 1) :
    |wedgeTransportCoeff x v y|≤2*‖v‖ ∧
      |fderiv ℝ (wedgeTransportCoeff x v) y u|≤4*‖v‖*‖u‖ := by
  have hden:1≤1+⟪x,y⟫_ℝ:=by linarith [hs.1]
  have hden2:1+⟪x,y⟫_ℝ≤2:=by linarith [hs.2]
  have hnum:|⟪v,x⟫_ℝ+⟪v,y⟫_ℝ|≤2*‖v‖:=by
    refine (abs_add_le _ _).trans ?_
    have h1:=abs_real_inner_le_norm v x
    have h2:=abs_real_inner_le_norm v y
    rw [hx,mul_one] at h1
    rw [hy,mul_one] at h2
    linarith
  constructor
  · rw [wedgeTransportCoeff_value v hs,abs_div,abs_of_pos (by linarith : 0<1+⟪x,y⟫_ℝ)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  · rw [wedgeTransportCoeff_derivative v u hs,abs_div,abs_of_nonneg (sq_nonneg (1+⟪x,y⟫_ℝ))]
    have hD2 : 1≤(1+⟪x,y⟫_ℝ)^2:=by nlinarith [sq_nonneg ⟪x,y⟫_ℝ,hs.1]
    refine (div_le_self (abs_nonneg _) hD2).trans ?_
    have htri (a b:ℝ):|a-b|≤|a|+|b|:=by
      simpa [sub_eq_add_neg] using abs_add_le a (-b)
    refine (htri _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1+⟪x,y⟫_ℝ)]
    have h1:=abs_real_inner_le_norm v u
    have h2:=abs_real_inner_le_norm x u
    rw [hx,one_mul] at h2
    calc
      _≤2*(‖v‖*‖u‖)+(2*‖v‖)*‖u‖:=add_le_add
        (mul_le_mul hden2 h1 (abs_nonneg _) (by positivity))
        (mul_le_mul hnum h2 (abs_nonneg _) (by positivity))
      _=_:=by ring

end YauGap.Rotation
