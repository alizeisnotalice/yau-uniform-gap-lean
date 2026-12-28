module

public import YauGap.Rotation.ExponentialGreenL1
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Module

/-! # Actual spherical Green derivative in chord coordinates

The radial function is the already proved whole-sphere uniform-background
Green function. Its pointwise derivative is used away from the two poles;
no derivative is assigned at the artificially normalized antipodal value. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped InnerProductSpace Topology ENNReal

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

def localGreenAngle (x y : F) : ℝ := Real.arccos ⟪y,x⟫_ℝ

def localGreenTail (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) (a : ℝ) : ℝ :=
  ∫ l in a..π, sphericalRadialAreaRatio F n * Real.sin l^n

def localGreenGamma (r : ℝ) : ℝ := Real.sqrt (1-r^2/4)

def localGreenGradient (n : ℕ) (x y : F) : F :=
  sphereProjectedGradient (fun z=>sphericalGlobalGreenRadial F n (localGreenAngle z y)) x

theorem localGreen_inner_chord {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ⟪y,x⟫_ℝ=1-dist x y^2/2 := by
  have h := norm_sub_sq_real x y
  simp only [hx,hy,one_pow] at h
  rw [←dist_eq_norm] at h
  rw [real_inner_comm x y]
  linarith

theorem localGreen_angle_mem {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr2 : dist x y<2) : localGreenAngle x y∈Ioo 0 π := by
  rw [localGreenAngle,localGreen_inner_chord hx hy]
  refine ⟨Real.arccos_pos.mpr ?_,Real.arccos_lt_pi.mpr ?_⟩
  · nlinarith [sq_pos_of_pos hr]
  · nlinarith [mul_pos hr (sub_pos.mpr hr2)]

theorem localGreen_angle_le_halfPi {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr1 : dist x y≤1) : localGreenAngle x y≤π/2 := by
  rw [localGreenAngle,Real.arccos_le_pi_div_two,localGreen_inner_chord hx hy]
  nlinarith [mul_nonneg (dist_nonneg (x:=x) (y:=y)) (sub_nonneg.mpr hr1)]

theorem localGreen_sin_chord {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr2 : dist x y<2) :
    Real.sin (localGreenAngle x y)=dist x y*localGreenGamma (dist x y) := by
  have hr : 0≤dist x y := dist_nonneg
  have hRad : 0≤1-dist x y^2/4 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr2.le)]
  rw [localGreenAngle,Real.sin_arccos,localGreen_inner_chord hx hy,localGreenGamma,
    show 1-(1-dist x y^2/2)^2=(dist x y)^2*(1-dist x y^2/4) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem localGreenGamma_near {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    1/2≤localGreenGamma r ∧ localGreenGamma r≤1 ∧ 1-localGreenGamma r≤r/4 := by
  have hs : 0≤1-r^2/4 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hsq := Real.sq_sqrt hs
  have hg : 0≤localGreenGamma r := Real.sqrt_nonneg _
  change (localGreenGamma r)^2=1-r^2/4 at hsq
  have hLo : 1/2≤localGreenGamma r := by
    by_contra! hb
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1),
      mul_pos (sub_pos.mpr hb) (show 0<1/2+localGreenGamma r by linarith)]
  have hHi : localGreenGamma r≤1 := by
    by_contra! hb
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0<localGreenGamma r+1 by linarith)]
  refine ⟨hLo,hHi,?_⟩
  have hProd := mul_nonneg (sub_nonneg.mpr hHi) hg
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]

theorem localGreen_angle_chord_bound {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    localGreenAngle x y≤(π/2)*dist x y := by
  have hr2 : dist x y<2 := hr1.trans_lt (by norm_num)
  have ha := localGreen_angle_mem hx hy hr hr2
  have hsin := Real.mul_le_sin ha.1.le (localGreen_angle_le_halfPi hx hy hr1)
  rw [localGreen_sin_chord hx hy hr2] at hsin
  have hHi := (localGreenGamma_near hr hr1).2.1
  have hB := hsin.trans (mul_le_of_le_one_right hr.le hHi)
  have h := mul_le_mul_of_nonneg_left hB pi_div_two_pos.le
  have he : π/2*(2/π*localGreenAngle x y)=localGreenAngle x y := by field_simp [pi_ne_zero]
  rwa [he] at h

theorem localGreenTail_bounds (n : ℕ) (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    (y : sphere (0:F) 1) {a : ℝ} (ha : a∈Ioo 0 π) :
    0≤localGreenTail F n a ∧ localGreenTail F n a≤1 ∧
      1-localGreenTail F n a≤sphericalRadialAreaRatio F n*a := by
  let ω:=sphericalRadialAreaRatio F n
  let d : ℝ→ℝ := fun l=>ω*Real.sin l^n
  have hω : 0<ω := sphericalRadialAreaRatio_pos n
  have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have hLo : 0≤localGreenTail F n a :=
    intervalIntegral.integral_nonneg ha.2.le (fun l hl=>
      mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.le.trans hl.1,hl.2⟩) _))
  have hMass : (∫ l in 0..π,d l)=1:=sphericalRadialAreaRatio_integral n b y
  have hSpl := intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable (μ:=volume) 0 a) (hd.intervalIntegrable (μ:=volume) a π)
  change (∫ l in 0..a,d l)+localGreenTail F n a=(∫ l in 0..π,d l) at hSpl
  rw [hMass] at hSpl
  have hInit : 0≤∫ l in 0..a,d l := intervalIntegral.integral_nonneg ha.1.le
    (fun l hl=>mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hl.1,hl.2.trans ha.2.le⟩) _))
  have hBound : (∫ l in 0..a,d l)≤ω*a := by
    have h := intervalIntegral.integral_mono_on ha.1.le (hd.intervalIntegrable 0 a)
      (continuous_const.intervalIntegrable 0 a : IntervalIntegrable (fun _:ℝ=>ω) volume 0 a)
      (fun l hl=>by
        change ω*Real.sin l^n≤ω
        simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨hl.1,hl.2.trans ha.2.le⟩)
            (Real.sin_le_one l) n) hω.le)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at h
    exact h
  exact ⟨hLo,by linarith,by linarith⟩

/-- Exact derivative of the actual radial primitive with the actual tail,
rather than merely a proportional size estimate. -/
theorem localGreen_radial_hasDerivAt (n : ℕ) {a : ℝ} (ha : a∈Ioo 0 π) :
    HasDerivAt (sphericalGlobalGreenRadial F n)
      (-localGreenTail F n a/(sphericalRadialAreaRatio F n*Real.sin a^n)) a := by
  let ω := sphericalRadialAreaRatio F n
  let d := fun l:ℝ=>ω*Real.sin l^n
  have hω : 0<ω := sphericalRadialAreaRatio_pos n
  have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have hQ : ContinuousOn (fun a=> ∫ l in π..a,d l) (Ioo 0 π) :=
    ((hd.intervalIntegrable 0 π).absolutelyContinuousOnInterval_intervalIntegral
      (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)
  have hh := greenFluxPrimitive_hasDerivAt n hω hQ ha
  change HasDerivAt (sphericalGlobalGreenRadial F n) ((∫ l in π..a,d l)/d a) a at hh
  rw [intervalIntegral.integral_symm a π] at hh
  exact hh

/-- Exact physical spherical gradient in the ambient tangent projection. -/
theorem localGreenGradient_exact (n : ℕ) {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr2 : dist x y<2) :
    localGreenGradient n x y =
      (localGreenTail F n (localGreenAngle x y) /
        (sphericalRadialAreaRatio F n*(Real.sin (localGreenAngle x y))^(n+1))) •
        (y-⟪y,x⟫_ℝ • x) := by
  let a := localGreenAngle x y
  let ω := sphericalRadialAreaRatio F n
  let T := localGreenTail F n a
  let s := Real.sin a
  have ha : a∈Ioo 0 π := localGreen_angle_mem hx hy hr hr2
  have hs : 0<s := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hω : 0<ω := sphericalRadialAreaRatio_pos n
  have hI := localGreen_inner_chord hx hy
  have hI₁ : -1<⟪y,x⟫_ℝ := by rw [hI]; nlinarith [mul_pos hr (sub_pos.mpr hr2)]
  have hI₂ : ⟪y,x⟫_ℝ<1 := by rw [hI]; nlinarith [sq_pos_of_pos hr]
  have hsqrt : Real.sqrt (1-⟪y,x⟫_ℝ^2)=s := (Real.sin_arccos _).symm
  have hA : HasFDerivAt (fun z:F=>localGreenAngle z y)
      ((-(1/s)) • innerSL ℝ y) x := by
    have hd := (Real.hasDerivAt_arccos hI₁.ne' hI₂.ne).comp_hasFDerivAt x
      ((innerSL ℝ y).hasFDerivAt (x:=x))
    simpa only [hsqrt,Function.comp_def,localGreenAngle,innerSL_apply_apply] using hd
  have hD := (localGreen_radial_hasDerivAt (F:=F) n ha).comp_hasFDerivAt x hA
  have hg : gradient (fun z=>sphericalGlobalGreenRadial F n (localGreenAngle z y)) x =
      (T/(ω*s^(n+1))) • y := by
    unfold gradient
    change (toDual ℝ F).symm (fderiv ℝ (sphericalGlobalGreenRadial F n ∘ fun z=>localGreenAngle z y) x)=_
    rw [hD.fderiv]
    change (toDual ℝ F).symm (((-T/(ω*s^n)) • ((-(1/s)) • innerSL ℝ y)))=_
    rw [smul_smul,map_smul]
    have hdual : (toDual ℝ F).symm (innerSL ℝ y)=y := by
      exact (toDual ℝ F).symm_apply_apply y
    rw [hdual]
    congr 1
    rw [pow_succ]
    field_simp [hω.ne',hs.ne']
  unfold localGreenGradient sphereProjectedGradient roundProjection
  rw [hg,real_inner_smul_left,smul_sub,smul_smul]

end YauGap.Sampling
