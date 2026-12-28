module

public import YauGap.Sampling.LocalGreenDerivativeAngular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Actual near-diagonal value bound for the global spherical Green kernel -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem localGreen_radial_size (n : ℕ) (hn : 2≤n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F) (y : sphere (0:F) 1)
    {a : ℝ} (ha : 0<a) (haπ : a≤π/2) :
    0≤sphericalGlobalGreenRadial F n a ∧
      sphericalGlobalGreenRadial F n a≤
      ((π/2)^n/(sphericalRadialAreaRatio F n*((n:ℝ)-1)))*a^(1-(n:ℝ)) := by
  let ω:=sphericalRadialAreaRatio F n
  let d := fun l:ℝ=>ω*Real.sin l^n
  let T := localGreenTail F n
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hn' : 1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
  have hs : ∀l∈Icc a (π/2),l∈Ioo (0:ℝ) π:=fun l hl=>
    ⟨ha.trans_le hl.1,hl.2.trans_lt (by linarith [pi_pos])⟩
  have he : sphericalGlobalGreenRadial F n a=∫ l in a..π/2,T l/d l := by
    unfold sphericalGlobalGreenRadial greenFluxPrimitive
    rw [if_pos (hs a ⟨le_rfl,haπ⟩),intervalIntegral.integral_symm a (π/2),←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro l _
    change -((∫ v in π..l,d v)/d l)=T l/d l
    rw [intervalIntegral.integral_symm l π,neg_div,neg_neg]
    rfl
  have hLo (l : ℝ) (hl : l∈Icc a (π/2)) : 0≤T l/d l :=
    div_nonneg (localGreenTail_bounds n b y (hs l hl)).1
      (mul_nonneg hω.le (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi (hs l hl).1 (hs l hl).2).le _))
  have hB (l : ℝ) (hl : l∈Icc a (π/2)) :
      T l/d l≤((π/2)^n/ω)*l^(-(n:ℝ)) := by
    have hl0 := ha.trans_le hl.1
    have hSin := Real.mul_le_sin hl0.le hl.2
    have hDen : 0<ω*(2/π*l)^n:=mul_pos hω (pow_pos (mul_pos (div_pos (by norm_num) pi_pos) hl0) _)
    calc
      _≤1/d l := div_le_div_of_nonneg_right (localGreenTail_bounds n b y (hs l hl)).2.1 (by
        dsimp [d]; exact mul_nonneg hω.le (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi (hs l hl).1 (hs l hl).2).le _))
      _≤1/(ω*(2/π*l)^n) := div_le_div_of_nonneg_left zero_le_one hDen
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSin _) hω.le)
      _=_:=by
        rw [Real.rpow_neg hl0.le,Real.rpow_natCast,mul_pow,div_pow]
        field_simp [hω.ne',hl0.ne',pi_ne_zero]
        rw [←mul_pow]
        congr 1
        ring
  have hInt : IntervalIntegrable (fun l=>T l/d l) volume a (π/2) := by
    have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
    have hCont : Continuous (T : ℝ→ℝ) := by
      have h : Continuous (fun z:ℝ=>∫ l in π..z,d l) :=
        intervalIntegral.continuous_primitive (μ:=volume) (fun a b=>hd.intervalIntegrable a b) π
      have heq : T=(fun z=>-(∫ l in π..z,d l)) := by
        funext z
        change (∫ l in z..π,d l)=-(∫ l in π..z,d l)
        exact intervalIntegral.integral_symm π z
      rw [heq]
      exact h.neg
    have H := hCont.continuousOn.div hd.continuousOn
      (fun l hl=> (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi (hs l hl).1 (hs l hl).2) _)).ne')
    exact H.intervalIntegrable_of_Icc haπ
  have hn0 : (0:ℝ)∉uIcc a (π/2):=by simp [uIcc_of_le haπ,ha.not_ge]
  have hPow := intervalIntegral.intervalIntegrable_rpow (μ:=volume) (a:=a) (b:=π/2)
    (r:=-(n:ℝ)) (Or.inr hn0)
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg haπ hLo,?_⟩
  calc
    _≤∫ l in a..π/2,((π/2)^n/ω)*l^(-(n:ℝ)) :=
      intervalIntegral.integral_mono_on haπ hInt (hPow.const_mul _) hB
    _=((π/2)^n/(ω*((n:ℝ)-1)))*(a^(1-(n:ℝ))-(π/2)^(1-(n:ℝ))) := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,hn0⟩),
        show -(n:ℝ)+1=1-(n:ℝ) by ring]
      field_simp [hω.ne',show 1-(n:ℝ)≠0 by linarith,show (n:ℝ)-1≠0 by linarith]
      ring
    _≤_:=mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg pi_div_two_pos.le _))
      (by positivity)

/-- Literal inverse order n−1 size of the near-pole global Green function
in chord rather than angular distance. -/
theorem localGreen_value_size (n : ℕ) (hn : 2≤n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F)
    {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hr : 0<dist x y) (hr1 : dist x y≤1) :
    |sphericalGlobalGreenRadial F n (localGreenAngle x y)|≤
      ((π/2)^n/(sphericalRadialAreaRatio F n*((n:ℝ)-1)))*(2:ℝ)^((n:ℝ)-1)*
        (dist x y)^(1-(n:ℝ)) := by
  have ha:=localGreen_angle_mem hx hy hr (hr1.trans_lt (by norm_num))
  have hSize:=localGreen_radial_size n hn b ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
    ha.1 (localGreen_angle_le_halfPi hx hy hr1)
  have hγ := localGreenGamma_near hr hr1
  have hLower : dist x y/2≤localGreenAngle x y := by
    have hSin := Real.sin_le ha.1.le
    rw [localGreen_sin_chord hx hy (hr1.trans_lt (by norm_num))] at hSin
    exact (show dist x y/2≤dist x y*localGreenGamma (dist x y) by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by norm_num; exact hγ.1) hr.le).trans hSin
  rw [abs_of_nonneg hSize.1]
  refine hSize.2.trans ?_
  have hω : 0<sphericalRadialAreaRatio F n:=sphericalRadialAreaRatio_pos n
  have hn' : 1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
  calc
    _≤((π/2)^n/(sphericalRadialAreaRatio F n*((n:ℝ)-1)))*(dist x y/2)^(1-(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hr) hLower (by linarith))
        (by positivity)
    _=_:=by rw [Real.div_rpow hr.le (by norm_num),show 1-(n:ℝ)=-((n:ℝ)-1) by ring,
        Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul]; ring

end YauGap.Sampling
