module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Sampling

open Metric Set

/-- The reflected-pole formula has this boundary factor. -/
noncomputable def localGreenBoundaryFactor (d s : ℝ) : ℝ := min 1 (d/s)

theorem localGreenBoundaryFactor_nonneg {d s : ℝ} (hd : 0≤d) (hs : 0<s) :
    0≤localGreenBoundaryFactor d s := le_min zero_le_one (div_nonneg hd hs.le)

theorem localGreenBoundaryFactor_le_one (d s : ℝ) : localGreenBoundaryFactor d s≤1 :=
  min_le_left _ _

theorem localGreenBoundaryFactor_scale {d s u A : ℝ} (hd : 0≤d)
    (hs : 0<s) (hu : 0<u) (hA : 1≤A) (h : u≤A*s) :
    localGreenBoundaryFactor d s≤A*localGreenBoundaryFactor d u := by
  unfold localGreenBoundaryFactor
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hA)]
  apply le_min
  · exact (min_le_left _ _).trans (by simpa using hA)
  · apply (min_le_right _ _).trans
    rw [←mul_div_assoc,le_div_iff₀ hu,div_mul_eq_mul_div,div_le_iff₀ hs]
    nlinarith

/-- The key near-side boundary cancellation in the 3G estimate. -/
theorem localGreenBoundaryFactor_bridge {z y s t : ℝ} (hz : 0≤z) (hy : 0≤y)
    (hs : 0<s) (ht : 0<t) (h : y≤z+s) :
    localGreenBoundaryFactor z s*localGreenBoundaryFactor y t≤min 1 (2*z/t) := by
  have hBz := localGreenBoundaryFactor_nonneg hz hs
  have hBy := localGreenBoundaryFactor_nonneg hy ht
  apply le_min
  · exact (mul_le_mul (localGreenBoundaryFactor_le_one z s)
      (localGreenBoundaryFactor_le_one y t) hBy zero_le_one).trans_eq (by ring)
  · unfold localGreenBoundaryFactor
    have h0 : min 1 (z/s)*y≤2*z := by
      by_cases hzs : s≤z
      · rw [min_eq_left ((le_div_iff₀ hs).2 (by linarith))]
        linarith
      · have hzs' := le_of_not_ge hzs
        rw [min_eq_right ((div_le_iff₀ hs).2 (by linarith))]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hs).2
        nlinarith [mul_le_mul_of_nonneg_left h hz,mul_le_mul_of_nonneg_left hzs' hz]
    calc
      _≤min 1 (z/s)*(y/t) := mul_le_mul_of_nonneg_left (min_le_right _ _) hBz
      _=(min 1 (z/s)*y)/t := by ring
      _≤_ := div_le_div_of_nonneg_right h0 ht.le

noncomputable def localGreenModel (a z y s : ℝ) : ℝ :=
  s^(-a)*localGreenBoundaryFactor z s*localGreenBoundaryFactor y s

theorem localGreenModel_symm (a z y s : ℝ) :
    localGreenModel a z y s=localGreenModel a y z s := by unfold localGreenModel;ring

/-- Two-pole inequality for the actual product boundary factors. Distances
s,t,u are those of z-y,y-w,z-w; dZ,dY,dW are nonnegative distances to
the boundary. No quotient at a zero-valued denominator is used. -/
theorem localGreenModel_three_point_left {a z y w s t u : ℝ}
    (ha : 0≤a) (hz : 0≤z) (hy : 0≤y) (hw : 0≤w)
    (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hst : s≤t) (hu' : u≤s+t) (hy' : y≤z+s) :
    localGreenModel a z y s * localGreenModel a y w t≤
      (8*(2:ℝ)^a)*s^(-a)*localGreenModel a z w u := by
  let A := localGreenBoundaryFactor
  have hU : u≤2*t := by linarith
  have hzS := localGreenBoundaryFactor_nonneg hz hs
  have hyS := localGreenBoundaryFactor_nonneg hy hs
  have hyT := localGreenBoundaryFactor_nonneg hy ht
  have hwT := localGreenBoundaryFactor_nonneg hw ht
  have hzU := localGreenBoundaryFactor_nonneg hz hu
  have hwU := localGreenBoundaryFactor_nonneg hw hu
  have hZ : A z s*A y t≤4*A z u := by
    apply (localGreenBoundaryFactor_bridge hz hy hs ht hy').trans
    unfold A localGreenBoundaryFactor
    rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(4:ℝ))]
    apply le_min
    · exact (min_le_left _ _).trans (by norm_num)
    · apply (min_le_right _ _).trans
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hu).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ ht).2
      nlinarith [mul_le_mul_of_nonneg_left hU hz]
  have hW : A w t≤2*A w u := localGreenBoundaryFactor_scale hw ht hu (by norm_num) hU
  have hPow : t^(-a)≤(2:ℝ)^a*u^(-a) := by
    have h1 : u/2≤t := by linarith
    have hp := Real.rpow_le_rpow_of_nonpos (show 0<u/2 by positivity) h1 (neg_nonpos.mpr ha)
    refine hp.trans_eq ?_
    rw [Real.div_rpow hu.le (by norm_num),Real.rpow_neg (by norm_num : 0≤(2:ℝ)),
      div_inv_eq_mul,mul_comm]
  have hFactors : A z s*A y s*A y t*A w t≤8*A z u*A w u := by
    calc
      _=(A z s*A y t)*A y s*A w t := by ring
      _≤(4*A z u)*1*(2*A w u) :=
        mul_le_mul (mul_le_mul hZ (localGreenBoundaryFactor_le_one _ _) hyS (by positivity))
          hW hwT (by positivity)
      _=_ := by ring
  unfold localGreenModel
  change s^(-a)*A z s*A y s*(t^(-a)*A y t*A w t)≤_
  calc
    _=s^(-a)*t^(-a)*(A z s*A y s*A y t*A w t) := by ring
    _≤s^(-a)*((2:ℝ)^a*u^(-a))*(8*A z u*A w u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hs.le _)) hFactors (by positivity) (by positivity)
    _=_ := by ring

theorem localGreenModel_three_point {a z y w s t u : ℝ}
    (ha : 0≤a) (hz : 0≤z) (hy : 0≤y) (hw : 0≤w)
    (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hu' : u≤s+t) (hyz : y≤z+s) (hyw : y≤w+t) :
    localGreenModel a z y s * localGreenModel a y w t≤
      (8*(2:ℝ)^a)*(s^(-a)+t^(-a))*localGreenModel a z w u := by
  have hg : 0≤localGreenModel a z w u := by
    unfold localGreenModel
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
      (localGreenBoundaryFactor_nonneg hz hu)) (localGreenBoundaryFactor_nonneg hw hu)
  rcases le_total s t with h|h
  · refine (localGreenModel_three_point_left ha hz hy hw hs ht hu h hu' hyz).trans ?_
    gcongr
    exact le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
  · have h' := localGreenModel_three_point_left ha hw hy hz ht hs hu h (by linarith) hyw
    rw [localGreenModel_symm a w y t,localGreenModel_symm a y z s,
      mul_comm (localGreenModel a y w t),localGreenModel_symm a w z u] at h'
    refine h'.trans ?_
    gcongr
    exact le_add_of_nonneg_left (Real.rpow_nonneg hs.le _)

/-- Actual distance-to-boundary model on a Euclidean ball, with both
branches of the exact three-point geometry. -/
theorem localGreenModel_ball_three_point {F : Type*} [NormedAddCommGroup F]
    {a R : ℝ} (ha : 0≤a) (x y z w : F)
    (hy : y∈ball x R) (hz : z∈ball x R) (hw : w∈ball x R)
    (hzy : z≠y) (hyw : y≠w) (hzw : z≠w) :
    localGreenModel a (R-dist z x) (R-dist y x) (dist z y)*
      localGreenModel a (R-dist y x) (R-dist w x) (dist y w)≤
      (8*(2:ℝ)^a)*(dist z y^(-a)+dist y w^(-a))*
        localGreenModel a (R-dist z x) (R-dist w x) (dist z w) := by
  apply localGreenModel_three_point ha
    (sub_nonneg.mpr (mem_ball.mp hz).le) (sub_nonneg.mpr (mem_ball.mp hy).le)
    (sub_nonneg.mpr (mem_ball.mp hw).le) (dist_pos.mpr hzy) (dist_pos.mpr hyw) (dist_pos.mpr hzw)
    (dist_triangle z y w)
  · linarith [dist_triangle z y x]
  · linarith [dist_triangle w y x,dist_comm w y]

end YauGap.Sampling
