module

public import YauGap.Sampling.LocalGreenDerivativeModulus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Literal primary conformal chord kernel and its exact derivative -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace YauGap.Sampling

open YauGap.Geometry InnerProductSpace

variable {n : ℕ}

def localChordValue (n : ℕ) (x y : E (n+2)) : ℝ :=
  (dist x y)^(1-(n:ℝ))

def localChordAmbientGradient (n : ℕ) (x y : E (n+2)) : E (n+2) :=
  (((n:ℝ)-1)*(dist x y)^(-(n:ℝ)-1)) • (y-x)

def localChordTangentGradient (n : ℕ) (x y : E (n+2)) : E (n+2) :=
  roundProjection x (localChordAmbientGradient n x y)

theorem localChordValue_measurable (x : E (n+2)) : Measurable (localChordValue n x) := by
  by_cases hn : n=0
  · subst n
    have he : localChordValue 0 x=(fun y=>dist x y) := by funext y; simp [localChordValue]
    rw [he]
    exact measurable_const.dist measurable_id
  · have he : localChordValue n x=(fun y=>(dist x y^(n-1))⁻¹) := by
      funext y
      unfold localChordValue
      rw [show 1-(n:ℝ)=-((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤n)];norm_num,
        Real.rpow_neg dist_nonneg,Real.rpow_natCast]
    rw [he]
    exact ((measurable_const.dist measurable_id).pow_const _).inv

theorem localChordValue_hasFDerivAt (n : ℕ) {x y : E (n+2)} (hr : 0<dist x y) :
    HasFDerivAt (fun z=>localChordValue n z y) (innerSL ℝ (localChordAmbientGradient n x y)) x := by
  let a : ℝ := (1-(n:ℝ))/2
  have he (z : E (n+2)) : (‖z-y‖^2)^a=localChordValue n z y := by
    rw [localChordValue,dist_eq_norm,←Real.rpow_natCast _ 2,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [a]
    push_cast
    ring
  have h := (hasStrictFDerivAt_norm_sq (x-y)).hasFDerivAt.comp x
    (differentiableAt_id.hasFDerivAt.sub_const y)
  change HasFDerivAt (fun z:E (n+2)=>‖z-y‖^2)
    ((2 • innerSL ℝ (x-y)).comp (fderiv ℝ id x)) x at h
  rw [fderiv_id,ContinuousLinearMap.comp_id] at h
  have hD := h.rpow_const (p:=a) (Or.inl (pow_ne_zero _ (by rw [←dist_eq_norm];exact hr.ne')))
  simp_rw [he] at hD
  have heD : (a*(‖x-y‖^2)^(a-1)) • (2 • innerSL ℝ (x-y)) =
      innerSL ℝ (localChordAmbientGradient n x y) := by
    rw [localChordAmbientGradient,map_smul,←dist_eq_norm,←Real.rpow_natCast (dist x y) 2,
      ←Real.rpow_mul hr.le]
    have ha : ((2:ℕ):ℝ)*(a-1)=-(n:ℝ)-1:=by dsimp [a];push_cast;ring
    rw [ha]
    ext w
    simp [FunLike.coe_smul,Pi.smul_apply,innerSL_apply_apply,two_smul,smul_eq_mul,inner_sub_left]
    dsimp [a]
    ring
  rw [heD] at hD
  exact hD

theorem localChordAmbientGradient_norm (n : ℕ) (hn : 1≤n) {x y : E (n+2)} (hr : 0<dist x y) :
    ‖localChordAmbientGradient n x y‖=((n:ℝ)-1)*(dist x y)^(-(n:ℝ)) := by
  unfold localChordAmbientGradient
  have hn' : 0≤(n:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast hn)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←dist_eq_norm,dist_comm y x]
  calc
    _=((n:ℝ)-1)*((dist x y)^(-(n:ℝ)-1)*(dist x y)^(1:ℝ)):=by rw [Real.rpow_one];ring
    _=_:=by rw [←Real.rpow_add hr];congr 2;ring

theorem localChordAmbientGradient_measurable (x:E (n+2)) : Measurable (localChordAmbientGradient n x) := by
  unfold localChordAmbientGradient
  have hm : Measurable (fun y:E (n+2)=>dist x y^(-(n:ℝ)-1)) := by
    have he : (fun y:E (n+2)=>dist x y^(-(n:ℝ)-1))=(fun y=>(dist x y^(n+1))⁻¹) := by
      funext y
      rw [show -(n:ℝ)-1=-((n+1:ℕ):ℝ) by push_cast;ring,Real.rpow_neg dist_nonneg,Real.rpow_natCast]
    rw [he]
    exact ((measurable_const.dist measurable_id).pow_const _).inv
  exact (measurable_const.mul hm).smul (measurable_id.sub measurable_const)

theorem localChordTangentGradient_measurable (x:E (n+2)) : Measurable (localChordTangentGradient n x) := by
  unfold localChordTangentGradient roundProjection
  have hm : Measurable (fun y=>⟪localChordAmbientGradient n x y,x⟫_ℝ) :=
    (localChordAmbientGradient_measurable x).inner (𝕜:=ℝ) measurable_const
  exact (localChordAmbientGradient_measurable x).sub (hm.smul measurable_const)

theorem localChordTangent_explicit (n : ℕ) {x y : E (n+2)}
    (hx : ‖x‖=1) (hy : ‖y‖=1) :
    localChordTangentGradient n x y =
      (((n:ℝ)-1)*(dist x y)^(-(n:ℝ)-1)) • ((y-x)+(dist x y^2/2) • x) := by
  unfold localChordTangentGradient localChordAmbientGradient roundProjection
  rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hx,one_pow,
    localGreen_inner_chord hx hy]
  have he : (1-dist x y^2/2)-1=-(dist x y^2/2):=by ring
  rw [he]
  module

/-- Exact curvature correction from ambient chord gradient to its
tangent projection. Only the unit sphere identity is used. -/
theorem localChordTangent_remainder (n : ℕ) (hn : 1≤n) {x y : E (n+2)}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hr : 0<dist x y) :
    ‖localChordTangentGradient n x y-localChordAmbientGradient n x y‖=
      (((n:ℝ)-1)/2)*(dist x y)^(-((n:ℝ)-1)) := by
  rw [localChordTangent_explicit n hx hy,localChordAmbientGradient,smul_add,add_sub_cancel_left,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hx,mul_one]
  have hn' : 0≤(n:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast hn)
  rw [abs_of_nonneg (by positivity : 0≤((n:ℝ)-1)*dist x y^(-(n:ℝ)-1)),
    abs_of_nonneg (by positivity : 0≤dist x y^2/2),←Real.rpow_natCast (dist x y) 2]
  calc
    _=(((n:ℝ)-1)/2)*(dist x y^(-(n:ℝ)-1)*dist x y^(2:ℝ)):=by ring
    _=_:=by rw [←Real.rpow_add hr];congr 2;ring

end YauGap.Sampling
