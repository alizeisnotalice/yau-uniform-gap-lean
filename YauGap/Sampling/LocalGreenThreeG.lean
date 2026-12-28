module

public import YauGap.Sampling.LocalGreenFormula
public import YauGap.Sampling.LocalRieszPower
public import YauGap.Sampling.LocalKernelYoung

@[expose] public section

namespace YauGap.Sampling

open Metric Set MeasureTheory
open scoped ENNReal

/-- The actual squared-distance reflected-pole difference. -/
theorem localReflectedGreen_eq_difference {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (c z y : E) (hz : z∈ball c R) (hy : y∈ball c R) (hzy : z≠y) :
    localReflectedGreen a R c z y=
      dist z y^(-a)-(dist z y^2+
        (R^2-dist z c^2)*(R^2-dist y c^2)/R^2)^(-a/2) := by
  let s := dist z y
  let b := (R^2-dist z c^2)*(R^2-dist y c^2)/R^2
  have hs : 0<s := dist_pos.mpr hzy
  have hR : 0<R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hB : 0≤b := div_nonneg (mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hz).le 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2))) (sq_nonneg _)
  have he : s^2+b = s^2*(1+b/s^2) := by field_simp [hs.ne'] <;> ring
  change s^(-a)*(1-(1+b/s^2)^(-(a/2)))=s^(-a)-(s^2+b)^(-a/2)
  rw [show -(a/2)=-a/2 by ring]
  rw [he,Real.mul_rpow (sq_nonneg s) (by positivity),←Real.rpow_natCast,
    ←Real.rpow_mul hs.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(-a/2)=-a by ring]
  ring

noncomputable def localThreeGConstant (a : ℝ) : ℝ :=
  (8*max 1 (a/2))^2*(8*(2:ℝ)^a)/((a/2)*(2:ℝ)^(-(a/2)-1))

theorem localThreeGConstant_pos {a : ℝ} (ha : 0<a) : 0<localThreeGConstant a := by
  unfold localThreeGConstant
  have : 0< max 1 (a/2) := zero_lt_one.trans_le (le_max_left _ _)
  positivity

theorem localReflectedGreen_nonneg {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (ha : 0<a) (c z y : E) (hz : z∈ball c R) (hy : y∈ball c R) (hzy : z≠y) :
    0≤localReflectedGreen a R c z y := by
  have h := (localReflectedGreen_comparison ha c z y hz hy hzy).1
  refine le_trans ?_ h
  unfold localGreenModel
  exact mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg dist_nonneg _)
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hz).le) (dist_pos.mpr hzy)))
    (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hy).le) (dist_pos.mpr hzy)))

/-- The literal three-Green estimate for the Euclidean reflected-pole
kernel. Its analytic identification as a Dirichlet inverse is separate. -/
theorem localReflectedGreen_threeG {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (ha : 0<a) (c z y w : E) (hz : z∈ball c R)
    (hy : y∈ball c R) (hw : w∈ball c R) (hzy : z≠y) (hyw : y≠w) (hzw : z≠w) :
    localReflectedGreen a R c z y*localReflectedGreen a R c y w≤
      localThreeGConstant a*(dist z y^(-a)+dist y w^(-a))*localReflectedGreen a R c z w := by
  let C₀ := (a/2)*(2:ℝ)^(-(a/2)-1)
  let C₁ := 8*max 1 (a/2)
  let C₂ := 8*(2:ℝ)^a
  let s := dist z y
  let t := dist y w
  let u := dist z w
  let A := localGreenModel a (R-dist z c) (R-dist y c) s
  let B := localGreenModel a (R-dist y c) (R-dist w c) t
  let D := localGreenModel a (R-dist z c) (R-dist w c) u
  have h0 : 0<C₀ := by dsimp [C₀];positivity
  have h1 : 0≤C₁ := by dsimp [C₁];positivity
  have h2 : 0≤C₂ := by dsimp [C₂];positivity
  have hB : 0≤B := by
    dsimp [B,localGreenModel]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg dist_nonneg _)
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hy).le) (dist_pos.mpr hyw)))
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hw).le) (dist_pos.mpr hyw))
  have hA : 0≤A := by
    dsimp [A,localGreenModel]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg dist_nonneg _)
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hz).le) (dist_pos.mpr hzy)))
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hy).le) (dist_pos.mpr hzy))
  have hG0 := localReflectedGreen_nonneg ha c y w hy hw hyw
  have hG1 : localReflectedGreen a R c z y≤C₁*A :=
    (localReflectedGreen_comparison ha c z y hz hy hzy).2
  have hG2 : localReflectedGreen a R c y w≤C₁*B :=
    (localReflectedGreen_comparison ha c y w hy hw hyw).2
  have hG3 : C₀*D≤localReflectedGreen a R c z w :=
    (localReflectedGreen_comparison ha c z w hz hw hzw).1
  have hGeom : A*B≤C₂*(s^(-a)+t^(-a))*D :=
    localGreenModel_ball_three_point ha.le c y z w hy hz hw hzy hyw hzw
  have hD : D≤localReflectedGreen a R c z w/C₀ :=
    (le_div_iff₀ h0).2 (by simpa [mul_comm] using hG3)
  calc
    _≤(C₁*A)*(C₁*B) := mul_le_mul hG1 hG2 hG0
      (mul_nonneg h1 hA)
    _=C₁^2*(A*B) := by ring
    _≤C₁^2*(C₂*(s^(-a)+t^(-a))*D) := mul_le_mul_of_nonneg_left hGeom (sq_nonneg _)
    _≤C₁^2*(C₂*(s^(-a)+t^(-a))*(localReflectedGreen a R c z w/C₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD
        (mul_nonneg h2 (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))))
        (sq_nonneg _)
    _=_ := by
      change _=(C₁^2*C₂/C₀)*(s^(-a)+t^(-a))*localReflectedGreen a R c z w
      ring

end YauGap.Sampling
