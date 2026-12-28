module

public import YauGap.Sampling.LocalGreenThreeG

@[expose] public section

namespace YauGap.Sampling

open Metric Set

noncomputable def localPoissonModel (a d s : ℝ) : ℝ := d/s^(a+2)

theorem localPoissonModel_nonneg {a d s : ℝ} (hd : 0≤d) (hs : 0<s) :
    0≤localPoissonModel a d s := div_nonneg hd (Real.rpow_nonneg hs.le _)

theorem localGreenPoisson_near_boundary {a z y s t u : ℝ}
    (ha : 0≤a) (hz : 0≤z) (hy : 0≤y)
    (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hst : s≤t) (hu' : u≤s+t) (hyz : y≤z+s) :
    localGreenModel a z y s * localPoissonModel a y t≤
      (2:ℝ)^(a+3)*s^(-a)*localPoissonModel a z u := by
  let A := localGreenBoundaryFactor
  have hA : A z s*y≤2*z := by
    unfold A localGreenBoundaryFactor
    by_cases h : s≤z
    · rw [min_eq_left ((le_div_iff₀ hs).2 (by linarith))]
      linarith
    · rw [min_eq_right ((div_le_iff₀ hs).2 (by linarith))]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hs).2
      nlinarith [mul_le_mul_of_nonneg_left hyz hz,
        mul_le_mul_of_nonneg_left (le_of_not_ge h) hz]
  have hAu : A z s*A y s*y≤2*z := by
    calc
      _=(A z s*y)*A y s := by ring
      _≤(2*z)*1 := mul_le_mul hA (localGreenBoundaryFactor_le_one _ _)
        (localGreenBoundaryFactor_nonneg hy hs) (by positivity)
      _=_ := by ring
  have hPow : u^(a+2)≤(2:ℝ)^(a+2)*t^(a+2) := by
    rw [←Real.mul_rpow (by norm_num : 0≤(2:ℝ)) ht.le]
    exact Real.rpow_le_rpow hu.le (by linarith) (by linarith)
  unfold localGreenModel localPoissonModel
  change s^(-a)*A z s*A y s*(y/t^(a+2))≤_
  calc
    _=s^(-a)*(A z s*A y s*y)/t^(a+2) := by ring
    _≤s^(-a)*(2*z)/t^(a+2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAu (Real.rpow_nonneg hs.le _))
        (Real.rpow_nonneg ht.le _)
    _≤s^(-a)*(2*z)*(2:ℝ)^(a+2)/u^(a+2) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).2
      calc
        _≤s^(-a)*(2*z)*((2:ℝ)^(a+2)*t^(a+2)) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
        _=_ := by ring
    _=_ := by
      have hE : (2:ℝ)^(a+3)=2*(2:ℝ)^(a+2) := by
        rw [show a+3=1+(a+2) by ring,Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_one]
      rw [hE]
      ring

theorem localGreenPoisson_near_pole {a z y s t u : ℝ} (ha : 0≤a) (hz : 0≤z)
    (hy : 0≤y) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hts : t≤s) (hu' : u≤s+t) (hyt : y≤t) :
    localGreenModel a z y s * localPoissonModel a y t≤
      (2:ℝ)^(a+2)*t^(-a)*localPoissonModel a z u := by
  let A:=localGreenBoundaryFactor
  have hA : A z s*A y s*y≤z*t^2/s^2 := by
    calc
      _≤(z/s)*(y/s)*y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (localGreenBoundaryFactor_nonneg hy hs) (div_nonneg hz hs.le)) hy
      _=z*y^2/s^2 := by ring
      _≤_ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyt 2) hz) (sq_nonneg s)
  have hPow : u^(a+2)≤(2:ℝ)^(a+2)*s^(a+2) := by
    rw [←Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hs.le]
    exact Real.rpow_le_rpow hu.le (by linarith) (by linarith)
  have heS : s^(-a)/s^2=1/s^(a+2) := by
    rw [←Real.rpow_natCast,div_eq_mul_inv,←Real.rpow_neg hs.le,←Real.rpow_add hs,
      one_div,←Real.rpow_neg hs.le]
    congr 1;push_cast;ring
  have heT : t^2/t^(a+2)=t^(-a) := by
    rw [←Real.rpow_natCast,←Real.rpow_sub ht]
    congr 1;push_cast;ring
  unfold localGreenModel localPoissonModel
  change s^(-a)*A z s*A y s*(y/t^(a+2))≤_
  calc
    _=s^(-a)*(A z s*A y s*y)/t^(a+2) := by ring
    _≤s^(-a)*(z*t^2/s^2)/t^(a+2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hs.le _))
        (Real.rpow_nonneg ht.le _)
    _=z*(s^(-a)/s^2)*(t^2/t^(a+2)) := by ring
    _=z*(1/s^(a+2))*t^(-a) := by rw [heS,heT]
    _=(z*t^(-a))/s^(a+2) := by ring
    _≤(2:ℝ)^(a+2)*t^(-a)*(z/u^(a+2)) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hs _)).2
      calc
        _≤z*t^(-a)*((2:ℝ)^(a+2)*s^(a+2)) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
        _=_ := by ring

theorem localGreenPoisson_model_three_point {a z y s t u : ℝ}
    (ha : 0≤a) (hz : 0≤z) (hy : 0≤y) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (hu' : u≤s+t) (hyz : y≤z+s) (hyt : y≤t) :
    localGreenModel a z y s * localPoissonModel a y t≤
      (2:ℝ)^(a+3)*(s^(-a)+t^(-a))*localPoissonModel a z u := by
  have hP := localPoissonModel_nonneg (a:=a) hz hu
  rcases le_total s t with h|h
  · refine (localGreenPoisson_near_boundary ha hz hy hs ht hu h hu' hyz).trans ?_
    gcongr
    exact le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
  · refine (localGreenPoisson_near_pole ha hz hy hs ht hu h hu' hyt).trans ?_
    exact mul_le_mul (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (le_add_of_nonneg_left (Real.rpow_nonneg hs.le _)) (Real.rpow_nonneg ht.le _) (by positivity)) le_rfl hP (by positivity)

/-- Literal Euclidean-ball boundary Poisson formula (without the positive
normalization constant). -/
noncomputable def localReflectedPoisson {E : Type*} [NormedAddCommGroup E]
    (a R : ℝ) (c z ξ : E) : ℝ := (R^2-dist z c^2)/dist z ξ^(a+2)

theorem localReflectedPoisson_compare {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (c z ξ : E) (hz : z∈ball c R) (hξ : ξ∈sphere c R) :
    R*localPoissonModel a (R-dist z c) (dist z ξ)≤localReflectedPoisson a R c z ξ ∧
      localReflectedPoisson a R c z ξ≤2*R*localPoissonModel a (R-dist z c) (dist z ξ) := by
  have hR : 0<R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hdist : dist z c≤R := (mem_ball.mp hz).le
  have hU : 0≤R-dist z c := sub_nonneg.mpr hdist
  have hD : 0≤dist z ξ^(a+2) := Real.rpow_nonneg dist_nonneg _
  unfold localPoissonModel localReflectedPoisson
  rw [←mul_div_assoc,←mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hU (dist_nonneg (x:=z) (y:=c))]) hD,
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (R-dist z c)]) hD⟩

/-- Actual Green–Poisson analogue of the three-Green estimate, all
interior pairs and every actual boundary point. -/
theorem localReflectedGreen_Poisson_threeG {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (ha : 0<a) (c z y ξ : E) (hz : z∈ball c R)
    (hy : y∈ball c R) (hξ : ξ∈sphere c R) (hzy : z≠y) :
    localReflectedGreen a R c z y*localReflectedPoisson a R c y ξ≤
      (16*max 1 (a/2)*(2:ℝ)^(a+3))*(dist z y^(-a)+dist y ξ^(-a))*
        localReflectedPoisson a R c z ξ := by
  have hR : 0<R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hξ' := mem_sphere.mp hξ
  have hYξ : 0<dist y ξ := by
    apply dist_pos.mpr
    intro h
    exact (mem_ball.mp hy).ne (h ▸ hξ')
  have hZξ : 0<dist z ξ := by
    apply dist_pos.mpr
    intro h
    exact (mem_ball.mp hz).ne (h ▸ hξ')
  let C₁ := 8*max 1 (a/2)
  let C₂ := (2:ℝ)^(a+3)
  let s := dist z y
  let t := dist y ξ
  let u := dist z ξ
  let G := localGreenModel a (R-dist z c) (R-dist y c) s
  let P := localPoissonModel a (R-dist y c) t
  let Q := localPoissonModel a (R-dist z c) u
  have hG : 0≤G := by
    dsimp [G,localGreenModel]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg dist_nonneg _)
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hz).le) (dist_pos.mpr hzy)))
      (localGreenBoundaryFactor_nonneg (sub_nonneg.mpr (mem_ball.mp hy).le) (dist_pos.mpr hzy))
  have hP : 0≤P := localPoissonModel_nonneg (sub_nonneg.mpr (mem_ball.mp hy).le) hYξ
  have hC₁ : 0≤C₁ := by dsimp [C₁];positivity
  have hC₂ : 0≤C₂ := by dsimp [C₂];positivity
  have hG₁ : localReflectedGreen a R c z y≤C₁*G :=
    (localReflectedGreen_comparison ha c z y hz hy hzy).2
  have hP₁ : localReflectedPoisson a R c y ξ≤2*R*P :=
    (localReflectedPoisson_compare (a:=a) c y ξ hy hξ).2
  have hP₀ : 0≤localReflectedPoisson a R c y ξ :=
    (mul_nonneg hR.le hP).trans (localReflectedPoisson_compare (a:=a) c y ξ hy hξ).1
  have hQ : R*Q≤localReflectedPoisson a R c z ξ :=
    (localReflectedPoisson_compare (a:=a) c z ξ hz hξ).1
  have hModel : G*P≤C₂*(s^(-a)+t^(-a))*Q := by
    apply localGreenPoisson_model_three_point ha.le
      (sub_nonneg.mpr (mem_ball.mp hz).le) (sub_nonneg.mpr (mem_ball.mp hy).le)
      (dist_pos.mpr hzy) hYξ hZξ (dist_triangle z y ξ)
    · linarith [dist_triangle z y c]
    · linarith [dist_triangle ξ y c,dist_comm ξ y]
  calc
    _≤(C₁*G)*(2*R*P) := mul_le_mul hG₁ hP₁ hP₀ (mul_nonneg hC₁ hG)
    _=(2*C₁*R)*(G*P) := by ring
    _≤(2*C₁*R)*(C₂*(s^(-a)+t^(-a))*Q) :=
      mul_le_mul_of_nonneg_left hModel (by positivity)
    _=(2*C₁*C₂)*(s^(-a)+t^(-a))*(R*Q) := by ring
    _≤(2*C₁*C₂)*(s^(-a)+t^(-a))*localReflectedPoisson a R c z ξ :=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg (by positivity)
        (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))
    _=_ := by change _=_;dsimp [C₁,C₂,s,t];ring

end YauGap.Sampling
