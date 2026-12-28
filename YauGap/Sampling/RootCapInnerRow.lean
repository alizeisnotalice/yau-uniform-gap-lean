module

public import YauGap.Sampling.LocalSphereCapComparison
public import YauGap.Sampling.LocalGreenPoisson

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry Metric Set

theorem capInnerRow_rpow_ratio {a s t Q : ℝ}
    (ha : 0≤a) (hs : 0<s) (ht : 0<t) (hQ : 0<Q)
    (h : s≤Q*t) :
    t^(-a)≤Q^a*s^(-a) := by
  have hpow : s^a≤Q^a*t^a := by
    rw [←Real.mul_rpow hQ.le ht.le]
    exact Real.rpow_le_rpow hs.le h ha
  rw [Real.rpow_neg ht.le,Real.rpow_neg hs.le,←one_div,←one_div,mul_one_div]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hs _)).2
  simpa using hpow

theorem capInnerRow_factor_ratio {d s t : ℝ}
    (hd : 0≤d) (hs : 0<s) (ht : 0<t) (h : s≤5*t) :
    localGreenBoundaryFactor d t≤5*localGreenBoundaryFactor d s := by
  unfold localGreenBoundaryFactor
  rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(5:ℝ))]
  apply le_min
  · exact (min_le_left _ _).trans (by norm_num)
  · apply (min_le_right _ _).trans
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ ht hs).2
    nlinarith [mul_le_mul_of_nonneg_left h hd]

theorem capInnerRow_far_model {a R dz dv dw s t : ℝ}
    (ha : 0≤a) (hR : 0<R) (hdz : 3*R/4≤dz)
    (hdv : 0≤dv) (hdw : 0≤dw)
    (hsl : R/4≤s) (hsu : s≤5*R/4)
    (htl : R/4≤t) (htu : t≤5*R/4) :
    localGreenModel a dv dw t≤(10*5^a)*localGreenModel a dz dw s := by
  have hs : 0<s := by linarith
  have ht : 0<t := by linarith
  have hdz0 : 0≤dz := by linarith
  have hr : s≤5*t := by linarith
  have hf : (1/2:ℝ)≤localGreenBoundaryFactor dz s := by
    unfold localGreenBoundaryFactor
    apply le_min (by norm_num)
    exact (le_div_iff₀ hs).2 (by linarith)
  have hw0 := localGreenBoundaryFactor_nonneg hdw hs
  have hv0 := localGreenBoundaryFactor_nonneg hdv ht
  have hwt0 := localGreenBoundaryFactor_nonneg hdw ht
  have hp := capInnerRow_rpow_ratio ha hs ht (by norm_num : 0<(5:ℝ)) hr
  have hfr := capInnerRow_factor_ratio hdw hs ht hr
  unfold localGreenModel
  calc
    _≤(5^a*s^(-a))*1*(5*localGreenBoundaryFactor dw s) :=
      mul_le_mul
        (mul_le_mul hp (localGreenBoundaryFactor_le_one dv t) hv0 (by positivity))
        hfr hwt0 (by positivity)
    _=(10*5^a)*(s^(-a)*(1/2)*localGreenBoundaryFactor dw s) := by ring
    _≤_ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hs.le _)) hw0)
      (by positivity)

theorem capInnerRow_near_model {a R dz dw s : ℝ}
    (ha : 0≤a) (hR : 0<R) (hdz : 3*R/4≤dz) (hdw : R/2≤dw)
    (hs : 0<s) (hsu : s≤3*R/4) :
    (1/2:ℝ)*R^(-a)≤localGreenModel a dz dw s := by
  have hz : 1≤localGreenBoundaryFactor dz s := by
    unfold localGreenBoundaryFactor
    exact le_min le_rfl ((le_div_iff₀ hs).2 (by linarith))
  have hw : (1/2:ℝ)≤localGreenBoundaryFactor dw s := by
    unfold localGreenBoundaryFactor
    exact le_min (by norm_num) ((le_div_iff₀ hs).2 (by linarith))
  have hp : R^(-a)≤s^(-a) :=
    Real.rpow_le_rpow_of_nonpos hs (by linarith) (neg_nonpos.mpr ha)
  unfold localGreenModel
  calc
    _=R^(-a)*1*(1/2) := by ring
    _≤_ := mul_le_mul
      (mul_le_mul hp hz (by norm_num) (Real.rpow_nonneg hs.le _))
      hw (by norm_num) (by positivity)

noncomputable def capInnerRowFarConstant (n : ℕ) : ℝ :=
  let a:=(n:ℝ)-1
  localSphereCapComparisonConstant a*(8*max 1 (a/2))*(10*5^a)/
    ((a/2)*(2:ℝ)^(-(a/2)-1))

noncomputable def capInnerRowNearConstant (n : ℕ) : ℝ :=
  let a:=(n:ℝ)-1
  ((a/2)*(2:ℝ)^(-(a/2)-1))/2

theorem capInnerRowFarConstant_pos (n : ℕ) (hn : 2≤n) :
    0<capInnerRowFarConstant n := by
  have ha : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  unfold capInnerRowFarConstant
  have :=localSphereCapComparisonConstant_pos ha
  positivity

theorem capInnerRowNearConstant_pos (n : ℕ) (hn : 2≤n) :
    0<capInnerRowNearConstant n := by
  have ha : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  unfold capInnerRowNearConstant
  positivity

theorem capInnerRow_far (n : ℕ) (hn : 2≤n) (p z v w : E (n+2))
    (hp : ‖p‖=1) (hz : ‖z‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hzB : z∈ball p (R/4)) (hvB : v∈ball p (R/4)) (hwB : w∈ball p R)
    (hwF : w∉ball p (R/2)) :
    localSphereCapGreen n R p v w≤capInnerRowFarConstant n*localSphereCapGreen n R p z w := by
  let a := (n:ℝ)-1
  let A := localSphereCapComparisonConstant a
  let C₀ := (a/2)*(2:ℝ)^(-(a/2)-1)
  let C₁ := 8*max 1 (a/2)
  let s := dist z w
  let t := dist v w
  let dz := R-dist z p
  let dv := R-dist v p
  let dw := R-dist w p
  have ha : 0<a := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hA : 0<A := localSphereCapComparisonConstant_pos ha
  have hC₀ : 0<C₀ := by dsimp [C₀];positivity
  have hC₁ : 0<C₁ := by dsimp [C₁];positivity
  have hW : R/2≤dist w p := le_of_not_gt (fun h => hwF (mem_ball.mpr h))
  have hZ : dist z p<R/4 := mem_ball.mp hzB
  have hV : dist v p<R/4 := mem_ball.mp hvB
  have hW' : dist w p<R := mem_ball.mp hwB
  have hZB : z∈ball p R := mem_ball.mpr (by linarith)
  have hVB : v∈ball p R := mem_ball.mpr (by linarith)
  have hsl : R/4≤s := by dsimp [s];linarith [dist_triangle w z p,dist_comm w z]
  have hsu : s≤5*R/4 := by dsimp [s];linarith [dist_triangle z p w,dist_comm p w]
  have htl : R/4≤t := by dsimp [t];linarith [dist_triangle w v p,dist_comm w v]
  have htu : t≤5*R/4 := by dsimp [t];linarith [dist_triangle v p w,dist_comm p w]
  have hZW : z≠w := dist_pos.mp (show 0<s by linarith)
  have hVW : v≠w := dist_pos.mp (show 0<t by linarith)
  have hModel := capInnerRow_far_model (a:=a) (R:=R) (dz:=dz) (dv:=dv) (dw:=dw)
    ha.le hR (by dsimp [dz];linarith) (by dsimp [dv];linarith) (by dsimp [dw];linarith)
    hsl hsu htl htu
  have hSphV := (localSphereCapGreen_comparison n hn p v w hp hv hw hR hR1 hVB hwB hVW).2
  have hSphZ := (localSphereCapGreen_comparison n hn p z w hp hz hw hR hR1 hZB hwB hZW).1
  have hFlatV := (localReflectedGreen_comparison ha p v w hVB hwB hVW).2
  have hFlatZ := (localReflectedGreen_comparison ha p z w hZB hwB hZW).1
  have hK : 0≤capInnerRowFarConstant n := (capInnerRowFarConstant_pos n hn).le
  change localSphereCapGreen n R p v w≤capInnerRowFarConstant n*localSphereCapGreen n R p z w
  calc
    _≤A*localReflectedGreen a R p v w := hSphV
    _≤A*(C₁*localGreenModel a dv dw t) := mul_le_mul_of_nonneg_left hFlatV hA.le
    _≤A*(C₁*((10*5^a)*localGreenModel a dz dw s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hModel hC₁.le) hA.le
    _=capInnerRowFarConstant n*(C₀*localGreenModel a dz dw s) := by
      unfold capInnerRowFarConstant
      change _=(A*C₁*(10*5^a)/C₀)*(C₀*localGreenModel a dz dw s)
      field_simp [hC₀.ne']
      <;> ring
    _≤capInnerRowFarConstant n*localReflectedGreen a R p z w := mul_le_mul_of_nonneg_left hFlatZ hK
    _≤_ := mul_le_mul_of_nonneg_left hSphZ hK

theorem capInnerRow_near (n : ℕ) (hn : 2≤n) (p z w : E (n+2))
    (hp : ‖p‖=1) (hz : ‖z‖=1) (hw : ‖w‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hzB : z∈ball p (R/4)) (hwB : w∈ball p (R/2)) (hzw : z≠w) :
    capInnerRowNearConstant n*R^(-((n:ℝ)-1))≤localSphereCapGreen n R p z w := by
  let a := (n:ℝ)-1
  let C₀ := (a/2)*(2:ℝ)^(-(a/2)-1)
  let s := dist z w
  let dz := R-dist z p
  let dw := R-dist w p
  have ha : 0<a := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hC₀ : 0<C₀ := by dsimp [C₀];positivity
  have hZ : dist z p<R/4 := mem_ball.mp hzB
  have hW : dist w p<R/2 := mem_ball.mp hwB
  have hZB : z∈ball p R := mem_ball.mpr (by linarith)
  have hWB : w∈ball p R := mem_ball.mpr (by linarith)
  have hs : 0<s := dist_pos.mpr hzw
  have hsu : s≤3*R/4 := by dsimp [s];linarith [dist_triangle z p w,dist_comm p w]
  have hModel := capInnerRow_near_model ha.le hR (dz:=dz) (dw:=dw)
    (by dsimp [dz];linarith) (by dsimp [dw];linarith) hs hsu
  have hFlat := (localReflectedGreen_comparison ha p z w hZB hWB hzw).1
  have hSph := (localSphereCapGreen_comparison n hn p z w hp hz hw hR hR1 hZB hWB hzw).1
  calc
    _=C₀*((1/2)*R^(-a)) := by unfold capInnerRowNearConstant;change C₀/2*R^(-a)=_;ring
    _≤C₀*localGreenModel a dz dw s := mul_le_mul_of_nonneg_left hModel hC₀.le
    _≤localReflectedGreen a R p z w := hFlat
    _≤_ := hSph

theorem capInnerRow_poisson {F : Type*} [NormedAddCommGroup F]
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (p z v ξ : F)
    (hzB : z∈ball p (R/4)) (hvB : v∈ball p (R/4)) (hξ : ξ∈sphere p R) :
    localReflectedPoisson a R p v ξ≤(2*2^(a+2))*localReflectedPoisson a R p z ξ := by
  have hz := mem_ball.mp hzB
  have hv := mem_ball.mp hvB
  have hξ' := mem_sphere.mp hξ
  let s:=dist z ξ
  let t:=dist v ξ
  have hs : 0<s := by dsimp [s];linarith [dist_triangle ξ z p,dist_comm ξ z]
  have ht : 0<t := by dsimp [t];linarith [dist_triangle ξ v p,dist_comm ξ v]
  have hst : s≤2*t := by dsimp [s,t];linarith [dist_triangle z p ξ,dist_triangle ξ v p,dist_comm p ξ,dist_comm ξ v]
  have hznum : R^2/2≤R^2-dist z p^2 := by
    nlinarith [pow_le_pow_left₀ (dist_nonneg (x:=z) (y:=p)) hz.le 2]
  have hvnum : R^2-dist v p^2≤R^2 := by nlinarith [sq_nonneg (dist v p)]
  have hq := capInnerRow_rpow_ratio (a:=a+2) (by linarith) hs ht (by norm_num : 0<(2:ℝ)) hst
  unfold localReflectedPoisson
  change (R^2-dist v p^2)/t^(a+2)≤(2*2^(a+2))*((R^2-dist z p^2)/s^(a+2))
  rw [div_eq_mul_inv,div_eq_mul_inv,←Real.rpow_neg ht.le,←Real.rpow_neg hs.le]
  calc
    _≤R^2*t^(-(a+2)) := mul_le_mul_of_nonneg_right hvnum (Real.rpow_nonneg ht.le _)
    _≤R^2*(2^(a+2)*s^(-(a+2))) := mul_le_mul_of_nonneg_left hq (sq_nonneg R)
    _= (2*2^(a+2))*((R^2/2)*s^(-(a+2))) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hznum (Real.rpow_nonneg hs.le _)) (by positivity)
end YauGap.Sampling
