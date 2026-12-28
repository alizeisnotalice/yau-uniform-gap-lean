module

public import YauGap.Sampling.LocalGreenThreePoint

@[expose] public section

namespace YauGap.Sampling

open Metric Set

noncomputable def localGreenPowerFactor (β u : ℝ) : ℝ := 1-(1+u)^(-β)

/-- The actual reflected-pole difference is comparable to the truncated
boundary-distance product, uniformly for all positive arguments. -/
theorem localGreenPowerFactor_bounds {β u : ℝ} (hβ : 0<β) (hu : 0≤u) :
    β*(2:ℝ)^(-β-1)*min 1 u≤localGreenPowerFactor β u ∧
      localGreenPowerFactor β u≤max 1 β * min 1 u := by
  let f : ℝ→ℝ := localGreenPowerFactor β
  have hF (t : ℝ) (ht : 0≤t) :
      HasDerivAt f (β*(1+t)^(-β-1)) t := by
    have hr := (Real.hasDerivAt_rpow_const (x:=1+t) (p:=-β) (Or.inl (by positivity))).comp t
      ((hasDerivAt_id t).const_add 1)
    have hd := hr.const_sub 1
    convert hd using 1
    · funext x
      rfl
    · ring
  have hF0 : f 0=0 := by simp [f,localGreenPowerFactor]
  have hsmall (v : ℝ) (hv : 0≤v) (hv1 : v≤1) :
      β*(2:ℝ)^(-β-1)*v≤f v ∧ f v≤β*v := by
    rcases hv.eq_or_lt with h|h
    · rw [←h,hF0,mul_zero,mul_zero];simp
    · have hcont : ContinuousOn f (Icc 0 v) := fun t ht=>
        (hF t ht.1).continuousAt.continuousWithinAt
      obtain ⟨t,ht,hS⟩ := exists_hasDerivAt_eq_slope f
        (fun t=>β*(1+t)^(-β-1)) h hcont
        (fun t ht=>hF t ht.1.le)
      rw [hF0,sub_zero,sub_zero,eq_div_iff h.ne'] at hS
      have hbase : 0<1+t := by linarith [ht.1]
      have hlo := Real.rpow_le_rpow_of_nonpos hbase (show 1+t≤2 by linarith [ht.2])
        (show -β-1≤0 by linarith)
      have hup := Real.rpow_le_one_of_one_le_of_nonpos (show 1≤1+t by linarith [ht.1])
        (show -β-1≤0 by linarith)
      rw [←hS]
      exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hβ.le) h.le,
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hup hβ.le) h.le⟩
  by_cases h : u≤1
  · rw [min_eq_right h]
    exact ⟨(hsmall u hu h).1,(hsmall u hu h).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)⟩
  · have h1 : 1≤u := le_of_not_ge h
    rw [min_eq_left h1,mul_one,mul_one]
    constructor
    · have hSmall : β*2^(-β-1)≤f 1 := by simpa using (hsmall 1 (by norm_num) le_rfl).1
      refine hSmall.trans ?_
      unfold f localGreenPowerFactor
      have hp := Real.rpow_le_rpow_of_nonpos (show 0<(1:ℝ)+1 by norm_num)
        (show 1+1≤1+u by linarith) (neg_nonpos.mpr hβ.le)
      linarith
    · refine (show localGreenPowerFactor β u≤1 by
        unfold localGreenPowerFactor
        linarith [Real.rpow_nonneg (show 0≤1+u by positivity) (-β)]).trans (le_max_left _ _)

/-- Comparison of the two distance factors with their truncated product.
The Lipschitz property of boundary distance is essential in the
two unbalanced cases. -/
theorem localGreenBoundary_product {z y s : ℝ}
    (hz : 0≤z) (hy : 0≤y) (hs : 0<s)
    (hzy : z≤y+s) (hyz : y≤z+s) :
    localGreenBoundaryFactor z s*localGreenBoundaryFactor y s≤min 1 (z*y/s^2) ∧
      min 1 (z*y/s^2)≤2*localGreenBoundaryFactor z s*localGreenBoundaryFactor y s := by
  unfold localGreenBoundaryFactor
  have hz' : 0≤z/s := div_nonneg hz hs.le
  have hy' : 0≤y/s := div_nonneg hy hs.le
  have he : z*y/s^2=(z/s)*(y/s) := by field_simp [hs.ne'] <;> ring
  rw [he]
  constructor
  · apply le_min
    · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min zero_le_one hy') zero_le_one).trans_eq (by ring)
    · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one hy') hz'
  · rcases le_total z s with hZ|hZ <;> rcases le_total y s with hY|hY
    · rw [min_eq_right ((div_le_iff₀ hs).2 (by simpa using hZ)),
        min_eq_right ((div_le_iff₀ hs).2 (by simpa using hY))]
      exact (min_le_right _ _).trans (by nlinarith [mul_nonneg hz' hy'])
    · rw [min_eq_right ((div_le_iff₀ hs).2 (by simpa using hZ)),
        min_eq_left ((le_div_iff₀ hs).2 (by simpa using hY))]
      apply (min_le_right _ _).trans
      rw [mul_one]
      have hY2 : y/s≤2 := (div_le_iff₀ hs).2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hY2 hz']
    · rw [min_eq_left ((le_div_iff₀ hs).2 (by simpa using hZ)),
        min_eq_right ((div_le_iff₀ hs).2 (by simpa using hY))]
      apply (min_le_right _ _).trans
      rw [mul_one]
      have hZ2 : z/s≤2 := (div_le_iff₀ hs).2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hZ2 hy']
    · rw [min_eq_left ((le_div_iff₀ hs).2 (by simpa using hZ)),
        min_eq_left ((le_div_iff₀ hs).2 (by simpa using hY))]
      exact (min_le_left _ _).trans (by norm_num)

/-- The actual reflected-pole Green difference in a ball, in the
normalization omitting the positive fundamental-solution constant. -/
noncomputable def localReflectedGreen {E : Type*} [NormedAddCommGroup E]
    (a R : ℝ) (c z y : E) : ℝ :=
    let s := dist z y
    let b := (R^2-(dist z c)^2)*(R^2-(dist y c)^2)/R^2
    s^(-a)*(localGreenPowerFactor (a/2) (b/s^2))

theorem localReflectedGreen_symmetric {E : Type*} [NormedAddCommGroup E]
    (a R : ℝ) (c z y : E) : localReflectedGreen a R c z y=localReflectedGreen a R c y z := by
  unfold localReflectedGreen
  rw [dist_comm z y,mul_comm (R^2-dist z c^2)]

theorem localReflectedGreen_comparison {E : Type*} [NormedAddCommGroup E]
    {a R : ℝ} (ha : 0<a) (c z y : E) (hz : z∈ball c R) (hy : y∈ball c R) (hzy : z≠y) :
    let dZ := R-dist z c
    let dY := R-dist y c
    let s := dist z y
    let C₀ := (a/2)*(2:ℝ)^(-(a/2)-1)
    let C₁ := 8*max 1 (a/2)
    C₀*localGreenModel a dZ dY s≤localReflectedGreen a R c z y ∧
      localReflectedGreen a R c z y≤C₁*localGreenModel a dZ dY s := by
  let dZ := R-dist z c
  let dY := R-dist y c
  let s := dist z y
  let b := (R^2-(dist z c)^2)*(R^2-(dist y c)^2)/R^2
  have hR : 0<R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hs : 0<s := dist_pos.mpr hzy
  have hdZ : 0≤dZ := sub_nonneg.mpr (mem_ball.mp hz).le
  have hdY : 0≤dY := sub_nonneg.mpr (mem_ball.mp hy).le
  have hB : dZ*dY≤b ∧ b≤4*(dZ*dY) := by
    have h1 : R≤R+dist z c := by linarith [dist_nonneg (x:=z) (y:=c)]
    have h2 : R≤R+dist y c := by linarith [dist_nonneg (x:=y) (y:=c)]
    have h3 : R+dist z c≤2*R := by linarith [mem_ball.mp hz]
    have h4 : R+dist y c≤2*R := by linarith [mem_ball.mp hy]
    have he : b=(dZ*dY)*((R+dist z c)*(R+dist y c))/R^2 := by
      dsimp [b,dZ,dY]
      ring
    rw [he]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hR)).2
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hdZ hdY)
      simpa only [pow_two] using mul_le_mul h1 h2 hR.le ((hR.le.trans h1))
    · apply (div_le_iff₀ (sq_pos_of_pos hR)).2
      rw [show 4*(dZ*dY)*R^2=(dZ*dY)*(2*R*(2*R)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity) (by positivity)) (mul_nonneg hdZ hdY)
  obtain ⟨hProd₀,hProd₁⟩ := localGreenBoundary_product hdZ hdY hs
    (by dsimp [dZ,dY,s]; linarith [dist_triangle y z c,dist_comm y z])
    (by dsimp [dZ,dY,s]; linarith [dist_triangle z y c])
  have hA : localGreenBoundaryFactor dZ s*localGreenBoundaryFactor dY s≤min 1 (b/s^2) :=
    hProd₀.trans (min_le_min_left _ (div_le_div_of_nonneg_right hB.1 (sq_nonneg s)))
  have hD : min 1 (b/s^2)≤4*min 1 (dZ*dY/s^2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(4:ℝ))]
    apply le_min
    · exact (min_le_left _ _).trans (by norm_num)
    · apply (min_le_right _ _).trans
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right hB.2 (sq_nonneg s)
  obtain ⟨hLo,hHi⟩ := localGreenPowerFactor_bounds (show 0<a/2 by positivity)
    (div_nonneg ((mul_nonneg hdZ hdY).trans hB.1) (sq_nonneg s))
  have hS : 0≤s^(-a) := Real.rpow_nonneg hs.le _
  have hC₀ : 0≤(a/2)*(2:ℝ)^(-(a/2)-1) := by positivity
  have hC₁ : 0≤max 1 (a/2) := zero_le_one.trans (le_max_left _ _)
  dsimp only [localReflectedGreen,localGreenModel]
  change _≤s^(-a)*localGreenPowerFactor (a/2) (b/s^2) ∧ _≤_
  constructor
  · calc
      _=s^(-a)*(((a/2)*(2:ℝ)^(-(a/2)-1))*(localGreenBoundaryFactor dZ s*localGreenBoundaryFactor dY s)) := by
        change _=_
        ring
      _≤s^(-a)*(((a/2)*(2:ℝ)^(-(a/2)-1))*min 1 (b/s^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hC₀) hS
      _≤_ := mul_le_mul_of_nonneg_left hLo hS
  · calc
      _≤s^(-a)*(max 1 (a/2)*min 1 (b/s^2)) := mul_le_mul_of_nonneg_left hHi hS
      _≤s^(-a)*(max 1 (a/2)*(4*min 1 (dZ*dY/s^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hC₁) hS
      _≤s^(-a)*(max 1 (a/2)*(4*(2*localGreenBoundaryFactor dZ s*localGreenBoundaryFactor dY s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hProd₁ (by norm_num)) hC₁) hS
      _=_ := by change _=_; ring

end YauGap.Sampling
