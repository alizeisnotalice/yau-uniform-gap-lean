module

public import YauGap.Sampling.LocalSphereCapGreen

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry Metric Set
open scoped InnerProductSpace

variable {n : ℕ}

noncomputable def localSphereCapComparisonConstant (a : ℝ) : ℝ :=
  2*max 1 (a/2)/((a/2)*2^(-(a/2)-1))

theorem localSphereCapComparisonConstant_pos {a : ℝ} (ha : 0<a) :
    0<localSphereCapComparisonConstant a := by unfold localSphereCapComparisonConstant;positivity

/-- The exact spherical cap kernel is uniformly comparable to the
already verified flat reflected Green expression, retaining its actual
curvature factor. -/
theorem localSphereCapGreen_comparison (n : ℕ) (hn : 2≤n)
    (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hxB : x∈ball p R) (hyB : y∈ball p R) (hxy : x≠y) :
    let a:=(n:ℝ)-1
    localReflectedGreen a R p x y≤localSphereCapGreen n R p x y ∧
      localSphereCapGreen n R p x y≤localSphereCapComparisonConstant a*localReflectedGreen a R p x y := by
  let a:=(n:ℝ)-1
  let β:=a/2
  let s:=dist y x
  let l:=(1-R^2/4)⁻¹
  let b:=(R^2-dist x p^2)*(R^2-dist y p^2)/R^2
  let u:=b/s^2
  have ha : 0<a := by dsimp [a];exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hβ : 0<β := by dsimp [β];positivity
  have hs : 0<s := dist_pos.mpr hxy.symm
  have hB : 0≤b := div_nonneg (mul_nonneg
    (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hxB).le 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hyB).le 2))) (sq_nonneg _)
  have hu : 0≤u := by dsimp [u];positivity
  have hDen : 0<1-R^2/4 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hl : 1≤l ∧ l≤2 := by
    dsimp [l]
    constructor
    · apply (one_le_inv₀ hDen).2;nlinarith
    · rw [←one_div];apply (div_le_iff₀ hDen).2;nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hFlat : localReflectedGreen a R p x y=s^(-a)*localGreenPowerFactor β u := by
    unfold localReflectedGreen
    rw [dist_comm x y]
  have hSph : localSphereCapGreen n R p x y=s^(-a)*localGreenPowerFactor β (l*u) := by
    rw [localSphereCapGreen_formula n p x y hp hx hy hR hR1 hxB (ball_subset_closedBall hyB) hxy.symm]
    change s^(-a)-(s^2+(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4)))^(-β)=_
    have hE : s^2+(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4))=s^2*(1+l*u) := by
      have hB' : (R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4))=l*b := by
        dsimp [l,b];field_simp [hR.ne',hDen.ne']
      rw [hB']
      dsimp [u]
      field_simp [hs.ne']
      <;> ring
    rw [hE,Real.mul_rpow (sq_nonneg s) (by positivity),←Real.rpow_natCast,←Real.rpow_mul hs.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-β)=-a by dsimp [β];ring]
    unfold localGreenPowerFactor
    ring
  change localReflectedGreen a R p x y≤localSphereCapGreen n R p x y∧
    localSphereCapGreen n R p x y≤localSphereCapComparisonConstant a*localReflectedGreen a R p x y
  rw [hFlat,hSph]
  have hS : 0≤s^(-a) := Real.rpow_nonneg hs.le _
  have hlu : u≤l*u := le_mul_of_one_le_left hu hl.1
  have hMono : localGreenPowerFactor β u≤localGreenPowerFactor β (l*u) := by
    unfold localGreenPowerFactor
    have hPow := Real.rpow_le_rpow_of_nonpos (show 0<1+u by positivity) (by linarith : 1+u≤1+l*u) (neg_nonpos.mpr hβ.le)
    linarith
  refine ⟨mul_le_mul_of_nonneg_left hMono hS,?_⟩
  obtain ⟨hLo,_⟩:=localGreenPowerFactor_bounds hβ hu
  obtain ⟨_,hHi⟩:=localGreenPowerFactor_bounds hβ (hu.trans hlu)
  have hMin : min 1 (l*u)≤2*min 1 u := by
    rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(2:ℝ))]
    exact le_min ((min_le_left _ _).trans (by norm_num))
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hl.2 hu))
  have hBase : 0<β*2^(-β-1) := by positivity
  have hBound : localGreenPowerFactor β (l*u)≤localSphereCapComparisonConstant a*localGreenPowerFactor β u := by
    refine hHi.trans ?_
    have hMin' := mul_le_mul_of_nonneg_left hMin (show 0≤max 1 β from zero_le_one.trans (le_max_left _ _))
    refine hMin'.trans ?_
    have hL := mul_le_mul_of_nonneg_left hLo (localSphereCapComparisonConstant_pos ha).le
    calc
      _=localSphereCapComparisonConstant a*(β*2^(-β-1)*min 1 u) := by
        change _=(2*max 1 β/(β*2^(-β-1)))*(β*2^(-β-1)*min 1 u)
        field_simp [hBase.ne']
        <;> ring
      _≤_ := hL
  exact (mul_le_mul_of_nonneg_left hBound hS).trans_eq (by ring)

end YauGap.Sampling
