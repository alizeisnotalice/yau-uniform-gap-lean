module

public import YauGap.Sampling.LocalSphereCapComparison
public import YauGap.Sampling.LocalSphereCapRepresentation

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry Metric Set
open scoped InnerProductSpace

variable {n : ℕ}

theorem localSphereCapGreen_nonneg (n : ℕ) (hn : 2≤n)
    (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hxB : x∈ball p R) (hyB : y∈ball p R) (hxy : x≠y) :
    0≤localSphereCapGreen n R p x y := by
  have ha : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  exact (localReflectedGreen_nonneg ha p x y hxB hyB hxy).trans
    (localSphereCapGreen_comparison n hn p x y hp hx hy hR hR1 hxB hyB hxy).1

/-- Literal reflected *spherical* three-Green estimate, with all
curvature comparison constants fixed only by the dimension. -/
theorem localSphereCapGreen_threeG (n : ℕ) (hn : 2≤n)
    (p x y z : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hxB : x∈ball p R) (hyB : y∈ball p R) (hzB : z∈ball p R)
    (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    let a:=(n:ℝ)-1
    localSphereCapGreen n R p x y*localSphereCapGreen n R p y z≤
      (localSphereCapComparisonConstant a)^2*localThreeGConstant a*
        (dist x y^(-a)+dist y z^(-a))*localSphereCapGreen n R p x z := by
  let a:=(n:ℝ)-1
  let C:=localSphereCapComparisonConstant a
  let D:=localThreeGConstant a
  have ha : 0<a := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hC := localSphereCapComparisonConstant_pos ha
  have hD := localThreeGConstant_pos ha
  have h₁ := (localSphereCapGreen_comparison n hn p x y hp hx hy hR hR1 hxB hyB hxy).2
  have h₂ := (localSphereCapGreen_comparison n hn p y z hp hy hz hR hR1 hyB hzB hyz).2
  have h₃ := (localSphereCapGreen_comparison n hn p x z hp hx hz hR hR1 hxB hzB hxz).1
  calc
    _≤(C*localReflectedGreen a R p x y)*(C*localReflectedGreen a R p y z) :=
      mul_le_mul h₁ h₂ (localSphereCapGreen_nonneg n hn p y z hp hy hz hR hR1 hyB hzB hyz)
        (mul_nonneg hC.le (localReflectedGreen_nonneg ha p x y hxB hyB hxy))
    _=C^2*(localReflectedGreen a R p x y*localReflectedGreen a R p y z) := by ring
    _≤C^2*(D*(dist x y^(-a)+dist y z^(-a))*localReflectedGreen a R p x z) :=
      mul_le_mul_of_nonneg_left (localReflectedGreen_threeG ha p x y z hxB hyB hzB hxy hyz hxz) (sq_nonneg C)
    _≤C^2*(D*(dist x y^(-a)+dist y z^(-a))*localSphereCapGreen n R p x z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
        (mul_nonneg hD.le (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))) (sq_nonneg C)
    _=_ := by ring

/-- The actual boundary kernel retains precisely the dimension factor a
times the Euclidean-model Poisson expression. The curvature normal is
already included in the actual cap boundary measure. -/
theorem localSphereCapPoisson_formula (n : ℕ) (hn : 2≤n)
    (p x y : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hxB : x∈ball p R) (hyB : y∈sphere p R) :
    localSphereCapPoisson n R p x y=((n:ℝ)-1)*localReflectedPoisson ((n:ℝ)-1) R p x y := by
  let τ:=localSphereCapLevel R
  let a:=(n:ℝ)-1
  have hne : y≠x := by
    intro h;rw [h] at hyB;exact (mem_ball.mp hxB).ne (mem_sphere.mp hyB)
  have hxy : 0<dist x y := dist_pos.mpr hne.symm
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have hDen : 0<1-τ^2 := by nlinarith [mul_pos (sub_pos.mpr hτ1) (show 0<1+τ by positivity)]
  have hEq:=localChordCoordinate_eq p x hp hx
  rw [localChordCoordinate,volumeSquaredChord,←dist_eq_norm] at hEq
  have h' : 2*(⟪p,x⟫_ℝ-τ)=R^2-dist x p^2 := by dsimp [τ,localSphereCapLevel];linarith
  unfold localSphereCapPoisson localSphereCapBoundaryWeight localSphereCapPoleFactor localReflectedPoisson
  change (1-τ^2)*(localConformalExponent n*(4*(⟪p,x⟫_ℝ-τ)/(1-τ^2))*(localChordCoordinate x y)^(-localConformalExponent n-1))=_
  rw [localChordCoordinate_eq x y hx hy,volumeSquaredChord,←dist_eq_norm,dist_comm y x]
  have hPow : (dist x y^(2:ℕ))^(-localConformalExponent n-1)=dist x y^(-(a+2)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hxy.le]
    congr 1
    push_cast
    dsimp [a,localConformalExponent]
    ring
  rw [hPow,Real.rpow_neg hxy.le]
  change (1-τ^2)*(localConformalExponent n*(4*(⟪p,x⟫_ℝ-τ)/(1-τ^2))*(dist x y^(a+2))⁻¹)=a*((R^2-dist x p^2)/dist x y^(a+2))
  rw [←h']
  field_simp [hDen.ne',Real.rpow_ne_zero _ hxy.ne']
  dsimp [a,localConformalExponent]
  ring

theorem localSphereCapGreen_Poisson_threeG (n : ℕ) (hn : 2≤n)
    (p x y w : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hw : ‖w‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hxB : x∈ball p R) (hyB : y∈ball p R) (hwB : w∈sphere p R) (hxy : x≠y) :
    let a:=(n:ℝ)-1
    localSphereCapGreen n R p x y*localSphereCapPoisson n R p y w≤
      localSphereCapComparisonConstant a*(16*max 1 (a/2)*(2:ℝ)^(a+3))*
        (dist x y^(-a)+dist y w^(-a))*localSphereCapPoisson n R p x w := by
  let a:=(n:ℝ)-1
  let C:=localSphereCapComparisonConstant a
  let D:=16*max 1 (a/2)*(2:ℝ)^(a+3)
  have ha : 0<a := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hC := localSphereCapComparisonConstant_pos ha
  have hP : 0≤localReflectedPoisson a R p y w := by
    unfold localReflectedPoisson
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hyB).le 2)) (Real.rpow_nonneg dist_nonneg _)
  have hG := (localSphereCapGreen_comparison n hn p x y hp hx hy hR hR1 hxB hyB hxy).2
  rw [localSphereCapPoisson_formula n hn p y w hp hy hw hR hR1 hyB hwB,
    localSphereCapPoisson_formula n hn p x w hp hx hw hR hR1 hxB hwB]
  calc
    _≤(C*localReflectedGreen a R p x y)*(a*localReflectedPoisson a R p y w) :=
      mul_le_mul_of_nonneg_right hG (mul_nonneg ha.le hP)
    _=C*a*(localReflectedGreen a R p x y*localReflectedPoisson a R p y w) := by ring
    _≤C*a*(D*(dist x y^(-a)+dist y w^(-a))*localReflectedPoisson a R p x w) :=
      mul_le_mul_of_nonneg_left (localReflectedGreen_Poisson_threeG ha p x y w hxB hyB hwB hxy) (mul_nonneg hC.le ha.le)
    _=_ := by ring

end YauGap.Sampling
