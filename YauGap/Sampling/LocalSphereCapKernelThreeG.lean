module
public import YauGap.Sampling.LocalSphereCapKernel
public import YauGap.Sampling.LocalRadialCancellationFirstOrder

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic Metric Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

noncomputable def localCapThreeConstant (n : ℕ) : ℝ :=
  let a:=(n:ℝ)-1
  max ((localSphereCapComparisonConstant a)^2*localThreeGConstant a)
    (localSphereCapComparisonConstant a*(16*max 1 (a/2)*(2:ℝ)^(a+3)))

theorem localCapThreeConstant_pos (n : ℕ) (hn : 2≤n) : 0<localCapThreeConstant n := by
  have ha : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hC:=localSphereCapComparisonConstant_pos ha
  have hD:=localThreeGConstant_pos ha
  unfold localCapThreeConstant
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem localInversePower_cap_pair (p x y : E (n+2)) {R : ℝ}
    (hx : x∈ball p R) (hy : dist y p≤R) (hxy : x≠y) :
    localInversePower ((n:ℝ)-1) R x y=ENNReal.ofReal (dist x y^(-((n:ℝ)-1))) := by
  have hd : 0<dist y x := dist_pos.mpr hxy.symm
  have ht : dist y x<2*R := by
    have hh:=dist_triangle y p x
    rw [dist_comm p x] at hh
    linarith [mem_ball.mp hx]
  unfold localInversePower
  rw [indicator_of_mem (show (x,y)∈{q:E (n+2)×E (n+2)|0<dist q.2 q.1∧dist q.2 q.1<2*R} from ⟨hd,ht⟩)]
  rw [dist_comm y x]

theorem localSphereCapKernel_threeG (n : ℕ) (hn : 2≤n) (p x y z : E (n+2))
    (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hy : y∈localSphereCapSet p R) (hz : z∈localSphereCapSet p R)
    (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    let G:=localSphereCapKernel n R p
    let K:=localInversePower ((n:ℝ)-1) R
    G x y*G y z≤ENNReal.ofReal (localCapThreeConstant n)*(K x y+K y z)*G x z := by
  dsimp only
  by_cases hx:x∈localSphereCapSet p R
  · rw [localSphereCapKernel_eq n R p x y hx hy, localSphereCapKernel_eq n R p y z hy hz,
      localSphereCapKernel_eq n R p x z hx hz,
      localInversePower_cap_pair p x y hx.1 (mem_ball.mp hy.1).le hxy,
      localInversePower_cap_pair p y z hy.1 (mem_ball.mp hz.1).le hyz]
    have h1:=localSphereCapGreen_nonneg n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1 hxy
    have h2:=localSphereCapGreen_nonneg n hn p y z hp hy.2 hz.2 hR hR1 hy.1 hz.1 hyz
    have h3:=localSphereCapGreen_nonneg n hn p x z hp hx.2 hz.2 hR hR1 hx.1 hz.1 hxz
    rw [←ENNReal.ofReal_mul h1,←ENNReal.ofReal_add (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _),
      ←ENNReal.ofReal_mul (localCapThreeConstant_pos n hn).le,
      ←ENNReal.ofReal_mul (mul_nonneg (localCapThreeConstant_pos n hn).le (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    exact (localSphereCapGreen_threeG n hn p x y z hp hx.2 hy.2 hz.2 hR hR1 hx.1 hy.1 hz.1 hxy hyz hxz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))) h3)
  · have hG : localSphereCapKernel n R p x y=0 :=
      indicator_of_notMem (show (x,y)∉(localSphereCapSet p R)×ˢ(localSphereCapSet p R) from fun h=>hx h.1) _
    rw [hG,zero_mul];exact bot_le

theorem localSphereCapPoisson_nonneg (n : ℕ) (hn : 2≤n) (p x y : E (n+2))
    (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hx : x∈localSphereCapSet p R) (hy : y∈localSphereCapBoundarySet p R) :
    0≤localSphereCapPoisson n R p x y := by
  rw [localSphereCapPoisson_formula n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1]
  have ha : 0≤(n:ℝ)-1 := by
    have hh:(2:ℝ)≤n:=by exact_mod_cast hn
    linarith
  exact mul_nonneg ha (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hx.1).le 2))
    (Real.rpow_nonneg dist_nonneg _))

theorem localSphereCapKernel_poisson_threeG (n : ℕ) (hn : 2≤n) (p x y z : E (n+2))
    (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hy : y∈localSphereCapSet p R) (hz : z∈localSphereCapBoundarySet p R)
    (hxy : x≠y) :
    let G:=localSphereCapKernel n R p
    let P:=localSphereCapPoissonKernel n R p
    let K:=localInversePower ((n:ℝ)-1) R
    G x y*P y z≤ENNReal.ofReal (localCapThreeConstant n)*(K x y+K y z)*P x z := by
  dsimp only
  by_cases hx:x∈localSphereCapSet p R
  · have hyz : y≠z := by intro h; subst z; exact (mem_ball.mp hy.1).ne (mem_sphere.mp hz.1)
    rw [localSphereCapKernel_eq n R p x y hx hy,localSphereCapPoissonKernel_eq n hn hR hR1 p y z hp hy hz,
      localSphereCapPoissonKernel_eq n hn hR hR1 p x z hp hx hz,
      localInversePower_cap_pair p x y hx.1 (mem_ball.mp hy.1).le hxy,
      localInversePower_cap_pair p y z hy.1 (mem_sphere.mp hz.1).le hyz]
    have h1:=localSphereCapGreen_nonneg n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1 hxy
    have h2:=localSphereCapPoisson_nonneg n hn p y z hp hR hR1 hy hz
    have h3:=localSphereCapPoisson_nonneg n hn p x z hp hR hR1 hx hz
    rw [←ENNReal.ofReal_mul h1,←ENNReal.ofReal_add (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _),
      ←ENNReal.ofReal_mul (localCapThreeConstant_pos n hn).le,
      ←ENNReal.ofReal_mul (mul_nonneg (localCapThreeConstant_pos n hn).le (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    exact (localSphereCapGreen_Poisson_threeG n hn p x y z hp hx.2 hy.2 hz.2 hR hR1 hx.1 hy.1 hz.1 hxy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _))) h3)
  · have hG : localSphereCapKernel n R p x y=0 :=
      indicator_of_notMem (show (x,y)∉(localSphereCapSet p R)×ˢ(localSphereCapSet p R) from fun h=>hx h.1) _
    rw [hG,zero_mul];exact bot_le

theorem localSphereCapKernel_threeG_ae (n : ℕ) (hn : 2≤n) (μ η : Measure (E (n+2)))
    (p : E (n+2)) (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hμ : ∀ᵐ y ∂μ,y∈localSphereCapSet p R) (hη : ∀ᵐ y ∂η,y∈localSphereCapSet p R)
    (hμAtom : ∀ x,μ {x}=0) (hηAtom : ∀ x,η {x}=0) :
    let G:=localSphereCapKernel n R p
    let K:=localInversePower ((n:ℝ)-1) R
    ∀ x,∀ᵐ z ∂η,∀ᵐ y ∂μ,G x y*G y z≤ENNReal.ofReal (localCapThreeConstant n)*(K x y+K y z)*G x z := by
  dsimp only
  intro x
  have hOff : ∀ᵐ z ∂η,z≠x := ae_iff.mpr (by simpa using hηAtom x)
  filter_upwards [hη,hOff] with z hz hzx
  have hOffX : ∀ᵐ y ∂μ,y≠x := ae_iff.mpr (by simpa using hμAtom x)
  have hOffZ : ∀ᵐ y ∂μ,y≠z := ae_iff.mpr (by simpa using hμAtom z)
  filter_upwards [hμ,hOffX,hOffZ] with y hy hyx hyz
  exact localSphereCapKernel_threeG n hn p x y z hp hR hR1 hy hz hyx.symm hyz hzx.symm

theorem localSphereCapKernel_poisson_threeG_ae (n : ℕ) (hn : 2≤n) (μ κ : Measure (E (n+2)))
    (p : E (n+2)) (hp : ‖p‖=1) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hμ : ∀ᵐ y ∂μ,y∈localSphereCapSet p R) (hκ : ∀ᵐ y ∂κ,y∈localSphereCapBoundarySet p R)
    (hμAtom : ∀ x,μ {x}=0) :
    let G:=localSphereCapKernel n R p
    let P:=localSphereCapPoissonKernel n R p
    let K:=localInversePower ((n:ℝ)-1) R
    ∀ x,∀ᵐ z ∂κ,∀ᵐ y ∂μ,G x y*P y z≤ENNReal.ofReal (localCapThreeConstant n)*(K x y+K y z)*P x z := by
  dsimp only
  intro x
  filter_upwards [hκ] with z hz
  have hOffX : ∀ᵐ y ∂μ,y≠x := ae_iff.mpr (by simpa using hμAtom x)
  filter_upwards [hμ,hOffX] with y hy hyx
  exact localSphereCapKernel_poisson_threeG n hn p x y z hp hR hR1 hy hz hyx.symm

end YauGap.Sampling
