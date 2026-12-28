module

public import YauGap.Sampling.LocalSphereCapThreeG
public import YauGap.Sampling.LocalPositivePotentialCompareAE

@[expose] public section
namespace YauGap.Sampling
set_option maxHeartbeats 1000000

open YauGap.Geometry YauGap.Harmonic
open Metric Set MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

noncomputable def localSphereCapSet (p : E (n+2)) (R : ℝ) : Set (E (n+2)) :=
  ball p R∩unitSphere n

noncomputable def localSphereCapBoundarySet (p : E (n+2)) (R : ℝ) : Set (E (n+2)) :=
  sphere p R∩unitSphere n

theorem measurableSet_localSphereCapSet (p : E (n+2)) (R : ℝ) :
    MeasurableSet (localSphereCapSet p R) :=
  measurableSet_ball.inter (isCompact_unitSphere n).measurableSet

theorem measurableSet_localSphereCapBoundarySet (p : E (n+2)) (R : ℝ) :
    MeasurableSet (localSphereCapBoundarySet p R) :=
  isClosed_sphere.measurableSet.inter (isCompact_unitSphere n).measurableSet

/-- Genuine jointly Borel inverse chord power, with the existing
zero-valued diagonal convention. -/
theorem measurable_localConformalGreen_pair (n : ℕ) (hn : 2≤n) :
    Measurable (Function.uncurry (localConformalGreen n)) := by
  let F:=fun q : E (n+2)×E (n+2)=>Real.exp (Real.log (dist q.2 q.1)*(-((n:ℝ)-1)))
  have hF : Measurable F:=Real.measurable_exp.comp
    ((Real.measurable_log.comp (measurable_snd.dist measurable_fst)).mul measurable_const)
  let S:={q:E (n+2)×E (n+2)|0<dist q.2 q.1}
  have hS : MeasurableSet S:=measurableSet_lt measurable_const (measurable_snd.dist measurable_fst)
  have he : Function.uncurry (localConformalGreen n)=S.indicator F := by
    funext q
    by_cases h : q∈S
    · have hp : 0<dist q.2 q.1:=h
      rw [indicator_of_mem h];exact Real.rpow_def_of_pos hp _
    · have hd : dist q.2 q.1=0 := le_antisymm (le_of_not_gt h) dist_nonneg
      have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
      rw [indicator_of_notMem h]
      change dist q.2 q.1^(-((n:ℝ)-1))=0
      rw [hd,Real.zero_rpow (by linarith)]
  rw [he]
  exact hF.indicator hS

theorem measurable_localSphereReflectionFactor (p : E (n+2)) (τ : ℝ) :
    Measurable (fun x=>localSphereReflectionFactor p x τ) := by
  unfold localSphereReflectionFactor
  exact measurable_const.div (measurable_const.sub (measurable_const.mul (innerSL ℝ p).continuous.measurable))

theorem measurable_localSphereReflection (p : E (n+2)) (τ : ℝ) :
    Measurable (fun x=>localSphereReflection p x τ) := by
  have hα:=measurable_localSphereReflectionFactor p τ
  unfold localSphereReflection
  exact (hα.smul measurable_id).add (((measurable_const.sub hα).div_const _).smul measurable_const)

theorem measurable_localCapFactorPower (n : ℕ) (hn : 2≤n) (p : E (n+2)) (τ : ℝ) :
    Measurable (fun x=>(localSphereReflectionFactor p x τ)^localConformalExponent n) := by
  have ha : 0≤localConformalExponent n := by
    unfold localConformalExponent
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have h := measurable_localSphereReflectionFactor p τ
  have hC : Continuous (fun r:ℝ=>r^localConformalExponent n) := Real.continuous_rpow_const ha
  exact hC.measurable.comp h

theorem measurable_localConformalGreen_reflected (n : ℕ) (hn : 2≤n) (p : E (n+2)) (τ : ℝ) :
    Measurable (fun q:E (n+2)×E (n+2)=>localConformalGreen n (localSphereReflection p q.1 τ) q.2) := by
  have hG:=measurable_localConformalGreen_pair n hn
  have hF:=measurable_localSphereReflection p τ
  let F : E (n+2)×E (n+2)→E (n+2)×E (n+2):=fun q=>(localSphereReflection p q.1 τ,q.2)
  have hC : Measurable (fun q:E (n+2)×E (n+2)=>localSphereReflection p q.1 τ) := hF.comp measurable_fst
  have hS : Measurable (fun q:E (n+2)×E (n+2)=>q.2) := measurable_snd
  have hM : Measurable F := hC.prodMk hS
  change Measurable ((Function.uncurry (localConformalGreen n)) ∘ F)
  exact hG.comp hM

theorem measurable_localSphereCapGreen_pair (n : ℕ) (hn : 2≤n) (R : ℝ)
    (p : E (n+2)) :
    Measurable (fun q:E (n+2)×E (n+2)=>localSphereCapGreen n R p q.1 q.2) := by
  have hG:=measurable_localConformalGreen_pair n hn
  have hGW:=measurable_localConformalGreen_reflected n hn p (localSphereCapLevel R)
  have hP:=measurable_localCapFactorPower n hn p (localSphereCapLevel R)
  have hA : Measurable (fun q:E (n+2)×E (n+2)=>
      (localSphereReflectionFactor p q.1 (localSphereCapLevel R))^localConformalExponent n):=hP.comp measurable_fst
  unfold localSphereCapGreen
  exact hG.sub (hA.mul hGW)

/-- Literal nonnegative extension of the cap Green kernel. On the
diagonal and outside the domain its value is set to zero; all
diagonals in uses below are null by the actual source law. -/
noncomputable def localSphereCapKernel (n : ℕ) (R : ℝ) (p x y : E (n+2)) : ℝ≥0∞ :=
  ((localSphereCapSet p R)×ˢ(localSphereCapSet p R)).indicator
    (fun q=>ENNReal.ofReal (localSphereCapGreen n R p q.1 q.2)) (x,y)

theorem measurable_localSphereCapKernel (n : ℕ) (hn : 2≤n) (R : ℝ) (p : E (n+2)) :
    Measurable (Function.uncurry (localSphereCapKernel n R p)) :=
  (measurable_localSphereCapGreen_pair n hn R p).ennreal_ofReal.indicator
    ((measurableSet_localSphereCapSet p R).prod (measurableSet_localSphereCapSet p R))

/-- The exact boundary formula from the spherical representation,
extended as a jointly Borel nonnegative kernel. -/
noncomputable def localSphereCapPoissonKernel (n : ℕ) (R : ℝ) (p x y : E (n+2)) : ℝ≥0∞ :=
  ((localSphereCapSet p R)×ˢ(localSphereCapBoundarySet p R)).indicator
    (fun q=>ENNReal.ofReal (((n:ℝ)-1)*localReflectedPoisson ((n:ℝ)-1) R p q.1 q.2)) (x,y)

theorem measurable_localSphereCapPoissonKernel (n : ℕ) (hn : 2≤n) (R : ℝ) (p : E (n+2)) :
    Measurable (Function.uncurry (localSphereCapPoissonKernel n R p)) := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hPow : Continuous (fun a:ℝ=>a^(((n:ℝ)-1)+2)) := Real.continuous_rpow_const (by linarith)
  unfold localSphereCapPoissonKernel
  exact (measurable_const.mul ((measurable_const.sub ((measurable_fst.dist measurable_const).pow_const 2)).div
    (hPow.measurable.comp (measurable_fst.dist measurable_snd)))).ennreal_ofReal.indicator
      ((measurableSet_localSphereCapSet p R).prod (measurableSet_localSphereCapBoundarySet p R))

theorem localSphereCapKernel_eq (n : ℕ) (R : ℝ) (p x y : E (n+2))
    (hx : x∈localSphereCapSet p R) (hy : y∈localSphereCapSet p R) :
    localSphereCapKernel n R p x y=ENNReal.ofReal (localSphereCapGreen n R p x y) :=
  indicator_of_mem (show (x,y)∈(localSphereCapSet p R)×ˢ(localSphereCapSet p R) from ⟨hx,hy⟩) _

theorem localSphereCapPoissonKernel_eq (n : ℕ) (hn : 2≤n) {R : ℝ}
    (hR : 0<R) (hR1 : R≤1) (p x y : E (n+2)) (hp : ‖p‖=1)
    (hx : x∈localSphereCapSet p R) (hy : y∈localSphereCapBoundarySet p R) :
    localSphereCapPoissonKernel n R p x y=ENNReal.ofReal (localSphereCapPoisson n R p x y) := by
  unfold localSphereCapPoissonKernel
  rw [indicator_of_mem (show (x,y)∈(localSphereCapSet p R)×ˢ(localSphereCapBoundarySet p R) from ⟨hx,hy⟩)]
  rw [localSphereCapPoisson_formula n hn p x y hp hx.2 hy.2 hR hR1 hx.1 hy.1]

end YauGap.Sampling
