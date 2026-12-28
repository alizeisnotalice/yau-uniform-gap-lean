module

public import YauGap.Sampling.LocalAbsorptionMeanDefect
public import YauGap.Sampling.LocalSphereAnnulusScale
public import YauGap.Sampling.VolumeSphereGrowth

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

theorem localSphereAnnulus_mass_uniform_upper (n : ℕ) (hn : 0<n) :
    ∃ M>0,∀ (p : E (n+2)),‖p‖=1→∀ {a b : ℝ},0<a→a<b→b<4→
      (∫ y,localSphereAnnulusTest n p a b y ∂sphereVolume n)≤M := by
  obtain ⟨D,hD,hScale⟩:=localRadialAnnulusDensity_scale_upper n (by omega : 1≤n)
    (by norm_num : 0<(1:ℝ)) (by norm_num : (1:ℝ)<2)
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  let C:=D/(1/2:ℝ)^(n+1)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨1+C*(sphereVolume n).real univ,by positivity,?_⟩
  intro p hp a b ha hab hb
  rw [localSphereAnnulus_mass_eq p hp ha hab hb (c:=1*(1/2)^2) (d:=2*(1/2)^2)
    (by norm_num) (by norm_num) (by norm_num)]
  have hI := integrable_localSphereAnnulusTest p (a:=1*(1/2)^2) (b:=2*(1/2)^2)
    (by norm_num) (by norm_num) (by norm_num)
  calc
    _≤∫ y,C ∂sphereVolume n :=
      integral_mono hI (integrable_const _) (fun y=>hScale (by norm_num) (by norm_num) _)
    _≤_ := by rw [integral_const,smul_eq_mul,mul_comm];linarith

/-- Near-maximality gives genuine small bulk deficit on a prescribed
enlargement. The arbitrarily small volume error comes only from a
tiny central ball; the annulus away from it has a true uniform
density lower bound. -/
theorem localAbsorption_bulk_deficit (n : ℕ) (hn : 2≤n) {C ε : ℝ}
    (hC : 0<C) (hε : 0<ε) :
    ∃ L T : ℝ, C≤L ∧ 0<L ∧ 0<T ∧
    ∀ (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) {γ : ℝ} (hγ : 0≤γ)
      (U : Set (E (n+2))) (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n))
      (hBounds : ∀ y∈unitSphere n,0≤Z y ∧ Z y≤1)
      (hD : localAbsorptionDistribution μ γ U Z)
      (p : E (n+2)) (hp : ‖p‖=1) {r : ℝ} (hr : 0<r) (hrL : L*r≤1/2)
      (hU : closedBall p (L*r)∩unitSphere n⊆U),
      (∫ y in closedBall p (C*r),1-Z y ∂sphereVolume n)≤
        r^(n+1)*(ε+T*(1-Z p)) := by
  let W:=((2:ℝ≥0∞)^(n+1)*volumeChartUnitBall (n+1)).toReal
  have hW : 0≤W := ENNReal.toReal_nonneg
  let u:=min C (min 1 (ε/(W+1)))
  have hu : 0<u := lt_min hC (lt_min zero_lt_one (by positivity))
  have huC : u≤C := min_le_left _ _
  have hu1 : u≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hue : u≤ε/(W+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hTiny : W*u^(n+1)≤ε := by
    have hPow : u^(n+1)≤u := by rw [pow_succ]; exact mul_le_of_le_one_left hu.le (pow_le_one₀ hu.le hu1)
    calc
      _≤W*u := mul_le_mul_of_nonneg_left hPow hW
      _≤W*(ε/(W+1)) := mul_le_mul_of_nonneg_left hue hW
      _≤ε := by rw [←mul_div_assoc];apply (div_le_iff₀ (by positivity)).2;nlinarith
  let e:=u^2/2
  let e':=u^2
  let f':=C^2
  let f:=C^2+1
  let L:=Real.sqrt f
  have he : 0<e := by dsimp [e];positivity
  have hee : e<e' := by dsimp [e,e'];nlinarith
  have hef : e'≤f' := pow_le_pow_left₀ hu.le huC 2
  have hff : f'<f := by dsimp [f,f'];linarith
  have hf : 0<f := by dsimp [f];positivity
  have hL : 0<L := Real.sqrt_pos.2 hf
  have hLC : C≤L := Real.le_sqrt_of_sq_le (by dsimp [f];linarith)
  obtain ⟨k₀,hk₀,hScale⟩:=localRadialAnnulusDensity_scale_lower n (by omega) he hee hef hff
  obtain ⟨M,hM,hMass⟩:=localSphereAnnulus_mass_uniform_upper n (by omega)
  let T:=M/k₀
  refine ⟨L,T,hLC,hL,div_pos hM hk₀,?_⟩
  intro μ _ hμ γ hγ U Z hZ hBounds hD p hp r hr hrL hU
  let c:=e*r^2
  let d:=f*r^2
  have hc : 0<c := by dsimp [c];positivity
  have hcd : c<d := mul_lt_mul_of_pos_right (hee.trans_le (hef.trans hff.le)) (sq_pos_of_pos hr)
  have hd : d≤1 := by
    have hLsq : L^2=f := Real.sq_sqrt hf.le
    have hSquare := pow_le_pow_left₀ (mul_nonneg hL.le hr.le) hrL 2
    rw [mul_pow,hLsq] at hSquare
    dsimp [d];linarith
  have hSqrt : Real.sqrt d=L*r := by
    dsimp [d,L]
    rw [Real.sqrt_mul hf.le,Real.sqrt_sq hr.le]
  let k:=localSphereAnnulusTest n p c d
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν := finite_sphereVolume n
  have hSphere : ∀ᵐ y ∂ν,y∈unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  let z:=fun y=>1-Z y
  have hz : ContinuousOn z (unitSphere n) := continuousOn_const.sub hZ
  have hzint := local_integrable_continuousOn_sphere ν hSphere z hz
  have hZnonneg : ∀ᵐ y ∂ν,0≤z y := hSphere.mono (fun y hy=>sub_nonneg.mpr (hBounds y hy).2)
  have hDef := localAbsorption_mean_defect μ hμ hγ U Z hZ hBounds hD p hp
    hc hcd (by linarith) (by rw [hSqrt];exact hU)
  have hSrc : 0≤γ*localCompactPlateau n c d*
      (∫ y in closedBall p (Real.sqrt c),Z y ∂μ) :=
    mul_nonneg (mul_nonneg hγ (localCompactPlateau_pos n hc hcd).le)
      (integral_nonneg_of_ae (ae_restrict_of_ae (hμ.mono fun y hy=>(hBounds y hy).1)))
  have hWeighted : (∫ y,z y*k y ∂ν)≤M*(1-Z p) := by
    change _+_≤_ at hDef
    refine (le_of_add_le_of_nonneg_left hDef hSrc).trans ?_
    rw [mul_comm (1-Z p)]
    exact mul_le_mul_of_nonneg_right (hMass p hp hc hcd (by linarith)) (sub_nonneg.mpr (hBounds p hp).2)
  have hTinyBall : ν.real (ball p (u*r))≤W*(u*r)^(n+1) := by
    have huR : u*r≤1/2 := (mul_le_mul_of_nonneg_right (huC.trans hLC) hr.le).trans hrL
    have heq : ν (ball p (u*r))=(μHE[n+1] : Measure (E (n+2))) (sphere 0 1∩ball p (u*r)) := by
      unfold ν sphereVolume Absorption.sphereMeasure
      rw [Measure.restrict_apply measurableSet_ball,inter_comm]
      congr 1
      exact congrArg (fun s : Set (E (n+2))=>s∩ball p (u*r)) (by ext x; simp only [mem_setOf_eq,mem_sphere,dist_zero_right])
    have hBall := (euclideanHausdorff_sphere_cap_growth p hp (n+1) (by simp)
      (mul_pos hu hr) huR).2
    rw [←heq] at hBall
    have hfin : ((2:ℝ≥0∞)^(n+1)*volumeChartUnitBall (n+1))*ENNReal.ofReal ((u*r)^(n+1))≠⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (volumeChartUnitBall_lt_top _).ne)
        ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hfin hBall
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal
  have hkint := localSphereAnnulus_integrable_product z hz p hc hcd (by linarith)
  have hDefInt :
      (∫ y in closedBall p (C*r), z y ∂ν)≤
        ν.real (ball p (u*r))+(r^(n+1)/k₀)*(∫ y,z y*k y ∂ν) := by
    rw [←integral_indicator measurableSet_closedBall,←integral_const_mul,←integral_indicator_one measurableSet_ball]
    have hInt : Integrable (fun y=>r^(n+1)/k₀*(z y*k y)) ν := hkint.const_mul _
    have hAdd := integral_add ((integrable_const (μ:=ν) (1:ℝ)).indicator (s:=ball p (u*r)) measurableSet_ball) hInt
    change (∫ y,(closedBall p (C*r)).indicator z y ∂ν)≤
      (∫ y,(ball p (u*r)).indicator (fun _=> (1:ℝ)) y ∂ν)+
      (∫ y,r^(n+1)/k₀*(z y*k y) ∂ν)
    rw [←hAdd]
    apply integral_mono_ae (hzint.indicator measurableSet_closedBall)
      (((integrable_const (1:ℝ)).indicator measurableSet_ball).add (hkint.const_mul _))
    filter_upwards [hSphere] with y hy
    change (closedBall p (C*r)).indicator z y≤
      (ball p (u*r)).indicator (fun _=>(1:ℝ)) y+r^(n+1)/k₀*(z y*k y)
    have hZ0 := (hBounds y hy).1
    have hZ1 := (hBounds y hy).2
    have hz0 : 0≤z y := sub_nonneg.mpr hZ1
    have hz1 : z y≤1 := sub_le_self _ hZ0
    have hk0y : 0≤k y := localSphereAnnulusTest_nonneg p hcd _
    by_cases hyL : y∈closedBall p (C*r)
    · rw [indicator_of_mem hyL]
      by_cases hyU : y∈ball p (u*r)
      · rw [indicator_of_mem hyU]
        exact hz1.trans (le_add_of_nonneg_right (by positivity))
      · rw [indicator_of_notMem hyU,zero_add]
        have hDist : u*r≤dist y p := le_of_not_gt (fun h=>hyU (mem_ball.mpr h))
        have hUpper : dist y p≤C*r := mem_closedBall.mp hyL
        have hq : localChordCoordinate p y∈Icc (e'*r^2) (f'*r^2) := by
          rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
          dsimp [e',f']
          rw [←mul_pow,←mul_pow]
          exact ⟨pow_le_pow_left₀ (by positivity) hDist _,pow_le_pow_left₀ dist_nonneg hUpper _⟩
        have hLower := hScale hr hd _ hq
        change k₀/r^(n+1)≤k y at hLower
        have hh : 1≤(r^(n+1)/k₀)*k y := by
          have hPos : 0<r^(n+1)/k₀ := div_pos (pow_pos hr _) hk₀
          have h := mul_le_mul_of_nonneg_left hLower hPos.le
          calc
            1=(r^(n+1)/k₀)*(k₀/r^(n+1)) := by field_simp [hr.ne',hk₀.ne']
            _≤_ := h
        exact (le_mul_of_one_le_right hz0 hh).trans_eq (by ring)
    · rw [indicator_of_notMem hyL]
      exact add_nonneg (by
        by_cases h : y∈ball p (u*r) <;> simp [indicator_of_mem,indicator_of_notMem,h])
        (mul_nonneg (by positivity) (mul_nonneg hz0 hk0y))
  calc
    _≤_ := hDefInt
    _≤W*(u*r)^(n+1)+(r^(n+1)/k₀)*(M*(1-Z p)) :=
      add_le_add hTinyBall (mul_le_mul_of_nonneg_left hWeighted (by positivity))
    _=r^(n+1)*(W*u^(n+1)+T*(1-Z p)) := by rw [mul_pow];dsimp [T];ring
    _≤_ := mul_le_mul_of_nonneg_left (add_le_add_left hTiny _) (by positivity)

end YauGap.Sampling
