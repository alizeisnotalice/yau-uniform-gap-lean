module

public import YauGap.Sampling.LocalAbsorptionMeanDefect
public import YauGap.Sampling.LocalRieszPower
public import YauGap.Sampling.LocalKernelYoung

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

theorem localSphereGreenTest_inverse_bound (hn : 2≤n)
    (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) (hpy : y≠p)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d≤1) :
    ENNReal.ofReal (localSphereGreenTest n p a b c d y)≤
      ENNReal.ofReal (2/((n:ℝ)-1))*
        localInversePower ((n:ℝ)-1) (Real.sqrt d/2) p y := by
  have hq : 0<dist y p := dist_pos.mpr hpy
  have hd0 : 0<d := ha.trans (hab.trans (hbc.trans_lt hcd))
  have hQ : localChordCoordinate p y=(dist y p)^2 := by
    rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,dist_eq_norm]
  by_cases hbnd : dist y p<Real.sqrt d
  · have hMem : (p,y)∈{xy : E (n+2)×E (n+2) |
        0<dist xy.2 xy.1 ∧ dist xy.2 xy.1<2*(Real.sqrt d/2)} :=
      ⟨hq,by linarith⟩
    unfold localSphereGreenTest localInversePower
    rw [hQ,indicator_of_mem hMem,
      ←ENNReal.ofReal_mul (show 0≤2/((n:ℝ)-1) by
        have hh : (2:ℝ)≤n := by exact_mod_cast hn
        exact div_nonneg (by norm_num) (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    have h := localCompactRadialProfile_inverse_power n hn ha hab hbc hcd hd (sq_pos_of_pos hq)
    rw [←Real.rpow_natCast (dist y p) 2,←Real.rpow_mul hq.le,
      show (↑(2:ℕ):ℝ)*((1-(n:ℝ))/2)=-((n:ℝ)-1) by push_cast;ring] at h
    simpa only [Real.rpow_natCast] using h
  · have hD : d≤(dist y p)^2 := by
      nlinarith [Real.sq_sqrt hd0.le,Real.sqrt_nonneg d,le_of_not_gt hbnd,dist_nonneg (x:=y) (y:=p)]
    unfold localSphereGreenTest
    rw [hQ,localCompactRadialProfile_zero_high n hab hbc hcd hD,ENNReal.ofReal_zero]
    exact zero_le

/-- Reverse mean defect at each actual point. The potential on the
right is the literal truncated inverse-power integral, allowed to
be infinite. No pointwise value is ever read from an L² class. -/
theorem localAbsorption_reverse_defect (hn : 2≤n) (μ : Measure (E (n+2)))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    {γ : ℝ} (hγ : 0<γ) (U : Set (E (n+2))) (Z : E (n+2)→ℝ)
    (hZm : Measurable Z) (hZ : ContinuousOn Z (unitSphere n))
    (hBounds : ∀ y∈unitSphere n,0≤Z y ∧ Z y≤1)
    (hD : localAbsorptionDistribution μ γ U Z)
    (p : E (n+2)) (hp : ‖p‖=1) (hAtom : μ {p}=0) {c d : ℝ}
    (hc : 0<c) (hcd : c<d) (hd : d≤1)
    (hU : closedBall p (Real.sqrt d)∩unitSphere n⊆U) :
    let k := localSphereAnnulusTest n p c d
    let mass := ∫ y,k y ∂sphereVolume n
    ENNReal.ofReal (mass*(1-Z p))≤
      ENNReal.ofReal (∫ y,(1-Z y)*k y ∂sphereVolume n)+
      ENNReal.ofReal (γ*2/((n:ℝ)-1))*
        localKernelAction μ (localInversePower ((n:ℝ)-1) (Real.sqrt d/2))
          (fun y=>ENNReal.ofReal (Z y)) p := by
  let k:=localSphereAnnulusTest n p c d
  let m:=∫ y,k y ∂sphereVolume n
  let A:=∫ y,Z y*k y ∂sphereVolume n
  let C:=2/((n:ℝ)-1)
  let P:=localKernelAction μ (localInversePower ((n:ℝ)-1) (Real.sqrt d/2))
    (fun y=>ENNReal.ofReal (Z y)) p
  have hC : 0<C := by
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    unfold C
    exact div_pos (by norm_num) (by linarith)
  have hγC : 0<γ*C := mul_pos hγ hC
  have hKint := integrable_localSphereAnnulusTest p hc hcd (by linarith)
  have hAint := localSphereAnnulus_integrable_product Z hZ p hc hcd (by linarith)
  have hm : 0≤m := integral_nonneg (localSphereAnnulusTest_nonneg p hcd)
  have hZn : 0≤ᵐ[μ] Z := hμ.mono (fun y hy=>(hBounds y hy).1)
  have hDef : (∫ y,(1-Z y)*k y ∂sphereVolume n)=m-A := by
    simp_rw [sub_mul,one_mul]
    exact integral_sub hKint hAint
  have hDef0 : 0≤m-A := by
    rw [←hDef]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2))))
      (isCompact_unitSphere n).measurableSet] with y hy
    exact mul_nonneg (sub_nonneg.mpr (hBounds y hy).2) (localSphereAnnulusTest_nonneg p hcd y)
  change ENNReal.ofReal (m*(1-Z p))≤ENNReal.ofReal (∫ y,(1-Z y)*k y ∂sphereVolume n)+
    ENNReal.ofReal (γ*2/((n:ℝ)-1))*P
  rw [hDef,show γ*2/((n:ℝ)-1)=γ*C by dsimp [C];ring]
  by_cases hP : P=⊤
  · rw [hP,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγC).ne',add_top]
    exact le_top
  have hOff : ∀ᵐ y ∂μ,y≠p :=
    ae_iff.mpr (by simpa using hAtom)
  have hForall (ε : ℝ) (hε : 0<ε) :
      m*(1-Z p-ε)≤m-A+γ*C*P.toReal := by
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousWithinAt_iff.mp (hZ p hp) ε hε
    let b:=min (δ^2/2) (c/2)
    let a:=b/2
    have hb : 0<b := lt_min (by positivity) (by positivity)
    have ha : 0<a := half_pos hb
    have hab : a<b := half_lt_self hb
    have hbc : b≤c := (min_le_right _ _).trans (by linarith)
    have hbδ : b<δ^2 := (min_le_left _ _).trans_lt (by nlinarith)
    have hb4 : b<4 := by linarith
    have hE := localAbsorptionDistribution_radial μ γ U Z hD p hp ha hab hbc hcd
      (by linarith) hU
    let I:=∫ y,Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n
    have hIint := localSphereAnnulus_integrable_product Z hZ p ha hab hb4
    have hE' : A-I=γ*∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ := by
      dsimp [A,k,I]
      rw [←integral_sub hAint hIint]
      refine (integral_congr_ae (ae_of_all _ ?_)).trans hE
      intro y;ring
    have hCenter : I≤(Z p+ε)*m := by
      have hNeg := localSphereAnnulus_integral_congr_nonneg p hp hab hbδ hδ
        (fun y=>-Z y) hZ.neg (q:=-(Z p+ε)) (fun y hy hyB=>by
          have h := hNear hy (mem_ball.mp hyB)
          rw [Real.dist_eq,abs_lt] at h
          linarith [h.2]) ha hb4
      rw [localSphereAnnulus_mass_eq_disjoint p hp ha hab hbc hcd (by linarith)] at hNeg
      change -(Z p+ε)*m≤∫ y,-Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n at hNeg
      simp_rw [neg_mul,integral_neg] at hNeg
      linarith [hNeg]
    have hInt := local_integrable_continuousOn_sphere μ hμ (fun y=>Z y*localSphereGreenTest n p a b c d y)
      (hZ.mul (localSphereGreenTest_contDiff p ha hab hbc hcd (by linarith)).continuous.continuousOn)
    have hNonneg : 0≤ᵐ[μ] (fun y=>Z y*localSphereGreenTest n p a b c d y) :=
      hZn.mono (fun y hy=>mul_nonneg hy (localCompactRadialProfile_nonneg n hab hbc hcd _))
    have hUpper : ENNReal.ofReal (∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ)≤
        ENNReal.ofReal C*P := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
      calc
        _≤∫⁻ y,ENNReal.ofReal C*
          (localInversePower ((n:ℝ)-1) (Real.sqrt d/2) p y*ENNReal.ofReal (Z y)) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hμ,hOff] with y hy hyOff
          rw [ENNReal.ofReal_mul (hBounds y hy).1]
          have h := localSphereGreenTest_inverse_bound hn p y hp hy hyOff ha hab hbc hcd hd
          exact (mul_le_mul_right h _).trans_eq (by ring)
        _=ENNReal.ofReal C*P := by
          have hM : Measurable (fun y=>localInversePower ((n:ℝ)-1) (Real.sqrt d/2) p y*ENNReal.ofReal (Z y)) :=
            ((measurable_localInversePower ((n:ℝ)-1) (Real.sqrt d/2)).comp
              (measurable_const.prodMk measurable_id)).mul hZm.ennreal_ofReal
          rw [lintegral_const_mul _ hM]
          rfl
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) hUpper
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC.le] at hReal
    have h := mul_le_mul_of_nonneg_left hReal hγ.le
    linarith
  have hFin : m*(1-Z p)≤m-A+γ*C*P.toReal := by
    by_contra! hbad
    let δ:=m*(1-Z p)-(m-A+γ*C*P.toReal)
    have hδ : 0<δ := by dsimp [δ];linarith
    let ε:=δ/(2*(1+m))
    have hε : 0<ε := div_pos hδ (by positivity)
    have hεm : ε*m≤δ/2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0<2*(1+m) by positivity)]
      nlinarith [mul_nonneg hδ.le hm]
    have hh := hForall ε hε
    dsimp [δ] at hεm
    linarith
  apply (ENNReal.ofReal_le_ofReal hFin).trans
  rw [ENNReal.ofReal_add hDef0 (by positivity),ENNReal.ofReal_mul hγC.le,
    ENNReal.ofReal_toReal hP]

end YauGap.Sampling
