module

public import YauGap.Sampling.LocalAbsorptionReverseDefect

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic YauGap.Hodge
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

/-- Literal weak positive-resolvent source equation with no mean
correction, matching the centered actual normal-pair distribution. -/
def localPositiveSourceDistribution (μ : Measure (E (n+2))) (U : Set (E (n+2)))
    (Z b : E (n+2)→ℝ) : Prop :=
  ∀ φ : E (n+2)→ℝ,ContDiff ℝ ∞ φ→tsupport φ∩unitSphere n⊆U→
    (∫ y,Z y*roundLaplacian φ y ∂sphereVolume n)=-(∫ y,b y*φ y ∂μ)

/-- Exact actual nested positive-resolvent upper estimate by the
sphere annular mean and a literal inverse-power potential; the
negative absorbing charge is dropped by positivity. -/
theorem localPositiveSource_upper (hn : 2≤n) (μ : Measure (E (n+2)))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (U : Set (E (n+2))) (Z W : E (n+2)→ℝ)
    (hZ : ContinuousOn Z (unitSphere n)) (hW : ContinuousOn W (unitSphere n))
    (hWm : Measurable W) (hZ0 : ∀ y∈unitSphere n,0≤Z y) (hW0 : ∀ y∈unitSphere n,0≤W y)
    (hEq : localPositiveSourceDistribution μ U Z (fun y=>W y-Z y))
    (p : E (n+2)) (hp : ‖p‖=1) (hAtom : μ {p}=0) {c d : ℝ}
    (hc : 0<c) (hcd : c<d) (hd : d≤1)
    (hU : closedBall p (Real.sqrt d)∩unitSphere n⊆U) :
    let k:=localSphereAnnulusTest n p c d
    let m:=∫ y,k y ∂sphereVolume n
    ENNReal.ofReal (m*Z p)≤
      ENNReal.ofReal (∫ y,Z y*k y ∂sphereVolume n)+ENNReal.ofReal (2/((n:ℝ)-1))*
        localKernelAction μ (localInversePower ((n:ℝ)-1) (Real.sqrt d/2))
          (fun y=>ENNReal.ofReal (W y)) p := by
  let k:=localSphereAnnulusTest n p c d
  let m:=∫ y,k y ∂sphereVolume n
  let A:=∫ y,Z y*k y ∂sphereVolume n
  let C:=2/((n:ℝ)-1)
  let P:=localKernelAction μ (localInversePower ((n:ℝ)-1) (Real.sqrt d/2))
    (fun y=>ENNReal.ofReal (W y)) p
  have hC : 0<C := by
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    unfold C
    exact div_pos (by norm_num) (by linarith)
  have hAint := localSphereAnnulus_integrable_product Z hZ p hc hcd (by linarith)
  have hm : 0≤m := integral_nonneg (localSphereAnnulusTest_nonneg p hcd)
  have hA : 0≤A := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with y hy
    exact mul_nonneg (hZ0 y hy) (localSphereAnnulusTest_nonneg p hcd y)
  change ENNReal.ofReal (m*Z p)≤ENNReal.ofReal A+ENNReal.ofReal C*P
  by_cases hP : P=⊤
  · rw [hP,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne',add_top]
    exact le_top
  have hOff : ∀ᵐ y ∂μ,y≠p := ae_iff.mpr (by simpa using hAtom)
  have hForall (ε : ℝ) (hε : 0<ε) : m*(Z p-ε)≤A+C*P.toReal := by
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousWithinAt_iff.mp (hZ p hp) ε hε
    let b:=min (δ^2/2) (c/2)
    let a:=b/2
    have hb : 0<b := lt_min (by positivity) (by positivity)
    have ha : 0<a := half_pos hb
    have hab : a<b := half_lt_self hb
    have hbc : b≤c := (min_le_right _ _).trans (by linarith)
    have hbδ : b<δ^2 := (min_le_left _ _).trans_lt (by nlinarith)
    have hb4 : b<4 := by linarith
    let g:=localSphereGreenTest n p a b c d
    have hG := localSphereGreenTest_contDiff p ha hab hbc hcd (by linarith)
    have hSup : tsupport g∩unitSphere n⊆U := by
      intro y hy
      have hyq : localChordCoordinate p y≤d := by
        by_contra! hh
        have hOpen : IsOpen {y : E (n+2)|d<localChordCoordinate p y} :=
          isOpen_lt continuous_const (contDiff_localChordCoordinate p).continuous
        have hN : {y:E (n+2)|d<localChordCoordinate p y}∈𝓝 y := hOpen.mem_nhds hh
        have hZero : g=ᶠ[𝓝 y] fun _=>0 := by
          filter_upwards [hN] with z hz
          exact localCompactRadialProfile_zero_high n hab hbc hcd (le_of_lt hz)
        exact (notMem_tsupport_iff_eventuallyEq.mpr hZero) hy.1
      have hB : y∈closedBall p (Real.sqrt d) := by
        rw [localChordCoordinate_eq p y hp hy.2,volumeSquaredChord,←dist_eq_norm] at hyq
        exact mem_closedBall.mpr (Real.le_sqrt_of_sq_le hyq)
      exact hU ⟨hB,hy.2⟩
    have hE := hEq g hG hSup
    let I:=∫ y,Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n
    have hIint := localSphereAnnulus_integrable_product Z hZ p ha hab hb4
    have hE' : A-I=-(∫ y,(W y-Z y)*g y ∂μ) := by
      dsimp [A,k,I]
      rw [←integral_sub hAint hIint]
      refine (integral_congr_ae ?_).trans hE
      filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with y hy
      change _=Z y*roundLaplacian (localSphereGreenTest n p a b c d) y
      rw [localSphereGreenTest_roundLaplacian p y hp hy ha hab hbc hcd (by linarith)]
      ring
    have hCenter : (Z p-ε)*m≤I := by
      have h := localSphereAnnulus_integral_congr_nonneg p hp hab hbδ hδ Z hZ (q:=Z p-ε)
        (fun y hy hyB=>by
          have h' := hNear hy (mem_ball.mp hyB)
          rw [Real.dist_eq,abs_lt] at h';linarith [h'.1]) ha hb4
      rwa [localSphereAnnulus_mass_eq_disjoint p hp ha hab hbc hcd (by linarith)] at h
    have hInt := local_integrable_continuousOn_sphere μ hμ (fun y=>W y*g y)
      (hW.mul hG.continuous.continuousOn)
    have hIntZ := local_integrable_continuousOn_sphere μ hμ (fun y=>Z y*g y)
      (hZ.mul hG.continuous.continuousOn)
    have hNonneg : 0≤ᵐ[μ] (fun y=>W y*g y) := hμ.mono (fun y hy=>
      mul_nonneg (hW0 y hy) (localCompactRadialProfile_nonneg n hab hbc hcd _))
    have hNonnegZ : 0≤∫ y,Z y*g y ∂μ := integral_nonneg_of_ae
      (hμ.mono (fun y hy=>mul_nonneg (hZ0 y hy) (localCompactRadialProfile_nonneg n hab hbc hcd _)))
    have hUpper : ENNReal.ofReal (∫ y,W y*g y ∂μ)≤ENNReal.ofReal C*P := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
      calc
        _≤∫⁻ y,ENNReal.ofReal C*
          (localInversePower ((n:ℝ)-1) (Real.sqrt d/2) p y*ENNReal.ofReal (W y)) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hμ,hOff] with y hy hyOff
          rw [ENNReal.ofReal_mul (hW0 y hy)]
          have h := localSphereGreenTest_inverse_bound hn p y hp hy hyOff ha hab hbc hcd hd
          exact (mul_le_mul_right h _).trans_eq (by ring)
        _=ENNReal.ofReal C*P := by
          have hM : Measurable (fun y=>localInversePower ((n:ℝ)-1) (Real.sqrt d/2) p y*ENNReal.ofReal (W y)) :=
            ((measurable_localInversePower ((n:ℝ)-1) (Real.sqrt d/2)).comp
              (measurable_const.prodMk measurable_id)).mul hWm.ennreal_ofReal
          rw [lintegral_const_mul _ hM]
          rfl
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) hUpper
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC.le] at hReal
    simp_rw [sub_mul] at hE'
    rw [integral_sub hInt hIntZ] at hE'
    linarith
  have hFin : m*Z p≤A+C*P.toReal := by
    by_contra! hbad
    let δ:=m*Z p-(A+C*P.toReal)
    have hδ : 0<δ := by dsimp [δ];linarith
    let ε:=δ/(2*(1+m))
    have hε : 0<ε := div_pos hδ (by positivity)
    have hεm : ε*m≤δ/2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0<2*(1+m) by positivity)]
      nlinarith [mul_nonneg hδ.le hm]
    have hh := hForall ε hε
    dsimp [δ] at hεm;linarith
  apply (ENNReal.ofReal_le_ofReal hFin).trans
  rw [ENNReal.ofReal_add hA (by positivity),ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal hP]

end YauGap.Sampling
