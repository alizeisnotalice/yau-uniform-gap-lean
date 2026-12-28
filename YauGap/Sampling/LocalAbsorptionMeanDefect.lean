module

public import YauGap.Sampling.LocalSphereCompactBounds

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

theorem local_integrable_continuousOn_sphere (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) (f : E (n+2)→ℝ)
    (hf : ContinuousOn f (unitSphere n)) : Integrable f μ := by
  have hI : IntegrableOn f (unitSphere n) μ :=
    hf.integrableOn_of_subset_isCompact (isCompact_unitSphere n) (isCompact_unitSphere n).measurableSet
      Subset.rfl (measure_ne_top _ _)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at hI
  exact hI

theorem localSphereAnnulus_integrable_product (Z : E (n+2)→ℝ)
    (hZ : ContinuousOn Z (unitSphere n)) (p : E (n+2)) {a b : ℝ}
    (ha : 0<a) (hab : a<b) (hb : b<4) :
    Integrable (fun y=>Z y*localSphereAnnulusTest n p a b y) (sphereVolume n) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  apply local_integrable_continuousOn_sphere (sphereVolume n)
    (ae_restrict_mem (isCompact_unitSphere n).measurableSet)
  exact hZ.mul ((contDiff_localRadialAnnulusDensity n ha hab hb).continuous.comp
    (contDiff_localChordCoordinate p).continuous).continuousOn

/-- Exact, quantitative mean-defect inequality for the actual continuous
representative with its own interface values. A nearly maximal point
simultaneously forces the true annular volume deficit and the actual
local positive Laplacian mass to be small. No compactness or trace
evaluation from ambient-a.e. equality is assumed. -/
theorem localAbsorption_mean_defect (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    {γ : ℝ} (hγ : 0≤γ) (U : Set (E (n+2))) (Z : E (n+2)→ℝ)
    (hZ : ContinuousOn Z (unitSphere n))
    (hBounds : ∀ y∈unitSphere n,0≤Z y ∧ Z y≤1)
    (hD : localAbsorptionDistribution μ γ U Z)
    (p : E (n+2)) (hp : ‖p‖=1) {c d : ℝ}
    (hc : 0<c) (hcd : c<d) (hd : d<4)
    (hU : closedBall p (Real.sqrt d)∩unitSphere n⊆U) :
    let k := localSphereAnnulusTest n p c d
    let mass := ∫ y,k y ∂sphereVolume n
    (∫ y,(1-Z y)*k y ∂sphereVolume n)+
      γ*localCompactPlateau n c d*(∫ y in closedBall p (Real.sqrt c),Z y ∂μ)≤
      (1-Z p)*mass := by
  let k:=localSphereAnnulusTest n p c d
  let m:=∫ y,k y ∂sphereVolume n
  let L:=localCompactPlateau n c d
  let A:=∫ y,Z y*k y ∂sphereVolume n
  let J:=∫ y in closedBall p (Real.sqrt c),Z y ∂μ
  have hZint := local_integrable_continuousOn_sphere μ hμ Z hZ
  have hKint := integrable_localSphereAnnulusTest p hc hcd hd
  have hAint := localSphereAnnulus_integrable_product Z hZ p hc hcd hd
  have hm : 0≤m := integral_nonneg (localSphereAnnulusTest_nonneg p hcd)
  have hL : 0≤L := (localCompactPlateau_pos n hc hcd).le
  have hDef : (∫ y,(1-Z y)*k y ∂sphereVolume n)=m-A := by
    simp_rw [sub_mul,one_mul]
    exact integral_sub hKint hAint
  change _+γ*L*J≤(1-Z p)*m
  rw [hDef]
  have hSmoothTest (a b : ℝ) (ha : 0<a) (hab : a<b) (hbc : b≤c) :
      Integrable (fun y=>Z y*localSphereGreenTest n p a b c d y) μ :=
    local_integrable_continuousOn_sphere μ hμ _ (hZ.mul
      (localSphereGreenTest_contDiff p ha hab hbc hcd hd).continuous.continuousOn)
  have hLower (ε : ℝ) (hε : 0<ε) :
      (Z p-ε)*m+γ*L*J≤A := by
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousWithinAt_iff.mp (hZ p hp) ε hε
    let b:=min (δ^2/2) (c/2)
    let a:=b/2
    have hb0 : 0<b := lt_min (by positivity) (by positivity)
    have ha0 : 0<a := half_pos hb0
    have hab : a<b := half_lt_self hb0
    have hbc : b≤c := (min_le_right _ _).trans (by linarith)
    have hbδ : b<δ^2 := (min_le_left _ _).trans_lt (by nlinarith)
    have hB4 : b<4 := hbc.trans_lt (hcd.trans hd)
    have hE := localAbsorptionDistribution_radial μ γ U Z hD p hp ha0 hab hbc hcd hd hU
    have hI := localSphereAnnulus_integrable_product Z hZ p ha0 hab hB4
    have hE' : A-(∫ y,Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n)=
        γ*∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ := by
      rw [←integral_sub hAint hI]
      refine Eq.trans (integral_congr_ae (ae_of_all _ ?_)) hE
      intro y;ring
    have hCenter : (Z p-ε)*m≤∫ y,Z y*localSphereAnnulusTest n p a b y ∂sphereVolume n := by
      dsimp [m,k]
      rw [←localSphereAnnulus_mass_eq_disjoint p hp ha0 hab hbc hcd hd]
      apply localSphereAnnulus_integral_congr_nonneg p hp hab hbδ hδ Z hZ _ ha0 hB4
      intro y hy hyB
      have h := hNear hy (mem_ball.mp hyB)
      rw [Real.dist_eq,abs_lt] at h
      linarith [h.1]
    have hPlateau : L*J≤∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ := by
      rw [←integral_const_mul]
      have h0 : (∫ y,L*Z y ∂μ.restrict (closedBall p (Real.sqrt c)))≤
          ∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ.restrict (closedBall p (Real.sqrt c)) := by
        apply integral_mono_ae (hZint.const_mul L).restrict (hSmoothTest a b ha0 hab hbc).restrict
        filter_upwards [ae_restrict_of_ae hμ,ae_restrict_mem measurableSet_closedBall] with y hy hyB
        have hq : localChordCoordinate p y≤c := by
          rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
          have h := mem_closedBall.mp hyB
          nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg c,dist_nonneg (x:=y) (y:=p)]
        have hP := localCompactRadialProfile_plateau n ha0 hab hbc hcd hd hq
        exact mul_comm L (Z y) ▸ mul_le_mul_of_nonneg_left hP (hBounds y hy).1
      refine h0.trans (setIntegral_le_integral (hSmoothTest a b ha0 hab hbc) ?_)
      filter_upwards [hμ] with y hy
      exact mul_nonneg (hBounds y hy).1
        (localCompactRadialProfile_nonneg n hab hbc hcd _)
    have hG := mul_le_mul_of_nonneg_left hPlateau hγ
    linarith
  by_contra! hbad
  let δ:=m-A+γ*L*J-(1-Z p)*m
  have hδ : 0<δ := by dsimp [δ];linarith
  let ε:=δ/(2*(1+m))
  have hε : 0<ε := div_pos hδ (by positivity)
  have hεm : ε*m≤δ/2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (show 0<2*(1+m) by positivity)]
    nlinarith [mul_nonneg hδ.le hm]
  have h := hLower ε hε
  dsimp [δ] at hεm
  linarith

end YauGap.Sampling
