module

public import YauGap.Sampling.LocalSphereCompactFlux
public import YauGap.Hodge.Green
public import YauGap.Harmonic.SpherePoincare

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

theorem localCompactRadialProfile_lap_all (n : ℕ) {a b c d q : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    let f := localCompactRadialProfile n a b c d
    q*(4-q)*deriv (deriv f) q+((n:ℝ)+1)*(2-q)*deriv f q=
      localRadialAnnulusDensity n c d q-localRadialAnnulusDensity n a b q := by
  let f:=localCompactRadialProfile n a b c d
  have hF (t : ℝ) : deriv f t=-localCompactRadialFlux n a b c d t :=
    (localCompactRadialProfile_hasDerivAt n ha hab hbc hcd hd t).deriv
  by_cases hq : q∈Ioo 0 4
  · exact localCompactRadialProfile_lap n ha hab hbc hcd hd hq
  · have he : (deriv f)=ᶠ[𝓝 q] fun _=>0 := by
      by_cases hq0 : q≤0
      · filter_upwards [Iio_mem_nhds (hq0.trans_lt ha)] with t ht
        rw [hF,localCompactRadialFlux_zero_low n hab hbc hcd ht.le,neg_zero]
      · have hq4 : 4≤q := le_of_not_gt (fun h=>hq ⟨lt_of_not_ge hq0,h⟩)
        filter_upwards [Ioi_mem_nhds (hd.trans_le hq4)] with t ht
        rw [hF,localCompactRadialFlux_zero_high n hab hbc hcd ht.le,neg_zero]
    have h1 : deriv f q=0 := he.eq_of_nhds
    have h2 : deriv (deriv f) q=0 := he.deriv_eq.trans (by simp)
    change q*(4-q)*deriv (deriv f) q+((n:ℝ)+1)*(2-q)*deriv f q=_
    rw [h1,h2,localRadialAnnulusDensity,localRadialAnnulusDensity,ite_eq_right hq,ite_eq_right hq]
    ring

theorem contDiff_localRadialAnnulusDensity (n : ℕ) {a b : ℝ}
    (ha : 0<a) (hab : a<b) (hb : b<4) :
    ContDiff ℝ ∞ (localRadialAnnulusDensity n a b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q∈Ioo 0 4
  · have hW : ContDiffAt ℝ ∞ (localChordWeight n) q := by
      unfold localChordWeight
      exact (Real.contDiffAt_rpow_const_of_ne
        (mul_pos hq.1 (sub_pos.mpr hq.2)).ne').comp q
        (contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id))
    have hD : ContDiff ℝ ∞ (deriv (localSmoothRamp a b)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_localSmoothRamp a b)).2
    apply (hD.contDiffAt.div hW (localChordWeight_pos n hq).ne').congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with t ht
    rw [localRadialAnnulusDensity,ite_eq_left ht]
    rfl
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show q∉Icc a b by
      intro h;exact hq ⟨ha.trans_le h.1,h.2.trans_lt hb⟩)] with t ht
    by_cases ht' : t∈Ioo 0 4
    · rw [localRadialAnnulusDensity,ite_eq_left ht']
      have h : deriv (localSmoothRamp a b) t=0 := by
        by_cases htL : t<a
        · have he : localSmoothRamp a b=ᶠ[𝓝 t] fun _=>0 := by
            filter_upwards [Iio_mem_nhds htL] with z hz
            exact localSmoothRamp_zero hab hz.le
          exact he.deriv_eq.trans (by simp)
        · have htR : b<t := lt_of_not_ge (fun h=>ht ⟨le_of_not_gt htL,h⟩)
          have he : localSmoothRamp a b=ᶠ[𝓝 t] fun _=>1 := by
            filter_upwards [Ioi_mem_nhds htR] with z hz
            exact localSmoothRamp_one hab hz.le
          exact he.deriv_eq.trans (by simp)
      rw [h,zero_div]
    · rw [localRadialAnnulusDensity,ite_eq_right ht']

theorem localRadialAnnulusDensity_zero_off (n : ℕ) {a b q : ℝ}
    (hab : a<b) (h : q<a ∨ b<q) : localRadialAnnulusDensity n a b q=0 := by
  have he : deriv (localSmoothRamp a b) q=0 := by
    rcases h with h|h
    · have he : localSmoothRamp a b=ᶠ[𝓝 q] fun _=>0 := by
        filter_upwards [Iio_mem_nhds h] with t ht
        exact localSmoothRamp_zero hab ht.le
      exact he.deriv_eq.trans (by simp)
    · have he : localSmoothRamp a b=ᶠ[𝓝 q] fun _=>1 := by
        filter_upwards [Ioi_mem_nhds h] with t ht
        exact localSmoothRamp_one hab ht.le
      exact he.deriv_eq.trans (by simp)
  unfold localRadialAnnulusDensity
  split
  · rw [he,zero_div]
  · rfl

noncomputable def localSphereGreenTest (n : ℕ) (p : E (n+2)) (a b c d : ℝ)
    (y : E (n+2)) : ℝ :=
  localCompactRadialProfile n a b c d (localChordCoordinate p y)

noncomputable def localSphereAnnulusTest (n : ℕ) (p : E (n+2)) (a b : ℝ)
    (y : E (n+2)) : ℝ :=
  localRadialAnnulusDensity n a b (localChordCoordinate p y)

theorem localSphereGreenTest_contDiff (p : E (n+2)) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    ContDiff ℝ ∞ (localSphereGreenTest n p a b c d) :=
  (contDiff_localCompactRadialProfile n ha hab hbc hcd hd).comp (contDiff_localChordCoordinate p)

theorem localSphereGreenTest_roundLaplacian (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    roundLaplacian (localSphereGreenTest n p a b c d) y=
      localSphereAnnulusTest n p c d y-localSphereAnnulusTest n p a b y := by
  unfold localSphereGreenTest localSphereAnnulusTest
  rw [roundLaplacian_localChord p y hp hy _
    (contDiff_localCompactRadialProfile n ha hab hbc hcd hd)]
  exact localCompactRadialProfile_lap_all n ha hab hbc hcd hd

/-- A local distributional identity is explicitly an identity for the
same actual pointwise function on both spherical volume and interface
area. The intended later point evaluation requires continuity on the sphere.
Here the test support is relative to the sphere (not all of ambient space). -/
def localAbsorptionDistribution (μ : Measure (E (n+2))) (γ : ℝ)
    (U : Set (E (n+2))) (Z : E (n+2)→ℝ) : Prop :=
  ∀ φ : E (n+2)→ℝ, ContDiff ℝ ∞ φ →
    tsupport φ ∩ unitSphere n ⊆ U →
    (∫ y,Z y*roundLaplacian φ y ∂sphereVolume n) = γ*∫ y,Z y*φ y ∂μ

/-- The compact radial test applied to the literal distribution. The
nonnegative Green test and both actual annular densities keep the proper
sign of the absorption equation. -/
theorem localAbsorptionDistribution_radial (μ : Measure (E (n+2))) (γ : ℝ)
    (U : Set (E (n+2))) (Z : E (n+2)→ℝ)
    (hD : localAbsorptionDistribution μ γ U Z)
    (p : E (n+2)) (hp : ‖p‖=1) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4)
    (hU : closedBall p (Real.sqrt d) ∩ unitSphere n⊆U) :
    (∫ y,Z y*(localSphereAnnulusTest n p c d y-localSphereAnnulusTest n p a b y) ∂sphereVolume n)=
      γ*∫ y,Z y*localSphereGreenTest n p a b c d y ∂μ := by
  let φ:=localSphereGreenTest n p a b c d
  have hφ:=localSphereGreenTest_contDiff p ha hab hbc hcd hd
  have hSup : tsupport φ ∩ unitSphere n⊆U := by
    intro y hy
    have hyq : localChordCoordinate p y≤d := by
      by_contra! hh
      have hOpen : IsOpen {y : E (n+2)|d<localChordCoordinate p y} :=
        isOpen_lt continuous_const (contDiff_localChordCoordinate p).continuous
      have hN : {y:E (n+2)|d<localChordCoordinate p y}∈𝓝 y := hOpen.mem_nhds hh
      have hZero : φ=ᶠ[𝓝 y] fun _=>0 := by
        filter_upwards [hN] with z hz
        exact localCompactRadialProfile_zero_high n hab hbc hcd (le_of_lt hz)
      exact (notMem_tsupport_iff_eventuallyEq.mpr hZero) hy.1
    have hB : y∈closedBall p (Real.sqrt d) := by
      rw [localChordCoordinate_eq p y hp hy.2,volumeSquaredChord,←dist_eq_norm] at hyq
      exact mem_closedBall.mpr (Real.le_sqrt_of_sq_le hyq)
    exact hU ⟨hB,hy.2⟩
  have h:=hD φ hφ hSup
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2))))
    (isCompact_unitSphere n).measurableSet] with y hy
  rw [localSphereGreenTest_roundLaplacian p y hp hy ha hab hbc hcd hd]

end YauGap.Sampling
