module

public import YauGap.Sampling.LocalSphereRadialLaplacian

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge
open Filter Set MeasureTheory
open scoped ContDiff Topology Interval

noncomputable def localSmoothRamp (a b q : ℝ) : ℝ :=
  Real.smoothTransition ((q-a)/(b-a))

theorem contDiff_localSmoothRamp (a b : ℝ) : ContDiff ℝ ∞ (localSmoothRamp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem localSmoothRamp_zero {a b q : ℝ} (hab : a<b) (hq : q≤a) :
    localSmoothRamp a b q=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_pos.mpr hab).le)

theorem localSmoothRamp_one {a b q : ℝ} (hab : a<b) (hq : b≤q) :
    localSmoothRamp a b q=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith))

theorem localSmoothRamp_nonneg (a b q : ℝ) : 0≤localSmoothRamp a b q :=
  Real.smoothTransition.nonneg _

theorem localSmoothRamp_le_one (a b q : ℝ) : localSmoothRamp a b q≤1 :=
  Real.smoothTransition.le_one _

theorem localSmoothRamp_monotone {a b : ℝ} (hab : a<b) : Monotone (localSmoothRamp a b) :=
  fun _ _ h=>Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_pos.mpr hab).le)

theorem localSmoothRamp_deriv_nonneg {a b : ℝ} (hab : a<b) (q : ℝ) :
    0≤deriv (localSmoothRamp a b) q :=
  (localSmoothRamp_monotone hab).deriv_nonneg

/-- Flux of a positive compact Green test transferring the smaller
annular averaging density to the larger. -/
noncomputable def localCompactRadialFlux (n : ℕ) (a b c d q : ℝ) : ℝ :=
  if q∈Ioo 0 4 then (localSmoothRamp a b q-localSmoothRamp c d q)/localChordFluxWeight n q else 0

theorem localCompactRadialFlux_zero_low (n : ℕ) {a b c d q : ℝ}
    (hab : a<b) (hbc : b≤c) (hcd : c<d) (hq : q≤a) :
    localCompactRadialFlux n a b c d q=0 := by
  unfold localCompactRadialFlux
  split
  · rw [localSmoothRamp_zero hab hq,localSmoothRamp_zero hcd (by linarith),sub_self,zero_div]
  · rfl

theorem localCompactRadialFlux_zero_high (n : ℕ) {a b c d q : ℝ}
    (hab : a<b) (hbc : b≤c) (hcd : c<d) (hq : d≤q) :
    localCompactRadialFlux n a b c d q=0 := by
  unfold localCompactRadialFlux
  split
  · rw [localSmoothRamp_one hab (by linarith),localSmoothRamp_one hcd hq,sub_self,zero_div]
  · rfl

theorem localCompactRadialFlux_nonneg (n : ℕ) {a b c d : ℝ}
    (hab : a<b) (hbc : b≤c) (hcd : c<d) (q : ℝ) :
    0≤localCompactRadialFlux n a b c d q := by
  unfold localCompactRadialFlux
  split
  · apply div_nonneg _ (localChordFluxWeight_pos n ‹q∈Ioo 0 4›).le
    by_cases hq : q≤c
    · rw [localSmoothRamp_zero hcd hq,sub_zero]
      exact localSmoothRamp_nonneg _ _ _
    · rw [localSmoothRamp_one hab (hbc.trans (le_of_not_ge hq))]
      exact sub_nonneg.mpr (localSmoothRamp_le_one _ _ _)
  · exact le_rfl

theorem contDiff_localCompactRadialFlux (n : ℕ) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    ContDiff ℝ ∞ (localCompactRadialFlux n a b c d) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q∈Ioo 0 4
  · have hW : ContDiffAt ℝ ∞ (localChordFluxWeight n) q := by
      unfold localChordFluxWeight
      exact (Real.contDiffAt_rpow_const_of_ne
        (mul_pos hq.1 (sub_pos.mpr hq.2)).ne').comp q
        (contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id))
    have h := ((contDiff_localSmoothRamp a b).sub (contDiff_localSmoothRamp c d)).contDiffAt.div
      hW (localChordFluxWeight_pos n hq).ne'
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    rw [localCompactRadialFlux,ite_eq_left hx];rfl
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    by_cases hq₀ : q≤0
    · filter_upwards [Iio_mem_nhds (hq₀.trans_lt ha)] with x hx
      exact localCompactRadialFlux_zero_low n hab hbc hcd hx.le
    · have hq₄ : 4≤q := le_of_not_gt (fun h=>hq ⟨lt_of_not_ge hq₀,h⟩)
      filter_upwards [Ioi_mem_nhds (hd.trans_le hq₄)] with x hx
      exact localCompactRadialFlux_zero_high n hab hbc hcd hx.le

/-- Actual nonnegative compact radial scalar Green test, constant near
zero and zero outside the outer radius. -/
noncomputable def localCompactRadialProfile (n : ℕ) (a b c d q : ℝ) : ℝ :=
  ∫ t in q..d, localCompactRadialFlux n a b c d t

theorem localCompactRadialProfile_hasDerivAt (n : ℕ) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) (q : ℝ) :
    HasDerivAt (localCompactRadialProfile n a b c d) (-localCompactRadialFlux n a b c d q) q := by
  have hC := (contDiff_localCompactRadialFlux n ha hab hbc hcd hd).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hC.intervalIntegrable _ _)
    (hC.stronglyMeasurableAtFilter _ _) hC.continuousAt

theorem contDiff_localCompactRadialProfile (n : ℕ) {a b c d : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) :
    ContDiff ℝ ∞ (localCompactRadialProfile n a b c d) := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun q=>(localCompactRadialProfile_hasDerivAt n ha hab hbc hcd hd q).differentiableAt,?_⟩
  rw [show deriv (localCompactRadialProfile n a b c d)=
    -localCompactRadialFlux n a b c d from funext fun q=>
      (localCompactRadialProfile_hasDerivAt n ha hab hbc hcd hd q).deriv]
  exact (contDiff_localCompactRadialFlux n ha hab hbc hcd hd).neg

theorem localCompactRadialProfile_zero_high (n : ℕ) {a b c d q : ℝ}
    (hab : a<b) (hbc : b≤c) (hcd : c<d) (hq : d≤q) :
    localCompactRadialProfile n a b c d q=0 := by
  unfold localCompactRadialProfile
  rw [intervalIntegral.integral_symm]
  have hZero : (∫ t in d..q,localCompactRadialFlux n a b c d t)=0 := by
    rw [intervalIntegral.integral_of_le hq]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht=>localCompactRadialFlux_zero_high n hab hbc hcd ht.1.le)
  rw [hZero,neg_zero]

theorem localCompactRadialProfile_nonneg (n : ℕ) {a b c d : ℝ}
    (hab : a<b) (hbc : b≤c) (hcd : c<d) (q : ℝ) :
    0≤localCompactRadialProfile n a b c d q := by
  rcases le_total q d with h|h
  · exact intervalIntegral.integral_nonneg h (fun _ _=>localCompactRadialFlux_nonneg n hab hbc hcd _)
  · rw [localCompactRadialProfile_zero_high n hab hbc hcd h]

/-- Actual averaging densities. They are supported on the corresponding
annuli; the apparent poles are excluded in the scalar definition. -/
noncomputable def localRadialAnnulusDensity (n : ℕ) (a b q : ℝ) : ℝ :=
  if q∈Ioo 0 4 then deriv (localSmoothRamp a b) q/localChordWeight n q else 0

theorem localRadialAnnulusDensity_nonneg (n : ℕ) {a b : ℝ} (hab : a<b) (q : ℝ) :
    0≤localRadialAnnulusDensity n a b q := by
  unfold localRadialAnnulusDensity
  split
  · exact div_nonneg (localSmoothRamp_deriv_nonneg hab _) (localChordWeight_pos n ‹q∈Ioo 0 4›).le
  · exact le_rfl

/-- The exact compact Green test identity on the interior squared-chord
range. The hand-built flux yields the actual difference of annular
averaging densities. -/
theorem localCompactRadialProfile_lap (n : ℕ) {a b c d q : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b≤c) (hcd : c<d) (hd : d<4) (hq : q∈Ioo 0 4) :
    let f := localCompactRadialProfile n a b c d
    q*(4-q)*deriv (deriv f) q + ((n:ℝ)+1)*(2-q)*deriv f q =
      localRadialAnnulusDensity n c d q - localRadialAnnulusDensity n a b q := by
  let f:=localCompactRadialProfile n a b c d
  have hEq : (fun t=>localChordFluxWeight n t*deriv f t)=ᶠ[𝓝 q]
      (fun t=>localSmoothRamp c d t-localSmoothRamp a b t) := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with t ht
    rw [(localCompactRadialProfile_hasDerivAt n ha hab hbc hcd hd t).deriv,
      localCompactRadialFlux,ite_eq_left ht]
    field_simp [(localChordFluxWeight_pos n ht).ne']
    ring
  have hD := hEq.fderiv_eq (𝕜:=ℝ)
  have hDer : deriv (fun t=>localChordFluxWeight n t*deriv f t) q=
      deriv (fun t=>localSmoothRamp c d t-localSmoothRamp a b t) q := by
    exact hEq.deriv_eq
  rw [localChord_radial_flux_identity n hq f (contDiff_localCompactRadialProfile n ha hab hbc hcd hd),
    (((contDiff_localSmoothRamp c d).differentiable (by simp) q).hasDerivAt.fun_sub
      ((contDiff_localSmoothRamp a b).differentiable (by simp) q).hasDerivAt).deriv] at hDer
  dsimp only
  rw [localRadialAnnulusDensity,localRadialAnnulusDensity,ite_eq_left hq,ite_eq_left hq,
    ←sub_div]
  exact (eq_div_iff (localChordWeight_pos n hq).ne').2 (by linarith [hDer])

end YauGap.Sampling
