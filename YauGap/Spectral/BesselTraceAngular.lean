module

public import Mathlib.Analysis.Real.Pi.Bounds
public import YauGap.Spectral.NormalChainChord
public import YauGap.Spectral.NormalChainMeasureOrder
public import YauGap.Spectral.NormalChainRadialTest
public import YauGap.Spectral.NormalChainRelativeCover
public import YauGap.Spectral.NormalChainStieltjes

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fixed unit sphere carries its chord metric. Angular distances are
handled by an explicit radius map. -/
abbrev BesselTraceSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

noncomputable def besselTraceAngularRadius (x y : BesselTraceSphere E) : ℝ :=
  Real.arccos ⟪(x : E), (y : E)⟫_ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bessel_trace_angular_radius_continuous (x : BesselTraceSphere E) :
    Continuous (besselTraceAngularRadius x) :=
  Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)

/-- The pushforward is taken with respect to genuine real angular radii. -/
noncomputable def besselTraceRadialPush (η : Measure (BesselTraceSphere E))
    (x : BesselTraceSphere E) : Measure ℝ := Measure.map (besselTraceAngularRadius x) η

instance besselTraceRadialPush_finite (η : Measure (BesselTraceSphere E)) [IsFiniteMeasure η]
    (x : BesselTraceSphere E) : IsFiniteMeasure (besselTraceRadialPush η x) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map (besselTraceAngularRadius x) η))

omit [FiniteDimensional ℝ E] in
theorem bessel_trace_radial_push_univ (η : Measure (BesselTraceSphere E))
    (x : BesselTraceSphere E) : besselTraceRadialPush η x univ = η univ := by
  rw [besselTraceRadialPush, Measure.map_apply (bessel_trace_angular_radius_continuous x).measurable
    MeasurableSet.univ, preimage_univ]

omit [FiniteDimensional ℝ E] in
theorem bessel_trace_radial_push_nonnegative (η : Measure (BesselTraceSphere E))
    (x : BesselTraceSphere E) : ∀ᵐ t ∂besselTraceRadialPush η x, 0 ≤ t := by
  change ∀ᵐ t ∂Measure.map (besselTraceAngularRadius x) η, 0 ≤ t
  rw [ae_map_iff (bessel_trace_angular_radius_continuous x).measurable.aemeasurable
    (isClosed_Ici (a := (0 : ℝ))).measurableSet]
  exact ae_of_all _ fun y => Real.arccos_nonneg _

omit [FiniteDimensional ℝ E] in
theorem bessel_trace_radial_push_chord (η : Measure (BesselTraceSphere E))
    (x : BesselTraceSphere E) {t : ℝ} (ht : 0 ≤ t) (hπ : t ≤ Real.pi) :
    besselTraceRadialPush η x (Iio t) = η (ball x (2 * Real.sin (t / 2))) := by
  rw [besselTraceRadialPush, Measure.map_apply (bessel_trace_angular_radius_continuous x).measurable
    measurableSet_Iio]
  exact congrArg η (normal_chain_angular_ball_eq_chord_ball x t ht hπ)

/-- The scalar radial components of a tensor distribution, with the
original unsimplified radial vector-test identity. These components
must be supplied by the geometric distributional divergence of the tensor. -/
structure BesselTraceRadialDistribution (η ξ : Measure (BesselTraceSphere E))
    (n : ℕ) (x : BesselTraceSphere E) where
  directional : Measure ℝ
  directional_le : directional ≤ besselTraceRadialPush η x
  divergence : SignedMeasure ℝ
  divergence_le : divergence.variation ≤ besselTraceRadialPush ξ x
  test_eq : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Ioo 0 (Real.pi / 2) →
    (n : ℝ) * (∫ r, Real.cos r * normalChainRadialCutoff b r ∂besselTraceRadialPush η x) -
      (∫ r, Real.sin r * b r ∂directional) =
        -(∫ᵛ r, Real.sin r * normalChainRadialCutoff b r ∂•divergence)

omit [FiniteDimensional ℝ E] in
/-- The radial distribution test implies the positive angular measure
inequality. The open-ball cumulative convention is used throughout. -/
theorem bessel_trace_radial_distribution_order (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (n : ℕ) (x : BesselTraceSphere E)
    (D : BesselTraceRadialDistribution η ξ n x) {a b : ℝ} (ha : 0 < a) (hb : b ≤ Real.pi / 2) :
    let ν := besselTraceRadialPush η x
    let ζ := besselTraceRadialPush ξ x
    (volume.restrict (Ico a b)).withDensity
        (fun t => ENNReal.ofReal ((n : ℝ) * Real.cos t * radialCumulative ν t)) ≤
      (ν.restrict (Ico a b)).withDensity (fun t => ENNReal.ofReal (Real.sin t)) +
        (volume.restrict (Ico a b)).withDensity
          (fun t => ENNReal.ofReal (Real.sin t * radialCumulative ζ t)) := by
  let ν := besselTraceRadialPush η x
  let ζ := besselTraceRadialPush ξ x
  let : IsFiniteMeasure D.directional := isFiniteMeasure_of_le _ D.directional_le
  have hν := bessel_trace_radial_push_nonnegative η x
  have hζ := bessel_trace_radial_push_nonnegative ξ x
  apply normal_chain_radial_measure_order_of_smooth_tests ν ζ n _ ha hb
  intro ψ hψ hψS hψB
  have hs : Function.support ψ ⊆ Ioo 0 (Real.pi / 2) := (subset_tsupport ψ).trans hψS
  have hPos (t : ℝ) : 0 ≤ ψ t := (hψB t).1
  have hB (t : ℝ) : |ψ t| ≤ 1 := by rw [abs_of_nonneg (hPos t)]; exact (hψB t).2
  have hDivBound := normal_chain_radial_signed_divergence_bound ζ D.divergence
    D.divergence_le hζ ψ hψ.continuous hPos hs 1 zero_le_one hB
  have hTest := normal_chain_radial_distribution_test ν D.directional ζ D.directional_le n ψ
    hψ.continuous.measurable ⟨1, zero_le_one, hB⟩ hPos hs hν hζ _ (D.test_eq ψ hψ hψS)
    ((neg_le_abs _).trans hDivBound)
  have hMass : (∫ t in Ioo 0 (Real.pi / 2), Real.sin t * ψ t ∂ν) =
      ∫ t, Real.sin t * ψ t ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [Function.notMem_support.mp (fun h => ht (hs h)), mul_zero]
  have hLeft : (∫ t in Ioo 0 (Real.pi / 2), ((n : ℝ) * Real.cos t * ν.real (Iio t)) * ψ t) =
      (n : ℝ) * (∫ t in Ioo 0 (Real.pi / 2), ψ t * (Real.cos t * ν.real (Iio t))) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have hRight : (∫ t in Ioo 0 (Real.pi / 2), (Real.sin t * ζ.real (Iio t)) * ψ t) =
      ∫ t in Ioo 0 (Real.pi / 2), ψ t * (Real.sin t * ζ.real (Iio t)) :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  rw [hLeft, hMass, hRight]
  exact hTest

omit [FiniteDimensional ℝ E] in
/-- A center retained by the chord-ball exceptional-set removal obeys
the relative divergence bound at all angular radii up to one. -/
theorem bessel_trace_good_angular_center (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (A : ℝ) (hA : 0 ≤ A) (x : BesselTraceSphere E)
    (hx : x ∉ normalChainBadCenters η ξ (ENNReal.ofReal A) (2 * Real.sin (1 / 2)))
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    radialCumulative (besselTraceRadialPush ξ x) t ≤ A * radialCumulative (besselTraceRadialPush η x) t := by
  have htπ : t ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hHalf : 0 < t / 2 := div_pos ht (by norm_num)
  have hRadius : 0 < 2 * Real.sin (t / 2) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hHalf (by linarith [Real.pi_gt_three]))
  have hCap : 2 * Real.sin (t / 2) ≤ 2 * Real.sin (1 / 2) := by
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) (by norm_num)
    all_goals linarith [Real.pi_gt_three]
  have hOrd : ξ (ball x (2 * Real.sin (t / 2))) ≤
      ENNReal.ofReal A * η (ball x (2 * Real.sin (t / 2))) :=
    le_of_not_gt fun h => hx ⟨_, hRadius, hCap, h⟩
  rw [radialCumulative, radialCumulative, measureReal_def, measureReal_def,
    bessel_trace_radial_push_chord ξ x ht.le htπ, bessel_trace_radial_push_chord η x ht.le htπ]
  have hFin : ENNReal.ofReal A * η (ball x (2 * Real.sin (t / 2))) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top η _)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono hFin hOrd

end YauGap.Spectral
