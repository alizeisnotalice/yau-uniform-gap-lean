module

public import YauGap.Rotation.ExponentialRadialGreen
public import YauGap.Rotation.ExponentialSphericalKernel

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric NormedSpace Set Real
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_planar_rotation_radius (y v : F) :
    Continuous (planeRotation y v) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  exact ((exp_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _).subtype_mk _

omit [MeasurableSpace F] [BorelSpace F] in
/-- The scalar Haar profile is measurable in its true spherical distance. -/
theorem measurable_shortHaarKernel_radius {y v : F}
    (μ : Measure (orthogonalStabilizer (0 : F))) (ν : Measure (orthogonalStabilizer y))
    [IsFiniteMeasure ν] {t : ℝ} (hB : MeasurableSet (shortRotationBall F t)) :
    Measurable (shortHaarKernel μ ν v t) := by
  let B : Set (ℝ × orthogonalStabilizer y) :=
    (fun p ↦ planeRotation y v p.1 * stabilizerInclusion y p.2) ⁻¹' shortRotationBall F t
  have hB' : MeasurableSet B := hB.preimage
    (((continuous_planar_rotation_radius y v).measurable.comp measurable_fst).mul
      ((measurable_stabilizerInclusion y).comp measurable_snd))
  exact (measurable_measure_prodMk_left (ν := ν) hB').ennreal_toReal.div_const _

omit [MeasurableSpace F] [BorelSpace F] in
/-- The true Haar kernel is a function of spherical distance at each point.
The value is independent of the fixed unit tangent used to give its radial profile. -/
theorem sphericalShortHaarKernel_eq_radialProfile
    (y x : sphere (0 : F) 1) {v : F} (hv : ‖v‖ = 1)
    (hyv : ⟪(y : F), v⟫_ℝ = 0) {t : ℝ} (hB : MeasurableSet (shortRotationBall F t))
    (μ : Measure (orthogonalStabilizer (0 : F))) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (ν : Measure (orthogonalStabilizer (y : F))) [IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    sphericalShortHaarKernel μ ν v t x =
      shortHaarKernel μ ν v t (sphericalRotationDistance y x) := by
  obtain ⟨hw, hyw⟩ := sphericalPlaneDirection_unit_tangent y hv hyv x
  let w := sphericalPlaneDirection y v x
  have hy := mem_sphere_zero_iff_norm.mp y.property
  obtain ⟨e, he, he'⟩ := exists_isometry_map_orthonormal_pair (LinearIsometryEquiv.refl ℝ F)
    hy hw hyw hy hv hyv
  rw [sphericalShortHaarKernel, sphericalShortFiber_eq]
  change shortHaarKernel μ ν w t (sphericalRotationDistance y x) = _
  exact (shortHaar_conjugacy e he he' hB (measurableSet_shortFiberSection hB)).1

omit [MeasurableSpace F] [BorelSpace F] in
/-- Haar fiber volume yields a locally integrable density for the radial flux,
including the endpoint of the short ball. -/
theorem integrableOn_shortHaarKernel_radialElement {y v : F}
    (μ : Measure (orthogonalStabilizer (0 : F))) (ν : Measure (orthogonalStabilizer y))
    [IsProbabilityMeasure ν] {ω t : ℝ} (hω : 0 ≤ ω) (htπ : t ≤ π / 2)
    (hB : MeasurableSet (shortRotationBall F t)) (n : ℕ) :
    IntegrableOn (fun a ↦ shortHaarKernel μ ν v t a * (ω * Real.sin a ^ n)) (Icc 0 t) := by
  have hkm := measurable_shortHaarKernel_radius (v := v) μ ν hB
  have hfm : Measurable (fun a ↦ shortHaarKernel μ ν v t a * (ω * Real.sin a ^ n)) :=
    hkm.mul (measurable_const.mul (Real.continuous_sin.measurable.pow_const n))
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (isCompact_Icc.measure_ne_top))
    hfm.aestronglyMeasurable (ω / (μ (shortRotationBall F t)).toReal) ?_
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro a ha
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha.1
    (ha.2.trans (htπ.trans (by linarith [Real.pi_pos])))
  have h₀ : 0 ≤ shortHaarKernel μ ν v t a := by unfold shortHaarKernel; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ (mul_nonneg hω (pow_nonneg hsin _)))]
  have hmass : (ν (shortFiberSection y v t a)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : ν univ ≠ ⊤) (measure_mono (subset_univ _))
  calc
    _ ≤ shortHaarKernel μ ν v t a * (ω * 1 ^ n) := by gcongr; exact Real.sin_le_one a
    _ = shortHaarKernel μ ν v t a * ω := by simp
    _ ≤ (1 / (μ (shortRotationBall F t)).toReal) * ω :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmass ENNReal.toReal_nonneg) hω
    _ = _ := by ring

/-- For the actual normalized short Haar kernel, radial integration gives the compact
potential's size, derivative edge weight, and (t^2) weighted volume bound. -/
theorem radialCompactGreen_shortHaarKernel_bounds (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (_b : OrthonormalBasis (Fin (n + 2)) ℝ F) {y w : F}, ‖y‖ = 1 → ‖w‖ = 1 →
        ⟪y, w⟫_ℝ = 0 →
        ∀ {μ : Measure (orthogonalStabilizer (0 : F))}
          [IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν : Measure (orthogonalStabilizer y)} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
          {ω t : ℝ}, 0 < ω → 0 < t → t < δ →
          MeasurableSet (shortRotationBall F t) →
          let K := radialCompactGreen n ω t (shortHaarKernel μ ν w t)
          (∀ l ∈ Ioo 0 t, 0 ≤ K l ∧
            K l ≤ (C / ((n : ℝ) - 1)) * l ^ (1 - (n : ℝ)) ∧
            |deriv K l| ≤ C * edgeWeight n (l / t) / l ^ n) ∧
          (∀ l, t ≤ l → K l = 0) ∧
          (∫⁻ l in Ioo 0 t, ENNReal.ofReal (K l * (ω * Real.sin l ^ n))) ≤
            ENNReal.ofReal ((ω * C / ((n : ℝ) - 1)) * (t ^ 2 / 2)) := by
  obtain ⟨δK, _, CK, _, _, hδK, _, hCK, _, _, hKernel⟩ := shortHaarKernel_uniform n hn
  refine ⟨min δK (π / 2), CK * (π / 2) ^ n, lt_min hδK pi_div_two_pos, by positivity, ?_⟩
  intro F _ _ _ _ _ _ b y w hy hw hyw μ _ _ ν _ _ ω t hω ht hdt hB
  have htπ : t ≤ π / 2 := hdt.le.trans (min_le_right _ _)
  have htδ : t < δK := hdt.trans_le (min_le_left _ _)
  have hInt := integrableOn_shortHaarKernel_radialElement (v := w) μ ν hω.le htπ hB n
  have hk (a : ℝ) (ha : a ∈ Icc 0 t) :
      0 ≤ shortHaarKernel μ ν w t a ∧
        shortHaarKernel μ ν w t a ≤ CK / t ^ (n + 1) * edgeWeight n (a / t) := by
    have h := hKernel b hy hw hyw (μ := μ) (ν := ν) (l := a) ht htδ ha.1
      (ha.2.trans (htπ.trans (by linarith [Real.pi_pos])))
    constructor
    · unfold shortHaarKernel
      positivity
    · exact h.2.1.trans_eq (by ring)
  refine ⟨fun l hl ↦ radialCompactGreen_size_and_deriv n hn hω hCK.le htπ hl.1 hl.2 hInt hk,
    fun l hl ↦ radialCompactGreen_outer n ω t _ hl, ?_⟩
  exact (radialCompactGreen_mass_le n hn hω hCK.le ht htπ hInt hk).trans_eq
    (congrArg ENNReal.ofReal (by ring))

end

end YauGap.Rotation
