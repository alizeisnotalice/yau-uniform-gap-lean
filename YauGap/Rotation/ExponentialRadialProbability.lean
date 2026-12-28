module

public import YauGap.Rotation.ExponentialRadialProfile
public import YauGap.Rotation.ExponentialRadialWeak
public import YauGap.Rotation.ExponentialSphereRadialMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Real Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The spherical radial Jacobian's coefficient for probability surface measure. -/
def sphericalRadialAreaRatio (n : ℕ) : ℝ :=
  (transverseSphereArea n / (volume : Measure F).toSphere univ).toReal

variable {F}

omit [CompleteSpace F] in
private theorem transverseSphereArea_nonzero (n : ℕ) : transverseSphereArea n ≠ 0 :=
  measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))

private theorem transverseSphereArea_ne_top (n : ℕ) : transverseSphereArea n ≠ ⊤ :=
  measure_ne_top ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) univ

omit [CompleteSpace F] in
/-- The radial area ratio is positive in each nontrivial Euclidean dimension. -/
theorem sphericalRadialAreaRatio_pos [Nontrivial F] (n : ℕ) :
    0 < sphericalRadialAreaRatio F n := by
  have hS₀ := measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure F))
  have hS := measure_ne_top (volume : Measure F).toSphere univ
  rw [sphericalRadialAreaRatio, ENNReal.toReal_div]
  exact div_pos (ENNReal.toReal_pos (transverseSphereArea_nonzero n) (transverseSphereArea_ne_top n))
    (ENNReal.toReal_pos hS₀ hS)

omit [CompleteSpace F] in
/-- Exact radial integration for the probability measure used by Haar disintegration. -/
theorem lintegral_sphericalProbability_angle [Nontrivial F]
    (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : sphere (0 : F) 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : sphere (0 : F) 1, f (sphericalRotationDistance y x) ∂sphericalProbability F) =
      ENNReal.ofReal (sphericalRadialAreaRatio F n) *
        ∫⁻ a in Ioo 0 π, ENNReal.ofReal (Real.sin a ^ n) * f a := by
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hS₀ := measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure F))
  unfold sphericalProbability sphericalRotationDistance
  rw [lintegral_smul_measure, lintegral_toSphere_angle F n b hy hf]
  rw [sphericalRadialAreaRatio, ENNReal.ofReal_toReal
    (ENNReal.div_ne_top (transverseSphereArea_ne_top n) hS₀), smul_eq_mul, div_eq_mul_inv, ← mul_assoc]
  rw [mul_comm (transverseSphereArea n)]

/-- The real radial density obtained from the normalized short Haar law has unit
mass in the compact support interval and gives the radial weak Green equation. -/
theorem shortHaarKernel_radial_weak (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (_b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : sphere (0 : F) 1) {v : F},
        ‖v‖ = 1 → ⟪(y : F), v⟫_ℝ = 0 →
        ∀ {μ : Measure (orthogonalStabilizer (0 : F))}
          [IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
          {t : ℝ}, 0 < t → t < δ →
          let k := shortHaarKernel μ ν v t
          let ω := sphericalRadialAreaRatio F n
          let K := radialCompactGreen n ω t k
          (∫ a in 0..t, k a * (ω * Real.sin a ^ n)) = 1 ∧
          ∀ {φ : ℝ → ℝ}, AbsolutelyContinuousOnInterval φ 0 t →
            (∫ a in Ioo 0 t, (deriv K a * (ω * Real.sin a ^ n)) * deriv φ a) =
              φ 0 - ∫ a in 0..t, (k a * (ω * Real.sin a ^ n)) * φ a := by
  let H := EuclideanSpace ℝ (Fin (n + 2))
  let b₀ := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let μ₀ := compactHaarProbability (orthogonalStabilizer (0 : H))
  obtain ⟨δB, m, _, hδB, hm, _, hBall⟩ := shortRotationBall_haar_mass n b₀ (μ := μ₀)
  obtain ⟨δK, _, _, _, _, hδK, _, _, _, _, hK⟩ := shortHaarKernel_uniform n hn
  let δ := min δK (min δB (π / 2))
  refine ⟨δ, lt_min hδK (lt_min hδB pi_div_two_pos), ?_⟩
  intro F _ _ _ _ _ _ b y v hv hyv μ _ _ ν _ _ t ht hδ
  have htπ : t < π / 2 := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htB : t < δB := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htK : t < δK := hδ.trans_le (min_le_left _ _)
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have : Nontrivial F := ⟨⟨y, 0, by
    intro hz
    have hh := congrArg norm hz
    simp [hy] at hh⟩⟩
  have hbase := hBall t ht htB
  let e := b.repr
  let J := stabilizerConjugacy e e.map_zero
  have hJ := stabilizerConjugacy_measurePreserving e e.map_zero (μ := μ) (ν := μ₀)
  have hPre : J ⁻¹' shortRotationBall H t = shortRotationBall F t :=
    shortRotationBall_conjugacy_preimage e t
  have hB : MeasurableSet (shortRotationBall F t) := hPre ▸ hbase.1.preimage hJ.measurable
  have hB₀ : μ (shortRotationBall F t) ≠ 0 := by
    rw [← hPre, hJ.measure_preimage hbase.1.nullMeasurableSet]
    intro hz
    have hlow := hbase.2.1
    rw [hz, ENNReal.toReal_zero] at hlow
    exact (not_le_of_gt (mul_pos hm (pow_pos ht _))) hlow
  let k := shortHaarKernel μ ν v t
  let ω := sphericalRadialAreaRatio F n
  have hω : 0 < ω := sphericalRadialAreaRatio_pos n
  have hkm : Measurable k := measurable_shortHaarKernel_radius (v := v) μ ν hB
  have hk₀ (a : ℝ) : 0 ≤ k a := by
    dsimp only [k, shortHaarKernel]
    positivity
  have hkzero (a : ℝ) (hat : t ≤ a) (haπ : a ≤ π) : k a = 0 := by
    have h := hK b hy hv hyv (μ := μ) (ν := ν) ht htK (ht.le.trans hat) haπ
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < (n : ℝ) * (n + 1) / 4 := by positivity
    have hwz : edgeWeight n (a / t) = 0 := by
      rw [edgeWeight, max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr hat)), Real.zero_rpow hp.ne']
    exact le_antisymm (h.2.1.trans_eq (by rw [hwz, zero_div, mul_zero])) (hk₀ a)
  have : IsMulRightInvariant μ := by
    constructor
    intro g
    let G := orthogonalStabilizer (0 : F)
    let U : TopologicalSpace.PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
    let μ' := Measure.map (· * g) μ
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff (measurable_id.mul_const g).aemeasurable).mpr inferInstance
    have hμ' : haarMeasure U = μ' := (haarMeasure_eq_iff U μ').mpr measure_univ
    have hμ : haarMeasure U = μ := (haarMeasure_eq_iff U μ).mpr measure_univ
    exact hμ'.symm.trans hμ
  have hProb := lintegral_sphericalShortHaarKernel y hv hyv (μ := μ) (ν := ν) hB hB₀
    (f := fun _ ↦ 1) measurable_const
  simp only [setLIntegral_const, one_mul] at hProb
  rw [ENNReal.div_self hB₀ (measure_ne_top _ _)] at hProb
  simp_rw [sphericalShortHaarKernel_eq_radialProfile y _ hv hyv hB μ ν] at hProb
  rw [lintegral_sphericalProbability_angle n b y (f := fun a ↦ ENNReal.ofReal (k a))
    hkm.ennreal_ofReal] at hProb
  let Q := fun a : ℝ ↦ ENNReal.ofReal (Real.sin a ^ n) * ENNReal.ofReal (k a)
  have hQ : Measurable Q := (Real.continuous_sin.pow n).measurable.ennreal_ofReal.mul hkm.ennreal_ofReal
  have hRestrict : (∫⁻ a in Ioo 0 π, Q a) = ∫⁻ a in Ioo 0 t, Q a := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ Ioo 0 t
    · have haπ : a ∈ Ioo (0 : ℝ) π := ⟨ha.1, ha.2.trans (htπ.trans (by linarith [pi_pos]))⟩
      rw [indicator_of_mem haπ, indicator_of_mem ha]
    · rw [indicator_of_notMem ha]
      by_cases ha' : a ∈ Ioo 0 π
      · have hat : t ≤ a := le_of_not_gt (fun hh ↦ ha ⟨ha'.1, hh⟩)
        rw [indicator_of_mem ha']
        simp [Q, hkzero a hat ha'.2.le]
      · rw [indicator_of_notMem ha']
  have hP : (∫⁻ a in Ioo 0 t, ENNReal.ofReal (k a * (ω * Real.sin a ^ n))) = 1 := by
    refine (show _ = ENNReal.ofReal ω * ∫⁻ a in Ioo 0 t, Q a from ?_).trans ?_
    · rw [← lintegral_const_mul _ hQ]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change ENNReal.ofReal (k a * (ω * Real.sin a ^ n)) = ENNReal.ofReal ω * Q a
      rw [ENNReal.ofReal_mul (hk₀ a), ENNReal.ofReal_mul hω.le]
      unfold Q
      ac_rfl
    · rw [← hRestrict]
      exact hProb.symm
  have hInt : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t) :=
    integrableOn_shortHaarKernel_radialElement (v := v) μ ν hω.le htπ.le hB n
  have hNN : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun a ↦ k a * (ω * Real.sin a ^ n)) :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun a ha ↦ mul_nonneg (hk₀ a)
      (mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha.1.le
        (ha.2.le.trans (htπ.le.trans (by linarith [pi_pos])))) _)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.mono_set Ioo_subset_Icc_self) hNN] at hP
  have hMass := congrArg ENNReal.toReal hP
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNN), ENNReal.toReal_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le] at hMass
  exact ⟨hMass, fun hφ ↦ radialCompactGreen_weak_probability n hω ht htπ.le hInt hφ hMass⟩

end

end YauGap.Rotation
