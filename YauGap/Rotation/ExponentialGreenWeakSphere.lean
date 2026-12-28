module

public import YauGap.Rotation.ExponentialMeridianIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set Real Filter
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Rotation

open YauGap.Geometry

noncomputable section

private theorem radialCompactGreen_hasDerivAt_exterior (n : ℕ) (ω : ℝ)
    {t a : ℝ} (k : ℝ → ℝ) (ha : t < a) :
    HasDerivAt (radialCompactGreen n ω t k) 0 a := by
  apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with b hb
  exact radialCompactGreen_outer n ω t k (le_of_lt hb)

private theorem radialCompactGreen_hasDerivAt_positive (n : ℕ) {ω t a : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 < t) (htπ : t ≤ π / 2) (ha : 0 < a)
    (hkint : IntegrableOn (fun b ↦ k b * (ω * Real.sin b ^ n)) (Icc 0 t)) :
    HasDerivAt (radialCompactGreen n ω t k) (deriv (radialCompactGreen n ω t k) a) a := by
  rcases lt_trichotomy a t with h | rfl | h
  · have hh := radialCompactGreen_hasDerivAt n hω htπ ha h hkint
    rw [hh.deriv]
    exact hh
  · have hh := radialCompactGreen_hasDerivAt_outerEdge n hω ht htπ hkint
    rw [hh.deriv]
    exact hh
  · have hh := radialCompactGreen_hasDerivAt_exterior n ω k h
    rw [hh.deriv]
    exact hh

private theorem integral_Ioo_eq_of_zero_tail (f : ℝ → ℝ) {t b : ℝ} (htb : t < b)
    (h : ∀ a ∈ Ioo 0 b, t ≤ a → f a = 0) :
    ∫ a in Ioo 0 b, f a = ∫ a in Ioo 0 t, f a := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  by_cases ha : a ∈ Ioo 0 t
  · have hb : a ∈ Ioo 0 b := ⟨ha.1, ha.2.trans htb⟩
    rw [indicator_of_mem ha, indicator_of_mem hb]
  · rw [indicator_of_notMem ha]
    by_cases hb : a ∈ Ioo 0 b
    · rw [indicator_of_mem hb, h a hb (le_of_not_gt (fun hx ↦ ha ⟨hb.1, hx⟩))]
    · rw [indicator_of_notMem hb]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

local notation "S" => sphere (0 : F) 1
local notation "T" y => (ℝ ∙ (y : F))ᗮ
local notation "ST" y => sphere (0 : T y) 1

omit [Nontrivial F] in
private theorem measurable_sphereProjectedGradient_any (f : F → ℝ) :
    Measurable (sphereProjectedGradient f) := by
  have hg : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.continuous.measurable.comp
      (measurable_fderiv ℝ f)
  have hi : Continuous (fun p : F × F ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact hg.sub ((hi.measurable.comp (hg.prodMk measurable_id)).smul measurable_id)

/-- The compact radial Green construction satisfies the spherical weak equation
against every smooth ambient test, with the actual projected gradients. -/
theorem sphericalCompactGreen_weak_of_radial
    (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {k : ℝ → ℝ} (hk : Measurable k) {t C : ℝ} (ht : 0 < t) (htπ : t ≤ π / 2)
    (hkBd : ∀ a ∈ Icc 0 π, 0 ≤ k a ∧ k a ≤ C)
    (hkZero : ∀ a ∈ Icc t π, k a = 0)
    (hMass : ∫ a in 0..t, k a * (sphericalRadialAreaRatio F n * Real.sin a ^ n) = 1)
    {φ : F → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let K := radialCompactGreen n (sphericalRadialAreaRatio F n) t k
    let U := fun x : F ↦ K (Real.arccos ⟪(y : F), x⟫_ℝ)
    (∫ x : S, ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ
      ∂sphericalProbability F) =
        φ y - ∫ x : S, k (sphericalRotationDistance y x) * φ x ∂sphericalProbability F := by
  let ω := sphericalRadialAreaRatio F n
  let K := radialCompactGreen n ω t k
  let U := fun x : F ↦ K (Real.arccos ⟪(y : F), x⟫_ℝ)
  let g : S → ℝ := fun x ↦ ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ
  let h : S → ℝ := fun x ↦ k (sphericalRotationDistance y x) * φ x
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  let M := meridianProductVolume y
  let P := fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2
  let f (w : ST y) := fun a ↦ φ (planarArc (y : F) (w : T y) a)
  have hω : 0 < ω := sphericalRadialAreaRatio_pos n
  have htπ' : t < π := htπ.trans_lt (by linarith [pi_pos])
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hC : 0 ≤ C := (hkBd 0 ⟨le_rfl, pi_pos.le⟩).1.trans (hkBd 0 ⟨le_rfl, pi_pos.le⟩).2
  have hd : Measurable d :=
    (continuous_const.mul (Real.continuous_sin.pow _)).measurable
  have hd_nonneg (a : ℝ) (ha : a ∈ Icc 0 π) : 0 ≤ d a :=
    mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ha) _)
  have hkInt : IntegrableOn (fun a ↦ k a * d a) (Icc 0 t) := by
    refine IntegrableOn.of_bound (isCompact_Icc.measure_lt_top)
      (hk.mul hd).aestronglyMeasurable (C * ω) ?_
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro a ha
    have haπ : a ∈ Icc 0 π := ⟨ha.1, ha.2.trans htπ'.le⟩
    have hb := hkBd a haπ
    have hdB : d a ≤ ω := by
      simpa only [d, one_pow, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc haπ)
          (Real.sin_le_one a) n) hω.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (hd_nonneg a haπ))]
    exact mul_le_mul hb.2 hdB (hd_nonneg a haπ) hC
  have hRInt : IntervalIntegrable (fun a ↦ k a * d a) volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rwa [uIcc_of_le ht.le]
  have htailBD (a : ℝ) (ha : a ∈ Icc 0 t) :
      0 ≤ radialRotationTail n ω t k a ∧ radialRotationTail n ω t k a ≤ 1 := by
    have hp (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ k u * d u := by
      have huπ : u ∈ Icc 0 π := ⟨hu.1, hu.2.trans htπ'.le⟩
      exact mul_nonneg (hkBd u huπ).1 (hd_nonneg u huπ)
    constructor
    · exact intervalIntegral.integral_nonneg ha.2
        (fun q hq ↦ hp q ⟨ha.1.trans hq.1, hq.2⟩)
    · have hLe := intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun q hq ↦ hp q ⟨hq.1.le, hq.2⟩)) hRInt
      exact hLe.trans_eq hMass
  have hD (a : ℝ) (ha : a ∈ Ioo 0 π) : |deriv K a * d a| ≤ 1 := by
    rcases lt_trichotomy a t with hlt | rfl | hgt
    · have hh := radialCompactGreen_hasDerivAt n hω htπ ha.1 hlt hkInt
      have hs : 0 < d a := mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)
      change |deriv (radialCompactGreen n ω t k) a * d a| ≤ _
      rw [hh.deriv]
      change |-(radialRotationTail n ω t k a / d a) * d a| ≤ _
      rw [neg_mul, div_mul_cancel₀ _ hs.ne', abs_neg,
        abs_of_nonneg (htailBD a ⟨ha.1.le, hlt.le⟩).1]
      exact (htailBD a ⟨ha.1.le, hlt.le⟩).2
    · change |deriv (radialCompactGreen n ω a k) a * d a| ≤ _
      rw [(radialCompactGreen_hasDerivAt_outerEdge n hω ht htπ hkInt).deriv]
      norm_num
    · change |deriv (radialCompactGreen n ω t k) a * d a| ≤ _
      rw [(radialCompactGreen_hasDerivAt_exterior n ω k hgt).deriv]
      norm_num
  have hP : Measurable P := (continuous_meridianSpherePoint y).measurable
  have hi : Continuous (fun p : F × F ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  have hg : Measurable g := hi.measurable.comp
    (((measurable_sphereProjectedGradient_any U).comp measurable_subtypeVal).prodMk
      ((measurable_sphereProjectedGradient_any φ).comp measurable_subtypeVal))
  have hDist : Measurable (sphericalRotationDistance y) :=
    (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable
  have hh : Measurable h := (hk.comp hDist).mul (hφ.continuous.measurable.comp measurable_subtypeVal)
  have hz : Nontrivial (T y) := by
    let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
    refine ⟨⟨z, 0, ?_⟩⟩
    intro hz
    have hn := congrArg norm hz
    change ‖v‖ = ‖(0 : T y)‖ at hn
    simp [hv] at hn
  have : IsFiniteMeasure M := meridianProductVolume_isFinite y
  have hgeo (a : ℝ) (w : ST y) (ha : a ∈ Ioo 0 π) :
      g (meridianSpherePoint y a w) = deriv K a * deriv (f w) a := by
    have hw : ‖((w : T y) : F)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : T y).property
    exact inner_sphericalGradient_radial_meridian hy hw hyw ha
      (radialCompactGreen_hasDerivAt_positive n hω ht htπ ha.1 hkInt)
      (hφ.differentiable (by decide) _)
  have hvalue (a : ℝ) (w : ST y) (ha : a ∈ Ioo 0 π) :
      h (meridianSpherePoint y a w) = k a * f w a := by
    have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : T y).property
    change k (Real.arccos ⟪(y : F), planarArc (y : F) (w : T y) a⟫_ℝ) * _ = _
    rw [arccos_inner_planarArc hy hyw ⟨ha.1.le, ha.2.le⟩]
    rfl
  obtain ⟨M₁, hM₁⟩ := (isCompact_sphere (0 : F) 1).bddAbove_image
    (f := fun z ↦ ‖fderiv ℝ φ z‖) ((hφ.continuous_fderiv (by decide)).norm.continuousOn)
  obtain ⟨M₂, hM₂⟩ := (isCompact_sphere (0 : F) 1).bddAbove_image
    (f := fun z ↦ ‖φ z‖) (hφ.continuous.norm.continuousOn)
  have hGInt : Integrable (fun p : ℝ × ST y ↦ d p.1 * g (P p)) M := by
    apply Integrable.of_bound ((hd.comp measurable_fst).mul (hg.comp hP)).aestronglyMeasurable M₁
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    change ‖d p.1 * g (meridianSpherePoint y p.1 p.2)‖ ≤ M₁
    rw [hgeo p.1 p.2 hp, show d p.1 * (deriv K p.1 * deriv (f p.2) p.1) =
      (deriv K p.1 * d p.1) * deriv (f p.2) p.1 by ring, Real.norm_eq_abs, abs_mul]
    apply (mul_le_mul_of_nonneg_right (hD p.1 hp) (abs_nonneg _)).trans
    rw [one_mul]
    have dh := ((hφ.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_planarArc (y : F) (p.2 : T y) p.1)).deriv
    change deriv (f p.2) p.1 = _ at dh
    rw [dh, ← Real.norm_eq_abs]
    have hw : ‖((p.2 : T y) : F)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2 : T y).property
    exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_planarArcTangent_eq_one hy hw hyw, mul_one, meridianSpherePoint_val])).trans
      (hM₁ (mem_image_of_mem _ (meridianSpherePoint y p.1 p.2).property))
  have hHInt : Integrable (fun p : ℝ × ST y ↦ d p.1 * h (P p)) M := by
    apply Integrable.of_bound ((hd.comp measurable_fst).mul (hh.comp hP)).aestronglyMeasurable (ω * C * M₂)
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    change ‖d p.1 * h (meridianSpherePoint y p.1 p.2)‖ ≤ _
    rw [hvalue p.1 p.2 hp, ← mul_assoc, norm_mul, Real.norm_eq_abs (d p.1 * k p.1),
      abs_of_nonneg (mul_nonneg (hd_nonneg p.1 ⟨hp.1.le, hp.2.le⟩) (hkBd p.1 ⟨hp.1.le, hp.2.le⟩).1)]
    have hdB : d p.1 ≤ ω := by
      simpa only [d, one_pow, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨hp.1.le, hp.2.le⟩)
          (Real.sin_le_one p.1) n) hω.le
    exact mul_le_mul
      (mul_le_mul hdB (hkBd p.1 ⟨hp.1.le, hp.2.le⟩).2 (hkBd p.1 ⟨hp.1.le, hp.2.le⟩).1 hω.le)
      (hM₂ (mem_image_of_mem _ (meridianSpherePoint y p.1 p.2).property)) (norm_nonneg _)
      (mul_nonneg hω.le hC)
  obtain ⟨_, hGI⟩ := integral_sphericalProbability_meridian n b y hv hyv (ν := ν) hg hGInt
  obtain ⟨_, hHI⟩ := integral_sphericalProbability_meridian n b y hv hyv (ν := ν) hh hHInt
  change ∫ x, g x ∂sphericalProbability F = φ y - ∫ x, h x ∂sphericalProbability F
  rw [hGI, hHI]
  have hmeridian (w : ST y) :
      (∫ a in Ioo 0 π, d a * g (P (a, w))) = φ y - ∫ a in Ioo 0 π, d a * h (P (a, w)) := by
    have hgA : (∫ a in Ioo 0 π, d a * g (P (a, w))) =
        ∫ a in Ioo 0 π, deriv K a * d a * deriv (f w) a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change d a * g (meridianSpherePoint y a w) = _
      rw [hgeo a w ha]
      ring
    have hhA : (∫ a in Ioo 0 π, d a * h (P (a, w))) =
        ∫ a in Ioo 0 π, k a * d a * f w a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change d a * h (meridianSpherePoint y a w) = _
      rw [hvalue a w ha]
      ring
    rw [hgA, hhA]
    apply Eq.trans (integral_Ioo_eq_of_zero_tail _ htπ' ?_)
    · have hW := radialCompactGreen_weak_probability n hω ht htπ hkInt
        (meridian_test_absolutelyContinuous (y : F) (w : T y) hφ t) hMass
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] at hW
      have hTail : (∫ a in Ioo 0 π, k a * d a * f w a) =
        ∫ a in Ioo 0 t, k a * d a * f w a :=
        integral_Ioo_eq_of_zero_tail _ htπ' (fun a ha hta ↦ by rw [hkZero a ⟨hta, ha.2.le⟩, zero_mul, zero_mul])
      rw [hTail]
      simpa only [K, d, f, planarArc_zero] using hW
    · intro a _ ha
      rcases ha.eq_or_lt with rfl | hlt
      · rw [show deriv K t = 0 from (radialCompactGreen_hasDerivAt_outerEdge n hω ht htπ hkInt).deriv,
          zero_mul, zero_mul]
      · rw [show deriv K a = 0 from (radialCompactGreen_hasDerivAt_exterior n ω k hlt).deriv,
          zero_mul, zero_mul]
  have hOut := hHInt.integral_prod_right
  change (∫ w : ST y, (∫ a in Ioo 0 π, d a * g (P (a, w))) ∂sphericalProbability (T y)) = _
  simp_rw [hmeridian]
  rw [integral_sub (integrable_const _) hOut, integral_const]
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- The compact potential associated with the true sharp Haar ball has weak
source equal to the pole mass minus the Haar-averaged pole mass, against all
continuously differentiable spherical tests supplied by ambient extensions. -/
theorem sphericalCompactGreen_shortHaar_weak (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : sphere (0 : F) 1) {v : F},
        ‖v‖ = 1 → ⟪(y : F), v⟫_ℝ = 0 →
        ∀ {μ : Measure (orthogonalStabilizer (0 : F))}
          [IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
          {t : ℝ}, 0 < t → t < δ → ∀ {φ : F → ℝ}, ContDiff ℝ 1 φ →
          let K := radialCompactGreen n (sphericalRadialAreaRatio F n) t (shortHaarKernel μ ν v t)
          let U := fun x : F ↦ K (Real.arccos ⟪(y : F), x⟫_ℝ)
          (∫ x : sphere (0 : F) 1, ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ
            ∂sphericalProbability F) =
            φ y - ∫ x : sphere (0 : F) 1, sphericalShortHaarKernel μ ν v t x * φ x
              ∂sphericalProbability F := by
  let H := EuclideanSpace ℝ (Fin (n + 2))
  let b₀ := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let μ₀ := compactHaarProbability (orthogonalStabilizer (0 : H))
  obtain ⟨δB, _, _, hδB, _, _, hBall⟩ := shortRotationBall_haar_mass n b₀ (μ := μ₀)
  obtain ⟨δK, _, CK, _, _, hδK, _, hCK, _, _, hK⟩ := shortHaarKernel_uniform n hn
  obtain ⟨δR, hδR, hRad⟩ := shortHaarKernel_radial_weak n hn
  refine ⟨min δB (min δK (min δR (π / 2))), lt_min hδB (lt_min hδK (lt_min hδR pi_div_two_pos)), ?_⟩
  intro F _ _ _ _ _ _ b y v hv hyv μ _ _ ν _ _ t ht hδ φ hφ
  have htB : t < δB := hδ.trans_le (min_le_left _ _)
  have htK : t < δK := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htR : t < δR := hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htπ : t ≤ π / 2 := hδ.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have : Nontrivial F := ⟨⟨y, 0, by
    intro hz
    have hh := congrArg norm hz
    simp [hy] at hh⟩⟩
  let e := b.repr
  have hJ := stabilizerConjugacy_measurePreserving e e.map_zero (μ := μ) (ν := μ₀)
  have hB : MeasurableSet (shortRotationBall F t) :=
    shortRotationBall_conjugacy_preimage e t ▸ (hBall t ht htB).1.preimage hJ.measurable
  let k := shortHaarKernel μ ν v t
  have hMeas : Measurable k := measurable_shortHaarKernel_radius (v := v) μ ν hB
  have hBds (a : ℝ) (ha : a ∈ Icc 0 π) : 0 ≤ k a ∧ k a ≤ CK / t ^ (n + 1) := by
    refine ⟨by unfold k shortHaarKernel; positivity, ?_⟩
    exact (hK b hy hv hyv (μ := μ) (ν := ν) ht htK ha.1 ha.2).2.1.trans
      (by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
        exact mul_le_of_le_one_right hCK.le (edgeWeight_le_one n (div_nonneg ha.1 ht.le)))
  have hZero (a : ℝ) (ha : a ∈ Icc t π) : k a = 0 := by
    have h := hK b hy hv hyv (μ := μ) (ν := ν) ht htK (ht.le.trans ha.1) ha.2
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < (n : ℝ) * (n + 1) / 4 := by positivity
    have hw : edgeWeight n (a / t) = 0 := by
      rw [edgeWeight, max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr ha.1)), Real.zero_rpow hp.ne']
    exact le_antisymm (h.2.1.trans_eq (by rw [hw, zero_div, mul_zero]))
      (hBds a ⟨ht.le.trans ha.1, ha.2⟩).1
  have hMass := (hRad b y hv hyv (μ := μ) (ν := ν) ht htR).1
  dsimp only
  rw [sphericalCompactGreen_weak_of_radial n b y hv hyv (ν := ν) hMeas ht htπ hBds hZero hMass hφ]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change k (sphericalRotationDistance y x) * φ x = sphericalShortHaarKernel μ ν v t x * φ x
  rw [sphericalShortHaarKernel_eq_radialProfile y x hv hyv hB μ ν]

end

end YauGap.Rotation
