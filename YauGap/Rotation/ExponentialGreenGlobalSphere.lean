module

public import YauGap.Rotation.ExponentialGreenRadialDifference
public import YauGap.Rotation.ExponentialMeridianIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set Real Filter
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Rotation

open YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

local notation "S" => sphere (0 : F) 1
local notation "T" y => (ℝ ∙ (y : F))ᗮ
local notation "ST" y => sphere (0 : T y) 1

omit [Nontrivial F] in
private theorem measurable_projectedGradient_global (f : F → ℝ) : Measurable (sphereProjectedGradient f) := by
  have hg : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.continuous.measurable.comp
      (measurable_fderiv ℝ f)
  have hInner : Continuous (fun p : F × F ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact hg.sub ((hInner.measurable.comp (hg.prodMk measurable_id)).smul measurable_id)

/-- The weak equation for the equator-normalized global Green kernel on the
whole round sphere, with the uniform probability background and a genuine
pole source. This tests against all continuously differentiable ambient
extensions. -/
theorem sphericalGlobalGreen_weak (n : ℕ)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {φ : F → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let U := fun x : F ↦ sphericalGlobalGreenRadial F n (Real.arccos ⟪(y : F), x⟫_ℝ)
    Integrable (fun x : S ↦ ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ)
      (sphericalProbability F) ∧
      (∫ x : S, ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ ∂sphericalProbability F) =
        φ y - ∫ x : S, φ x ∂sphericalProbability F := by
  let ω := sphericalRadialAreaRatio F n
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  let K := sphericalGlobalGreenRadial F n
  let Q := fun l ↦ ∫ a in π..l, d a
  let U := fun x : F ↦ K (Real.arccos ⟪(y : F), x⟫_ℝ)
  let g : S → ℝ := fun x ↦ ⟪sphereProjectedGradient U x, sphereProjectedGradient φ x⟫_ℝ
  let h : S → ℝ := fun x ↦ φ x
  let M := meridianProductVolume y
  let P := fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2
  let f (w : ST y) := fun a ↦ φ (planarArc (y : F) (w : T y) a)
  have hω : 0 < ω := sphericalRadialAreaRatio_pos n
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have hdi : IntervalIntegrable d volume 0 π := hd.intervalIntegrable _ _
  have hQ : ContinuousOn Q (Ioo 0 π) :=
    (hdi.absolutelyContinuousOnInterval_intervalIntegral (c := π) right_mem_uIcc).continuousOn.mono (by
      rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self)
  have hK (a : ℝ) (ha : a ∈ Ioo 0 π) : HasDerivAt K (Q a / d a) a :=
    greenFluxPrimitive_hasDerivAt n hω hQ ha
  have hd₀ (a : ℝ) (ha : a ∈ Icc 0 π) : 0 ≤ d a :=
    mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ha) _)
  have hFlux (a : ℝ) (ha : a ∈ Ioo 0 π) : |deriv K a * d a| ≤ 1 := by
    have hTail : 0 ≤ ∫ l in a..π, d l := intervalIntegral.integral_nonneg ha.2.le
      (fun l hl ↦ hd₀ l ⟨ha.1.le.trans hl.1, hl.2⟩)
    rw [(hK a ha).deriv, div_mul_cancel₀ _ (mul_pos hω (pow_pos
      (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)).ne']
    change |∫ l in π..a, d l| ≤ 1
    rw [intervalIntegral.integral_symm a π, abs_neg, abs_of_nonneg hTail]
    calc
      _ ≤ ∫ l in 0..π, d l := intervalIntegral.integral_mono_interval ha.1.le ha.2.le le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc fun l hl ↦ hd₀ l ⟨hl.1.le, hl.2⟩) hdi
      _ = 1 := sphericalRadialAreaRatio_integral n b y
  let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
  have : Nontrivial (T y) := by
    refine ⟨⟨z, 0, ?_⟩⟩
    intro hz
    have hh := congrArg norm hz
    change ‖v‖ = ‖(0 : T y)‖ at hh
    simp [hv] at hh
  have : IsFiniteMeasure M := meridianProductVolume_isFinite y
  have hP : Measurable P := (continuous_meridianSpherePoint y).measurable
  have hi : Continuous (fun p : F × F ↦ ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  have hg : Measurable g := hi.measurable.comp
    (((measurable_projectedGradient_global U).comp measurable_subtypeVal).prodMk
      ((measurable_projectedGradient_global φ).comp measurable_subtypeVal))
  have hh : Measurable h := hφ.continuous.measurable.comp measurable_subtypeVal
  have hgeo (a : ℝ) (w : ST y) (ha : a ∈ Ioo 0 π) :
      g (meridianSpherePoint y a w) = deriv K a * deriv (f w) a := by
    have hw := mem_sphere_zero_iff_norm.mp w.property
    have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : T y).property
    have hD : HasDerivAt K (deriv K a) a := by
      rw [(hK a ha).deriv]
      exact hK a ha
    exact inner_sphericalGradient_radial_meridian hy hw hyw ha
      hD (hφ.differentiable (by decide) _)
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : F) 1).bddAbove_image
    (f := fun z ↦ ‖fderiv ℝ φ z‖) ((hφ.continuous_fderiv (by decide)).norm.continuousOn)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : F) 1).bddAbove_image
    (f := fun z ↦ ‖φ z‖) (hφ.continuous.norm.continuousOn)
  have hGInt : Integrable (fun p : ℝ × ST y ↦ d p.1 * g (P p)) M := by
    apply Integrable.of_bound ((hd.measurable.comp measurable_fst).mul (hg.comp hP)).aestronglyMeasurable A
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    change ‖d p.1 * g (meridianSpherePoint y p.1 p.2)‖ ≤ A
    rw [hgeo p.1 p.2 hp, show d p.1 * (deriv K p.1 * deriv (f p.2) p.1) =
      (deriv K p.1 * d p.1) * deriv (f p.2) p.1 by ring, Real.norm_eq_abs, abs_mul]
    apply (mul_le_mul_of_nonneg_right (hFlux p.1 hp) (abs_nonneg _)).trans
    rw [one_mul]
    have dh := ((hφ.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_planarArc (y : F) (p.2 : T y) p.1)).deriv
    change deriv (f p.2) p.1 = _ at dh
    rw [dh, ← Real.norm_eq_abs]
    have hw : ‖((p.2 : T y) : F)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have hyw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2 : T y).property
    exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by
      rw [norm_planarArcTangent_eq_one hy hw hyw, mul_one, meridianSpherePoint_val])).trans
      (hA (mem_image_of_mem _ (meridianSpherePoint y p.1 p.2).property))
  have hHInt : Integrable (fun p : ℝ × ST y ↦ d p.1 * h (P p)) M := by
    apply Integrable.of_bound ((hd.measurable.comp measurable_fst).mul (hh.comp hP)).aestronglyMeasurable (ω * B)
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    have hdB : d p.1 ≤ ω := by
      have hs := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
      simpa only [d, one_pow, mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.le (Real.sin_le_one p.1) n) hω.le
    change ‖d p.1 * h (P p)‖ ≤ ω * B
    rw [norm_mul, Real.norm_of_nonneg (hd₀ p.1 ⟨hp.1.le, hp.2.le⟩)]
    exact mul_le_mul hdB (hB (mem_image_of_mem _ (P p).property)) (norm_nonneg _) hω.le
  obtain ⟨hInt, hGI⟩ := integral_sphericalProbability_meridian n b y hv hyv (ν := ν) hg hGInt
  obtain ⟨_, hHI⟩ := integral_sphericalProbability_meridian n b y hv hyv (ν := ν) hh hHInt
  change Integrable g (sphericalProbability F) ∧
    (∫ x, g x ∂sphericalProbability F) = φ y - ∫ x, h x ∂sphericalProbability F
  refine ⟨hInt, ?_⟩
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
    rw [hgA]
    have hW := sphericalGlobalGreenRadial_weak n b y
      (meridian_test_absolutelyContinuous (y : F) (w : T y) hφ π)
    dsimp only at hW
    rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo] at hW
    simpa only [K, d, f, P, h, planarArc_zero, meridianSpherePoint_val] using hW
  change (∫ w : ST y, (∫ a in Ioo 0 π, d a * g (P (a, w))) ∂sphericalProbability (T y)) = _
  simp_rw [hmeridian]
  rw [integral_sub (integrable_const _) hHInt.integral_prod_right, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end

end YauGap.Rotation
