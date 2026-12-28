module

public import YauGap.Rotation.ExponentialMeridianDisintegration
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set Real Filter
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

local notation "S" => sphere (0 : F) 1
local notation "T" y => (ℝ ∙ (y : F))ᗮ
local notation "ST" y => sphere (0 : T y) 1

/-- The unweighted product measure for meridian integration. The radial density
is kept explicitly in the integrand. -/
def meridianProductVolume (y : S) : Measure (ℝ × ST y) :=
  (volume.restrict (Ioo 0 π)).prod (sphericalProbability (T y))

omit [CompleteSpace F] [Nontrivial F] in
theorem ae_meridianProductVolume_radius (y : S) [Nontrivial (T y)] :
    ∀ᵐ p ∂meridianProductVolume y, p.1 ∈ Ioo (0 : ℝ) π := by
  have hB : MeasurableSet {p : ℝ × ST y | p.1 ∈ Ioo (0 : ℝ) π} :=
    measurable_fst measurableSet_Ioo
  apply (ae_prod_iff_ae_ae hB).mpr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π))]
    with a ha
  exact Eventually.of_forall (fun _ : ST y ↦ ha)

omit [CompleteSpace F] [Nontrivial F] in
theorem meridianProductVolume_isFinite (y : S) [Nontrivial (T y)] : IsFiniteMeasure (meridianProductVolume y) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 π)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  unfold meridianProductVolume
  infer_instance

/-- Real-valued meridian integration, including absolute integrability of
the spherical test established from its weighted coordinate expression. -/
theorem integral_sphericalProbability_meridian
    (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {ν : Measure (orthogonalStabilizer (y : F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {g : S → ℝ} (hg : Measurable g)
    (hInt : Integrable (fun p : ℝ × ST y ↦
      (sphericalRadialAreaRatio F n * Real.sin p.1 ^ n) * g (meridianSpherePoint y p.1 p.2))
      (meridianProductVolume y)) :
    Integrable g (sphericalProbability F) ∧
      (∫ x, g x ∂sphericalProbability F) =
        ∫ w : ST y, (∫ a in Ioo 0 π,
          (sphericalRadialAreaRatio F n * Real.sin a ^ n) * g (meridianSpherePoint y a w))
          ∂sphericalProbability (T y) := by
  let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
  have : Nontrivial (T y) := ⟨⟨z, 0, by
    intro hz
    have hn := congrArg norm hz
    change ‖v‖ = ‖(0 : T y)‖ at hn
    simp [hv] at hn⟩⟩
  let P := fun p : ℝ × ST y ↦ meridianSpherePoint y p.1 p.2
  let B := meridianProductVolume y
  let R := (meridianRadiusProbability F n).prod (sphericalProbability (T y))
  let ω := sphericalRadialAreaRatio F n
  let d := fun a : ℝ ↦ ENNReal.ofReal ω * ENNReal.ofReal (Real.sin a ^ n)
  let G := fun p : ℝ × ST y ↦ g (P p)
  have hP : MeasurePreserving P R (sphericalProbability F) :=
    measurePreserving_meridianSpherePoint n b y hv hyv (ν := ν)
  have hd : Measurable d :=
    ((Real.continuous_sin.pow _).measurable.ennreal_ofReal).const_mul _
  have hR : R = B.withDensity (fun p ↦ d p.1) := prod_withDensity_left hd
  have hdP : Measurable (fun p : ℝ × ST y ↦ d p.1) := hd.comp measurable_fst
  have hdt : ∀ᵐ p ∂B, d p.1 < ⊤ :=
    Eventually.of_forall (fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hEq : (fun p : ℝ × ST y ↦ (d p.1).toReal • G p) =ᵐ[B]
      (fun p ↦ (ω * Real.sin p.1 ^ n) * G p) := by
    have hω : 0 ≤ ω := (sphericalRadialAreaRatio_pos (F := F) n).le
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hp.1.le hp.2.le
    simp only [d, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hω,
      ENNReal.toReal_ofReal (pow_nonneg hsin _)]
  have hG : Integrable G R := by
    rw [hR, integrable_withDensity_iff_integrable_smul' hdP hdt]
    exact hInt.congr hEq.symm
  have hgs := (hP.integrable_comp hg.aestronglyMeasurable).mp hG
  refine ⟨hgs, ?_⟩
  calc
    _ = ∫ p, G p ∂R := by
      rw [← hP.map_eq]
      exact integral_map hP.measurable.aemeasurable
        (hP.map_eq.symm ▸ hg.aestronglyMeasurable)
    _ = ∫ p, (ω * Real.sin p.1 ^ n) * G p ∂B := by
      rw [hR, integral_withDensity_eq_integral_toReal_smul hdP hdt]
      exact integral_congr_ae hEq
    _ = _ := integral_prod_symm _ hInt

end

end YauGap.Rotation
