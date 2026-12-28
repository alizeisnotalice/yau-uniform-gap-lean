module

public import YauGap.Area.Formula
public import YauGap.Geometry.ReillyArea
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Change of variables for the induced area -/

@[expose] public noncomputable section

namespace YauGap.Area

open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal

variable {n m : ℕ} {U S : Set (E n)} {X : E n → E m}

/-- The parameter measure with its induced volume density. -/
def chartMeasure (X : E n → E m) (S : Set (E n)) : Measure (E n) :=
  (volume.restrict S).withDensity (fun x => ENNReal.ofReal (jacobian X x))

theorem chartMeasure_ac (X : E n → E m) (S : Set (E n)) :
    chartMeasure X S ≪ volume.restrict S :=
  withDensity_absolutelyContinuous _ _

theorem aemeasurable_chart (h : Regular U X) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    AEMeasurable X (chartMeasure X S) :=
  ((h.2.1.continuousOn.mono hSU).aemeasurable hS).mono_ac (chartMeasure_ac X S)

/-- The pushforward agrees exactly with normalized Hausdorff area in the target. -/
theorem map_chartMeasure (h : Regular U X) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    (chartMeasure X S).map X = (μHE[n] : Measure (E m)).restrict (X '' S) := by
  classical
  let Y := S.piecewise X (fun _ => 0)
  have hY : Measurable Y :=
    (h.2.1.continuousOn.mono hSU).measurable_piecewise continuousOn_const hS
  have heq : X =ᵐ[chartMeasure X S] Y := by
    apply (chartMeasure_ac X S).ae_le
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (piecewise_eq_of_mem _ _ _ hx).symm
  rw [Measure.map_congr heq]
  ext B hB
  have hpre := (hB.preimage hY).inter hS
  have himage : X '' (Y ⁻¹' B ∩ S) = B ∩ X '' S := by
    rw [← image_preimage_inter X S B]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [Y, hx]
  rw [Measure.map_apply hY hB, chartMeasure, withDensity_apply _ (hB.preimage hY),
    Measure.restrict_restrict (hB.preimage hY), Measure.restrict_apply hB, ← himage]
  exact (image_area h hpre (inter_subset_right.trans hSU)).symm

/-- Change of variables on an arbitrary Borel subset of the chart domain. -/
theorem integral_image (h : Regular U X) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {f : E m → ℝ} (hf : AEStronglyMeasurable f (μHE[n].restrict (X '' S))) :
    (∫ y in X '' S, f y ∂μHE[n]) = ∫ x in S, jacobian X x * f (X x) := by
  rw [← map_chartMeasure h hS hSU] at hf ⊢
  rw [integral_map (aemeasurable_chart h hS hSU) hf]
  have hJ : AEMeasurable (fun x => ENNReal.ofReal (jacobian X x)) (volume.restrict S) :=
    ((continuousOn_jacobian h).mono hSU).aemeasurable hS |>.ennreal_ofReal
  rw [chartMeasure, integral_withDensity_eq_integral_toReal_smul₀ hJ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [jacobian, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul])

section Hypersurface

variable {M : Set (E (n+2))} {X : E n → E (n+2)}

theorem jacobian_eq_chartAreaDensity (X : E n → E (n+2)) (x : E n) :
    jacobian X x = Geometry.chartAreaDensity X x := rfl

theorem patch_image_subset (h : Patch M U X) (hSU : S ⊆ U) : X '' S ⊆ M := by
  obtain ⟨V, _, he⟩ := h.2.2.2.2
  exact (image_mono hSU).trans (he.subset.trans inter_subset_left)

theorem surfaceMeasure_chart (h : Patch M U X) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    (surfaceMeasure M).restrict (X '' S) = (chartMeasure X S).map X := by
  rw [surfaceMeasure, Measure.restrict_restrict_of_subset (patch_image_subset h hSU)]
  exact (map_chartMeasure (regular_of_patch h) hS hSU).symm

theorem integral_surface_chart (h : Patch M U X) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {f : E (n+2) → ℝ} (hf : AEStronglyMeasurable f ((surfaceMeasure M).restrict (X '' S))) :
    (∫ y in X '' S, f y ∂surfaceMeasure M) =
      ∫ x in S, Real.sqrt (metric X x).det * f (X x) := by
  rw [surfaceMeasure, Measure.restrict_restrict_of_subset (patch_image_subset h hSU)] at hf ⊢
  exact integral_image (regular_of_patch h) hS hSU hf

end Hypersurface
end YauGap.Area
