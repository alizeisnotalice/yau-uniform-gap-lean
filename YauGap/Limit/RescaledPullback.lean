module

public import YauGap.Area.Integral
public import YauGap.Harmonic.SpherePoincare

@[expose] public noncomputable section

open scoped ENNReal MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Limit

open Harmonic

variable {d n : ℕ}

/-- Transfer the area restricted to the physical coordinate patch to the scaled
coordinates. The ambient inverse can have arbitrary behavior off the patch. -/
def rescaledSphereArea (η : Measure (E (n + 2))) (Y : E d → E (n + 2))
    (Q : E (n + 2) → E d) (K : Set (E d)) (a : ℝ≥0∞) : Measure (E d) :=
  a • ((η.restrict (Y '' K)).map Q)

theorem rescaledSphereArea_mass {η : Measure (E (n + 2))} {Y : E d → E (n + 2)}
    {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hQ : Measurable Q) (hK : MeasurableSet K) (hInv : LeftInverse Q Y) :
    rescaledSphereArea η Y Q K a K = a * η (Y '' K) := by
  rw [rescaledSphereArea, smul_apply, Measure.map_apply hQ hK,
    Measure.restrict_apply (hK.preimage hQ), smul_eq_mul]
  have hsub : Y '' K ⊆ Q ⁻¹' K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [mem_preimage, hInv x] using hx
  rw [inter_eq_right.mpr hsub]

theorem rescaledSphereArea_supported {η : Measure (E (n + 2))} {Y : E d → E (n + 2)}
    {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hQ : Measurable Q) (hK : MeasurableSet K) (hY : MeasurableSet (Y '' K))
    (hInv : LeftInverse Q Y) :
    (rescaledSphereArea η Y Q K a).restrict K = rescaledSphereArea η Y Q K a := by
  rw [rescaledSphereArea, Measure.restrict_smul]
  congr 1
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff hQ.aemeasurable hK).2
  filter_upwards [ae_restrict_mem (μ := η) hY] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  change Q (Y x) ∈ K
  rw [hInv x]
  exact hx

theorem integral_rescaledSphereArea {η : Measure (E (n + 2))} {Y : E d → E (n + 2)}
    {Q : E (n + 2) → E d} {K : Set (E d)} {a : ℝ≥0∞}
    (hQ : Measurable Q) {f : E d → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂rescaledSphereArea η Y Q K a) =
      a.toReal * ∫ y in Y '' K, f (Q y) ∂η := by
  rw [rescaledSphereArea, integral_smul_measure, integral_map hQ.aemeasurable
    hf.aestronglyMeasurable, smul_eq_mul]

/-- The real spherical Hausdorff volume changes by the Jacobian of the chart. -/
theorem integral_roundVolume_chart
    {Y : E (n + 1) → E (n + 2)} {U K : Set (E (n + 1))}
    (hReg : Area.Regular U Y) (hK : IsCompact K) (hKU : K ⊆ U)
    (hYS : Y '' K ⊆ unitSphere n) {f : E (n + 2) → ℝ} (hf : Measurable f) :
    (∫ y in Y '' K, f y ∂sphereVolume n) = ∫ x in K, Area.jacobian Y x * f (Y x) := by
  change (∫ y, f y ∂((μHE[n + 1] : Measure (E (n + 2))).restrict (unitSphere n)).restrict
    (Y '' K)) = _
  rw [Measure.restrict_restrict_of_subset hYS]
  exact Area.integral_image hReg hK.measurableSet hKU hf.aestronglyMeasurable

end YauGap.Limit
