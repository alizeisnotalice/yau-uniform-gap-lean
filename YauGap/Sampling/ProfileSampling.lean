module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Finset MeasureTheory Set
open scoped BigOperators

/-- Replace the rotated cutoff by its value at the center. The profile
correlation vanishes on the mismatch set, and the kernel has mass one. -/
theorem rotation_correlation_integral_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (E : Set X) (hE : MeasurableSet E)
    (cut correlation : X → ℝ) {a error : ℝ} (ha : 0 ≤ a) (herr : 0 ≤ error)
    (hshift : ∀ᵐ z ∂ν, cut z ≤ a + error)
    (hcorrelation : ∀ z, 0 ≤ correlation z ∧ correlation z ≤ 1)
    (hwidth : ∀ z ∈ E, correlation z = 0)
    (hint : Integrable (fun z => a * cut z * correlation z) ν) :
    (∫ z, a * cut z * correlation z ∂ν) ≤
      a ^ 2 * (1 - ν.real E) + a * error := by
  classical
  have hupper : ∀ᵐ z ∂ν,
      a * cut z * correlation z ≤ Eᶜ.indicator (fun _ => a ^ 2) z + a * error := by
    filter_upwards [hshift] with z hsz
    by_cases hz : z ∈ E
    · simp [hz, hwidth z hz, mul_nonneg ha herr]
    · have hzc : z ∈ Eᶜ := hz
      rw [indicator_of_mem hzc]
      calc
        a * cut z * correlation z ≤ a * (a + error) * correlation z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsz ha) (hcorrelation z).1
        _ ≤ a * (a + error) := mul_le_of_le_one_right (by positivity) (hcorrelation z).2
        _ = a ^ 2 + a * error := by ring
  have h1 : Integrable (Eᶜ.indicator (fun _ => a ^ 2)) ν :=
    (integrable_const _).indicator hE.compl
  have h2 : Integrable (fun _ : X => a * error) ν := integrable_const _
  have h := integral_mono_ae hint (h1.add h2) hupper
  rw [integral_add' h1 h2, integral_indicator hE.compl] at h
  have hre : (∫ z in Eᶜ, a ^ 2 ∂ν) = ν.real Eᶜ * a ^ 2 := by
    simp [integral_const, smul_eq_mul, Measure.real]
  rw [hre, probReal_compl_eq_one_sub hE, integral_const, probReal_univ, one_smul] at h
  simpa [mul_comm (1 - ν.real E) (a ^ 2)] using h

/-- The finite summation step from (6.1) to (6.6). Once the spatial cutoff
error is controlled for each center, the unrotated square terms cancel. -/
theorem weighted_mismatch_le_of_sampling {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (μ : Measure Y) (cut mismatch sample : R → Y → ℝ)
    (rotationError samplingError : ℝ)
    (hcut : ∀ r ∈ s, Integrable (cut r) μ)
    (hsquare : ∀ r ∈ s, Integrable (fun y => cut r y ^ 2) μ)
    (hsample : ∀ r ∈ s, Integrable (sample r) μ)
    (hmismatch : ∀ r ∈ s, Integrable (fun y => cut r y ^ 2 * mismatch r y) μ)
    (hrotation : ∀ r ∈ s, ∀ᵐ y ∂μ, sample r y ≤
      cut r y ^ 2 * (1 - mismatch r y) + rotationError * cut r y)
    (hsampling : (∑ r ∈ s, ∫ y, cut r y ^ 2 ∂μ) ≤
      (∑ r ∈ s, ∫ y, sample r y ∂μ) + samplingError) :
    (∑ r ∈ s, ∫ y, cut r y ^ 2 * mismatch r y ∂μ) ≤
      samplingError + rotationError * ∑ r ∈ s, ∫ y, cut r y ∂μ := by
  have hlocal (r : R) (hr : r ∈ s) :
      (∫ y, sample r y ∂μ) + (∫ y, cut r y ^ 2 * mismatch r y ∂μ) ≤
        (∫ y, cut r y ^ 2 ∂μ) + rotationError * ∫ y, cut r y ∂μ := by
    have hpoint : ∀ᵐ y ∂μ,
        sample r y + cut r y ^ 2 * mismatch r y ≤ cut r y ^ 2 + rotationError * cut r y := by
      filter_upwards [hrotation r hr] with y hy
      calc
        sample r y + cut r y ^ 2 * mismatch r y ≤
            cut r y ^ 2 * (1 - mismatch r y) + rotationError * cut r y +
              cut r y ^ 2 * mismatch r y := add_le_add hy le_rfl
        _ = cut r y ^ 2 + rotationError * cut r y := by ring
    have herror := (hcut r hr).const_mul rotationError
    have hi := integral_mono_ae ((hsample r hr).add (hmismatch r hr))
      ((hsquare r hr).add herror) hpoint
    rw [integral_add' (hsample r hr) (hmismatch r hr),
      integral_add' (hsquare r hr) herror, integral_const_mul] at hi
    exact hi
  have hsum := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  linarith only [hsum, hsampling]

end YauGap.Sampling
