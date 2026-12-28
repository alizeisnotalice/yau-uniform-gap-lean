module

public import YauGap.Normalization.BandEnergy

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- The primitive pairing is controlled by the L¹ tail, the tail mass,
and the mass of the constant part, all in the renormalized measure.
No bound on the global norm of the selected trace is required. -/
theorem primitive_massPair_bound (hM : Hypersurface M)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {a t B T J Q : ℝ}
    (ht : 0 < t) (hB : 0 ≤ B) (hT : 0 ≤ T) (hJ : 0 ≤ J) (hQ : 0 ≤ Q)
    (hφB : ∀ y, |φ y| ≤ B) (hφzero : ∀ y, |y| ≤ a → φ y = 0)
    (hTail : t*(∫ x in {x | a < |f x|}, |f x| ∂areaProbability M) ≤ T)
    (hMass : t*(areaProbability M).real {x | a < |f x|} ≤ J)
    (hMean : t*(∫ x, f x ∂areaProbability M)^2 ≤ Q) :
    t*centeredAreaMassPair M f (φ ∘ f) ≤ B*T+(Q+B^2*J)/2 := by
  let τ := areaProbability M
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  let S := {x | a < |f x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf.continuous.abs.measurable
  have hfI : Integrable (fun x => |f x|) τ :=
    (surface_integrable_of_continuousOn hM hf.continuous.abs.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hdom := (hfI.const_mul B).indicator hS
  have hpair : |∫ x, f x*φ (f x) ∂τ| ≤ B*∫ x in S, |f x| ∂τ := by
    have hb := norm_integral_le_of_norm_le (f := fun x => f x*φ (f x)) hdom (ae_of_all τ (fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact (mul_le_mul_of_nonneg_left (hφB (f x)) (abs_nonneg _)).trans_eq (mul_comm _ _)
      · rw [indicator_of_notMem hx,hφzero (f x) (le_of_not_gt hx),abs_zero,mul_zero]))
    simpa only [Real.norm_eq_abs,integral_indicator hS,integral_const_mul] using hb
  have hφmean : |∫ x, φ (f x) ∂τ| ≤ B*τ.real S := by
    have hb := norm_integral_le_of_norm_le (f := fun x => φ (f x)) ((integrable_const (μ := τ) B).indicator hS)
      (ae_of_all τ (fun x => by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          exact hφB (f x)
        · rw [indicator_of_notMem hx,hφzero (f x) (le_of_not_gt hx),abs_zero]))
    simpa only [Real.norm_eq_abs,integral_indicator hS,integral_const,smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, mul_comm] using hb
  have hS1 : τ.real S ≤ 1 := by
    have hh : τ S ≤ 1 := (measure_mono (subset_univ S)).trans_eq (measure_univ)
    exact (ENNReal.toReal_le_toReal (measure_ne_top τ S) ENNReal.one_ne_top).mpr hh
  have hSq : (∫ x, φ (f x) ∂τ)^2 ≤ B^2*τ.real S := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hφmean 2
    rw [sq_abs,mul_pow] at hp
    have hm : 0 ≤ τ.real S := by positivity
    have hm' : (τ.real S)^2 ≤ τ.real S := by
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hS1)]
    exact hp.trans (mul_le_mul_of_nonneg_left hm' (sq_nonneg B))
  let c := ∫ x, f x ∂τ
  let m := ∫ x, φ (f x) ∂τ
  have hh : t * m^2 ≤ B^2*J := by
    calc
      _ ≤ t*(B^2*τ.real S) := mul_le_mul_of_nonneg_left hSq ht.le
      _ = B^2*(t*τ.real S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMass (sq_nonneg B)
  have hcm : -t*(c*m) ≤ (Q+B^2*J)/2 := by
    have hz := mul_nonneg ht.le (sq_nonneg (c+m))
    nlinarith only [hz,hMean,hh]
  have hpair' : t*(∫ x, f x*φ (f x) ∂τ) ≤ B*T := by
    have he := (le_abs_self _).trans hpair
    calc
      _ ≤ t*(B*(∫ x in S, |f x| ∂τ)) := mul_le_mul_of_nonneg_left he ht.le
      _ = B*(t*∫ x in S, |f x| ∂τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTail hB
  unfold centeredAreaMassPair
  have he : surfaceInner M f (φ ∘ f)/area M = ∫ x, f x*φ (f x) ∂τ := by
    rw [integral_areaProbability hM]
    rfl
  rw [he]
  change t*((∫ x, f x*φ (f x) ∂τ)-c*m) ≤ _
  linarith only [hpair',hcm]

end YauGap.Normalization
