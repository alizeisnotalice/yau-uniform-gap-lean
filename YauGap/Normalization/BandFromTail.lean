module

public import YauGap.Normalization.BandPrimitive
public import YauGap.Normalization.SelectedComponents

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory ENNReal
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- The exact 3/2-tail estimate implies both the L¹ tail and the tail mass
bounds, in the same positive area renormalization. -/
theorem tail_l1_mass_from_threeHalves (hM : Hypersurface M)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) {a t H : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (hTail : t*(∫ x in {x | a < |f x|}, |f x| ^ (3/2:ℝ) ∂areaProbability M)≤H) :
    (t*(∫ x in {x | a < |f x|}, |f x| ∂areaProbability M)≤
      a^(-1/2:ℝ)*H) ∧
    (t*(areaProbability M).real {x | a < |f x|}≤ a^(-3/2:ℝ)*H) := by
  let τ := areaProbability M
  let S := {x | a < |f x|}
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf.continuous.abs.measurable
  have hφ : Continuous (fun x => |f x| ^ (3/2:ℝ)) :=
    (hf.continuous.abs.rpow_const (fun _ => Or.inr (by norm_num : 0≤(3/2:ℝ))))
  have hI : Integrable (fun x => |f x| ^ (3/2:ℝ)) τ :=
    (surface_integrable_of_continuousOn hM hφ.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hL (x : E (n+2)) (hx : x ∈ S) : |f x| ≤ a^(-1/2:ℝ)*|f x|^(3/2:ℝ) := by
    have hpos : 0< |f x| := ha.trans hx
    have hpow := Real.rpow_le_rpow_of_nonpos ha (show a≤ |f x| from hx.le) (by norm_num : (-1/2:ℝ)≤0)
    have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (f x)) (3/2:ℝ))
    rw [← Real.rpow_add hpos,show (-1/2:ℝ)+3/2=1 by norm_num,Real.rpow_one] at h
    exact h
  have hMass (x : E (n+2)) (hx : x ∈ S) : (1:ℝ)≤ a^(-3/2:ℝ)*|f x|^(3/2:ℝ) := by
    have hpos : 0< |f x| := ha.trans hx
    have hpow := Real.rpow_le_rpow_of_nonpos ha (show a≤ |f x| from hx.le) (by norm_num : (-3/2:ℝ)≤0)
    have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (f x)) (3/2:ℝ))
    rw [← Real.rpow_add hpos,show (-3/2:ℝ)+3/2=0 by norm_num,Real.rpow_zero] at h
    exact h
  have hfI : Integrable (fun x => |f x|) τ :=
    (surface_integrable_of_continuousOn hM hf.continuous.abs.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hL1 := setIntegral_mono_on hfI.integrableOn (hI.const_mul _).integrableOn hS hL
  have hM1 := setIntegral_mono_on (integrable_const (μ := τ.restrict S) (1:ℝ))
    (hI.const_mul _).integrableOn hS hMass
  rw [integral_const_mul] at hL1 hM1
  rw [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at hM1
  constructor
  · calc
      _ ≤ t*(a^(-1/2:ℝ)*(∫ x in S, |f x|^(3/2:ℝ) ∂τ)) := mul_le_mul_of_nonneg_left hL1 ht
      _ = a^(-1/2:ℝ)*(t*∫ x in S, |f x|^(3/2:ℝ) ∂τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTail (Real.rpow_nonneg ha.le _)
  · calc
      _ ≤ t*(a^(-3/2:ℝ)*(∫ x in S, |f x|^(3/2:ℝ) ∂τ)) := mul_le_mul_of_nonneg_left hM1 ht
      _ = a^(-3/2:ℝ)*(t*∫ x in S, |f x|^(3/2:ℝ) ∂τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTail (Real.rpow_nonneg ha.le _)

/-- Actual value-band intrinsic energy bound from exactly the selected
3/2 tail, mean constant mass, and centered defect. The constant is independent
of the total selected measure and the original hypersurface. -/
theorem exists_actual_valueBand_bound (hn : 0 < n) {c C : ℝ} (hc : 0<c) (hC : c≤C)
    {D Q H : ℝ} (hD : 0≤D) (hQ : 0≤Q) (hH : 0≤H) :
    ∃ K : ℝ, 0≤K ∧ ∀ (M : Set (E (n+2))) (hM : Hypersurface M)
      (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) (a q : ℝ) (ha : 0<a) (hq : 0<q),
      let μ := selectedMeasure (areaProbability M) a q
      centeredIntrinsicDefect M μ ((n:ℝ)/2) f≤D →
      meanConstantMass μ f≤Q →
      (∫ x in {x | c/2 < |f x|}, |f x|^(3/2:ℝ) ∂μ)≤H →
      (∫ x in {x | c ≤ |f x| ∧ |f x| ≤ C}, ‖surfaceGradient M f x‖^2 ∂μ)≤K := by
  obtain ⟨φ,B,hB,hφ,hφB,hφzero,hφd,hBand⟩ := exists_valueBand_primitive hc hC
  let T := (c/2)^(-1/2:ℝ)*H
  let J := (c/2)^(-3/2:ℝ)*H
  let K₀ := ((n:ℝ)/2)*(B*T+(Q+B^2*J)/2)
  have hT : 0≤T := by dsimp [T]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hK₀ : 0≤K₀ := by dsimp [K₀]; positivity
  refine ⟨2*K₀+D,by positivity,fun M hM f hf a q ha hq hDef hMean hTail => ?_⟩
  let τ := areaProbability M
  let t := a^2/q
  let μ := selectedMeasure τ a q
  have ht : 0<t := by positivity
  have hDef' : t*centeredIntrinsicDefect M τ ((n:ℝ)/2) f≤D := by
    rw [← centeredIntrinsicDefect_selectedMeasure hM ha hq]
    exact hDef
  have hMean' : t*(∫ x, f x ∂τ)^2≤Q := by
    let : IsProbabilityMeasure τ := Normal.area_probability hM
    rw [← meanConstantMass_prob τ f,← meanConstantMass_selectedMeasure hM ha hq]
    exact hMean
  have hTail' : t*(∫ x in {x | c/2 < |f x|}, |f x|^(3/2:ℝ) ∂τ)≤H := by
    dsimp [t,τ]
    change (∫ x in {x | c/2 < |f x|}, |f x|^(3/2:ℝ) ∂selectedMeasure (areaProbability M) a q)≤H at hTail
    rw [selectedMeasure,Measure.restrict_smul,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hTail
    exact hTail
  obtain ⟨hL1,hMass⟩ := tail_l1_mass_from_threeHalves hM hf (show 0<c/2 by linarith) ht.le hH hTail'
  have hZ := primitive_massPair_bound hM hf hφ ht hB hT hJ hQ hφB hφzero hL1 hMass hMean'
  have hz' : t*((n:ℝ)/2)*centeredAreaMassPair M f (φ ∘ f)≤K₀ := by
    unfold K₀
    calc
      _ = ((n:ℝ)/2)*(t*centeredAreaMassPair M f (φ ∘ f)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  have h := restricted_valueBand_absorption hM hn hf hφ ht (by norm_num : 0≤(1:ℝ)) hK₀ hD hφd hBand hz' hDef'
  rw [mul_one] at h
  change (∫ x in {x | c ≤ |f x| ∧ |f x| ≤ C}, ‖surfaceGradient M f x‖^2 ∂selectedMeasure (areaProbability M) a q)≤_
  rw [selectedMeasure,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    areaProbability,Measure.restrict_smul,integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (area_pos hM).le),smul_eq_mul, div_eq_mul_inv]
  simpa only [t,div_eq_mul_inv,mul_comm ((area M)⁻¹)] using h

end YauGap.Normalization
