module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace YauGap.Rotation

/-- The upper half of the Euclidean unit disk in the axial and transverse-radius
coordinates used to compute the spherical radial Jacobian. -/
def upperRadialDisk : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

private theorem measurableSet_upperRadialDisk : MeasurableSet upperRadialDisk :=
  ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).measurableSet

private theorem polarCoord_symm_sq_add_sq (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  calc
    _ = p.1 ^ 2 * (sin p.2 ^ 2 + cos p.2 ^ 2) := by
      change (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = _
      ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

private theorem polar_upperRadialDisk_iff {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ upperRadialDisk ↔ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 π := by
  change (0 < p.1 ∧ -π < p.2 ∧ p.2 < π) at hp
  have hsin : 0 < p.1 * Real.sin p.2 ↔ 0 < p.2 := by
    rw [mul_pos_iff_of_pos_left hp.1]
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hn) hp.2.1.le)) h
    · exact fun h ↦ Real.sin_pos_of_pos_of_lt_pi h hp.2.2
  change (0 < p.1 * Real.sin p.2 ∧
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < 1) ↔ _
  have hpow : p.1 ^ 2 < 1 ↔ p.1 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hp.1.le (zero_le_one : (0 : ℝ) ≤ 1))
  rw [polarCoord_symm_sq_add_sq, hpow, hsin]
  exact ⟨fun h ↦ ⟨⟨hp.1, h.2⟩, h.1, hp.2.2⟩, fun h ↦ ⟨h.2.1, h.1.2⟩⟩

/-- The spherical angular Jacobian follows from ordinary two-dimensional polar
substitution after integrating the `n` transverse radial powers. -/
theorem lintegral_upperRadialDisk_angle (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in upperRadialDisk,
      ENNReal.ofReal (p.2 ^ n) * f (Real.arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2)))) =
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) *
        (∫⁻ θ in Ioo 0 π, ENNReal.ofReal (Real.sin θ ^ n) * f θ) := by
  let T := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 π
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.2 ^ n) * f (Real.arccos (p.1 / √(p.1 ^ 2 + p.2 ^ 2)))
  let A : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (n + 1))
  let B : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.sin θ ^ n) * f θ
  have hTm : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hTs : T ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, (neg_lt_zero.mpr pi_pos).trans hp.2.1, hp.2.2⟩
  have hA : Measurable A := ((continuous_id.pow _).measurable).ennreal_ofReal
  have hB : Measurable B := ((Real.continuous_sin.pow _).measurable).ennreal_ofReal.mul hf
  have hR : (∫⁻ r in Ioo (0 : ℝ) 1, A r) = ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
    have hInt : IntegrableOn (fun r : ℝ ↦ r ^ (n + 1)) (Ioo 0 1) :=
      ((continuous_id.pow _).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self
    have hNN : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun r : ℝ ↦ r ^ (n + 1)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr ↦ pow_nonneg hr.1.le _)
    change (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (n + 1))) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num [Nat.cast_add, add_assoc]
  change (∫⁻ p in upperRadialDisk, g p) = _
  rw [← lintegral_indicator measurableSet_upperRadialDisk, ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p in polarCoord.target, T.indicator (fun p ↦ A p.1 * B p.2) p := by
      apply setLIntegral_congr_fun (polarCoord.open_target.measurableSet)
      intro p hp
      change ENNReal.ofReal p.1 • upperRadialDisk.indicator g (polarCoord.symm p) = _
      by_cases h : p ∈ T
      · have hD := (polar_upperRadialDisk_iff hp).mpr h
        have hr : 0 < p.1 := h.1.1
        rw [indicator_of_mem hD, indicator_of_mem h]
        unfold g A B
        rw [polarCoord_symm_sq_add_sq, Real.sqrt_sq hr.le]
        change ENNReal.ofReal p.1 * (ENNReal.ofReal ((p.1 * Real.sin p.2) ^ n) *
          f (Real.arccos (p.1 * Real.cos p.2 / p.1))) =
            ENNReal.ofReal (p.1 ^ (n + 1)) * (ENNReal.ofReal (Real.sin p.2 ^ n) * f p.2)
        rw [mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos h.2.1.le h.2.2.le,
          mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _), pow_succ,
          ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        ac_rfl
      · have hD := (polar_upperRadialDisk_iff hp).not.mpr h
        rw [indicator_of_notMem hD, indicator_of_notMem h, smul_zero]
    _ = ∫⁻ p in T, A p.1 * B p.2 := by
      rw [lintegral_indicator hTm, Measure.restrict_restrict hTm, inter_eq_left.mpr hTs]
    _ = _ := by
      unfold T
      change (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 π, A p.1 * B p.2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
      rw [← Measure.prod_restrict, lintegral_prod_mul hA.aemeasurable hB.aemeasurable, hR]

end YauGap.Rotation
