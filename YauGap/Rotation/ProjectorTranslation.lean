module

public import YauGap.Rotation.ProjectorSmoothing
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Translation by a vector of length h costs at most h times one derivative in L².
The proof uses the fundamental theorem of calculus on each segment and then Fubini
and translation invariance over the whole Euclidean chart. -/
theorem projector_translation_l2_sq_le {Y : E → W} (hY : ContDiff ℝ 1 Y)
    (hDY : MemLp (fderiv ℝ Y) 2 volume) (v : E) :
    (∫ x, ‖Y (x + v) - Y x‖ ^ 2) ≤ ‖v‖ ^ 2 * ∫ x, ‖fderiv ℝ Y x‖ ^ 2 := by
  let A := fderiv ℝ Y
  let m : Measure ℝ := volume.restrict (Ioc 0 1)
  have hm : IsProbabilityMeasure m := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]⟩
  have hAc : Continuous A := hY.continuous_fderiv (by decide)
  have hI : Integrable (fun x ↦ ‖A x‖ ^ 2) volume :=
    hDY.integrable_norm_pow (by decide)
  let g (x : E) (s : ℝ) := ‖A (x + s • v)‖ ^ 2
  have hPoint (x : E) : ‖Y (x + v) - Y x‖ ^ 2 ≤ ‖v‖ ^ 2 * ∫ s, g x s ∂m := by
    have hγ (s : ℝ) : HasDerivAt (fun a : ℝ ↦ x + a • v) v s := by
      have he : ((fun _ : ℝ ↦ x) + fun a : ℝ ↦ a • v) = (fun a : ℝ ↦ x + a • v) := by
        funext a
        rfl
      simpa only [he, one_smul, zero_add] using
        (hasDerivAt_const s x).add ((hasDerivAt_id' s).smul_const v)
    have hZ (s : ℝ) : HasDerivAt (fun a : ℝ ↦ Y (x + a • v)) (A (x + s • v) v) s :=
      ((hY.differentiable (by decide) (x + s • v)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    have hA : Continuous (fun s : ℝ ↦ A (x + s • v)) :=
      hAc.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hD : Continuous (fun s : ℝ ↦ A (x + s • v) v) := hA.clm_apply continuous_const
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hZ s)
      (hD.intervalIntegrable (0 : ℝ) 1)
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hFTC
    have hEq : (∫ s, A (x + s • v) v ∂m) = Y (x + v) - Y x := by
      simpa only [one_smul, zero_smul, add_zero] using hFTC
    have hDA : MemLp (fun s : ℝ ↦ A (x + s • v)) 2 m := by
      apply (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2
      exact ((hA.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hDAn : Integrable (fun s : ℝ ↦ ‖A (x + s • v)‖) m :=
      (hDA.integrable (by norm_num)).norm
    have hDn : Integrable (fun s : ℝ ↦ ‖A (x + s • v) v‖) m :=
      ((hD.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hCS := integral_norm_le_sqrt_measure_mul_sqrt_energy (m := m) hDA
    have hL1 : (∫ s, ‖A (x + s • v)‖ ∂m) ≤ √(∫ s, g x s ∂m) := by
      simpa only [measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul] using hCS
    have hBound : ‖Y (x + v) - Y x‖ ≤ ‖v‖ * √(∫ s, g x s ∂m) := by
      calc
        _ ≤ ∫ s, ‖A (x + s • v) v‖ ∂m := by rw [← hEq]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ s, ‖v‖ * ‖A (x + s • v)‖ ∂m :=
          integral_mono hDn (hDAn.const_mul _) fun s ↦ by
            rw [mul_comm]
            exact (A (x + s • v)).le_opNorm v
        _ = ‖v‖ * (∫ s, ‖A (x + s • v)‖ ∂m) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
    have hb := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun s ↦ sq_nonneg _)] at hb
    exact hb
  have hgm : AEStronglyMeasurable (Function.uncurry g) (volume.prod m) :=
    ((hAc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm.pow 2).aestronglyMeasurable
  have hShift (s : ℝ) : Integrable (fun x ↦ g x s) volume :=
    (measurePreserving_add_right volume (s • v)).integrable_comp_of_integrable hI
  have hShiftEq (s : ℝ) : (∫ x, g x s) = ∫ x, ‖A x‖ ^ 2 :=
    (measurePreserving_add_right volume (s • v)).integral_comp'
      (f := MeasurableEquiv.addRight (s • v)) (fun x ↦ ‖A x‖ ^ 2)
  have hProd : Integrable (Function.uncurry g) (volume.prod m) :=
    (integrable_prod_iff' hgm).mpr ⟨Filter.Eventually.of_forall hShift, by
      have he : (fun s : ℝ ↦ ∫ x : E, ‖Function.uncurry g (x, s)‖) =
          (fun s : ℝ ↦ ∫ x : E, g x s) := by
        funext s
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [he]
      simp only [hShiftEq]
      exact integrable_const _⟩
  have hRight : Integrable (fun x ↦ ‖v‖ ^ 2 * ∫ s, g x s ∂m) volume :=
    hProd.integral_prod_left.const_mul _
  have hLcm : Continuous (fun x ↦ ‖Y (x + v) - Y x‖ ^ 2) :=
    (((hY.continuous.comp (continuous_id.add continuous_const)).sub hY.continuous).norm).pow 2
  have hLeft : Integrable (fun x ↦ ‖Y (x + v) - Y x‖ ^ 2) volume := by
    refine hRight.mono' hLcm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint x
  calc
    _ ≤ ∫ x, ‖v‖ ^ 2 * ∫ s, g x s ∂m := integral_mono hLeft hRight hPoint
    _ = ‖v‖ ^ 2 * ∫ s, ∫ x, g x s ∂volume ∂m := by
      rw [integral_const_mul, integral_integral_swap hProd]
    _ = _ := by simp only [hShiftEq, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, A]

end

end YauGap.Rotation
