module

public import YauGap.Rotation.ProjectorTranslation

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Smooth or nonsmooth compactly supported averaging of translations. For a
smooth probability density this is chart mollification at scale r. -/
def projectorAverageTranslations (m : Measure E) (r : ℝ) (Y : E → W) (x : E) : W :=
  ∫ z, Y (x + r • z) ∂m

/-- The discarded part of a Euclidean chart mollification has L² norm at most the
smoothing radius times the L² norm of the first derivative. -/
theorem projector_mollification_error_sq {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) {r : ℝ} (hr : 0 ≤ r)
    {Y : E → W} (hY : ContDiff ℝ 1 Y) (hY₂ : MemLp Y 2 volume)
    (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    (∫ x, ‖projectorAverageTranslations m r Y x - Y x‖ ^ 2) ≤
      r ^ 2 * ∫ x, ‖fderiv ℝ Y x‖ ^ 2 := by
  let I := ∫ x, ‖fderiv ℝ Y x‖ ^ 2
  let e (x z : E) := Y (x + r • z) - Y x
  let g (x z : E) := ‖e x z‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  have hc (x : E) : Continuous (fun z ↦ Y (x + r • z)) :=
    hY.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))
  have hmc : m.restrict (closedBall (0 : E) 1) = m :=
    Measure.restrict_eq_self_of_ae_mem hm
  have hPoint (x : E) : ‖projectorAverageTranslations m r Y x - Y x‖ ^ 2 ≤ ∫ z, g x z ∂m := by
    have hYint : Integrable (fun z ↦ Y (x + r • z)) m := by
      rw [← hmc]
      exact (hc x).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hec : Continuous (e x) := (hc x).sub continuous_const
    have hE₂ : MemLp (e x) 2 m := by
      apply (memLp_two_iff_integrable_sq_norm hec.aestronglyMeasurable).2
      rw [← hmc]
      exact (hec.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have heq : (∫ z, e x z ∂m) = projectorAverageTranslations m r Y x - Y x := by
      rw [show e x = (fun z ↦ Y (x + r • z)) - (fun _ ↦ Y x) from rfl,
        integral_sub' hYint (integrable_const _), integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rfl
    have hs : ‖projectorAverageTranslations m r Y x - Y x‖ ≤ √(∫ z, g x z ∂m) := by
      rw [← heq]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul] using
        integral_norm_le_sqrt_measure_mul_sqrt_energy hE₂
    have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hh
  have hshift (z : E) : (∫ x, g x z) ≤ ‖r • z‖ ^ 2 * I :=
    projector_translation_l2_sq_le hY hDY (r • z)
  have hshift' : ∀ᵐ z ∂m, (∫ x, g x z) ≤ r ^ 2 * I := by
    filter_upwards [hm] with z hz
    have hz' : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hnorm : ‖r • z‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_of_le_one_right hr hz'
    exact (hshift z).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hI)
  have hF (z : E) : Integrable (fun x ↦ g x z) volume := by
    have hSub : MemLp (fun x ↦ e x z) 2 volume :=
      (hY₂.comp_measurePreserving (measurePreserving_add_right volume (r • z))).sub hY₂
    exact hSub.integrable_norm_pow (by decide)
  have hGc : Continuous (Function.uncurry e) :=
    (hY.continuous.comp (continuous_fst.add (continuous_const.smul continuous_snd))).sub
      (hY.continuous.comp continuous_fst)
  have hGa : AEStronglyMeasurable (Function.uncurry g) (volume.prod m) :=
    (hGc.norm.pow 2).aestronglyMeasurable
  have hinner : Integrable (fun z ↦ ∫ x, g x z) m := by
    refine (integrable_const (r ^ 2 * I)).mono' hGa.prod_swap.integral_prod_right' ?_
    filter_upwards [hshift'] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hz
  have hProd : Integrable (Function.uncurry g) (volume.prod m) := by
    apply (integrable_prod_iff' hGa).mpr
    refine ⟨Filter.Eventually.of_forall hF, ?_⟩
    have he : (fun z : E ↦ ∫ x : E, ‖Function.uncurry g (x, z)‖) =
        (fun z : E ↦ ∫ x : E, g x z) := by
      funext z
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    exact he ▸ hinner
  have hEc : AEStronglyMeasurable (Function.uncurry e) (volume.prod m) := hGc.aestronglyMeasurable
  have hP := hEc.integral_prod_right' 
  have hm₂ : AEStronglyMeasurable (fun x ↦ ‖projectorAverageTranslations m r Y x - Y x‖ ^ 2)
      volume := by
    have hEq (x : E) : (∫ z, e x z ∂m) = projectorAverageTranslations m r Y x - Y x := by
      have hYint : Integrable (fun z ↦ Y (x + r • z)) m := by
        rw [← hmc]
        exact (hc x).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      rw [show e x = (fun z ↦ Y (x + r • z)) - (fun _ ↦ Y x) from rfl,
        integral_sub' hYint (integrable_const _), integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rfl
    have hP' : AEStronglyMeasurable (fun x ↦ ∫ z, e x z ∂m) (volume : Measure E) := hP
    simp only [hEq] at hP'
    exact hP'.norm.pow 2
  have hRight : Integrable (fun x ↦ ∫ z, g x z ∂m) volume := hProd.integral_prod_left
  have hLeft : Integrable (fun x ↦ ‖projectorAverageTranslations m r Y x - Y x‖ ^ 2) volume :=
    hRight.mono' hm₂ (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint x)
  calc
    _ ≤ ∫ x, ∫ z, g x z ∂m := integral_mono hLeft hProd.integral_prod_left hPoint
    _ = ∫ z, ∫ x, g x z ∂volume ∂m := integral_integral_swap hProd
    _ ≤ ∫ _ : E, r ^ 2 * I ∂m := integral_mono_ae hinner (integrable_const _) hshift'
    _ = _ := by simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, I]

end

end YauGap.Rotation
