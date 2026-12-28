module

public import YauGap.Rotation.ProjectorMollification
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- A probability average of translations supported in a compact ball is an L²
contraction and remains in L². -/
theorem projector_averageTranslations_memLp_two {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : Continuous Y) (hY₂ : MemLp Y 2 volume) :
    MemLp (projectorAverageTranslations m r Y) 2 volume ∧
      (∫ x, ‖projectorAverageTranslations m r Y x‖ ^ 2) ≤ ∫ x, ‖Y x‖ ^ 2 := by
  let F (x z : E) := Y (x + r • z)
  let g (x z : E) := ‖F x z‖ ^ 2
  let I := ∫ x, ‖Y x‖ ^ 2
  have hmc : m.restrict (closedBall (0 : E) 1) = m := Measure.restrict_eq_self_of_ae_mem hm
  have hGc : Continuous (Function.uncurry F) :=
    hY.comp (continuous_fst.add (continuous_const.smul continuous_snd))
  have hPoint (x : E) : ‖projectorAverageTranslations m r Y x‖ ^ 2 ≤ ∫ z, g x z ∂m := by
    have hc : Continuous (F x) :=
      hY.comp (continuous_const.add (continuous_const.smul continuous_id))
    have hF₂ : MemLp (F x) 2 m := by
      apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      rw [← hmc]
      exact (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hNorm : (∫ z, ‖F x z‖ ∂m) ≤ √(∫ z, g x z ∂m) := by
      simpa only [measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul] using
        integral_norm_le_sqrt_measure_mul_sqrt_energy hF₂
    have hBound : ‖projectorAverageTranslations m r Y x‖ ≤ √(∫ z, g x z ∂m) :=
      (norm_integral_le_integral_norm (F x)).trans hNorm
    have h := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  have hG (z : E) : Integrable (fun x ↦ g x z) volume := by
    have hMem : MemLp (fun x ↦ F x z) 2 volume :=
      hY₂.comp_measurePreserving (measurePreserving_add_right volume (r • z))
    exact hMem.integrable_norm_pow (by decide)
  have hshift (z : E) : (∫ x, g x z) = I :=
    (measurePreserving_add_right volume (r • z)).integral_comp'
      (f := MeasurableEquiv.addRight (r • z)) (fun x ↦ ‖Y x‖ ^ 2)
  have hGa : AEStronglyMeasurable (Function.uncurry g) (volume.prod m) :=
    (hGc.norm.pow 2).aestronglyMeasurable
  have hProd : Integrable (Function.uncurry g) (volume.prod m) := by
    apply (integrable_prod_iff' hGa).mpr
    refine ⟨Filter.Eventually.of_forall hG, ?_⟩
    have he : (fun z : E ↦ ∫ x : E, ‖Function.uncurry g (x, z)‖) =
        (fun _ : E ↦ I) := by
      funext z
      rw [← hshift z]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [he]
    exact integrable_const _
  have hFa : AEStronglyMeasurable (Function.uncurry F) (volume.prod m) := hGc.aestronglyMeasurable
  have hLeftMeas : AEStronglyMeasurable (fun x ↦ ‖projectorAverageTranslations m r Y x‖ ^ 2)
      volume := (hFa.integral_prod_right'.norm.pow 2)
  have hRight : Integrable (fun x ↦ ∫ z, g x z ∂m) volume := hProd.integral_prod_left
  have hLeft : Integrable (fun x ↦ ‖projectorAverageTranslations m r Y x‖ ^ 2) volume :=
    hRight.mono' hLeftMeas (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint x)
  have hAvgMeas : AEStronglyMeasurable (projectorAverageTranslations m r Y) volume :=
    hFa.integral_prod_right'
  refine ⟨(memLp_two_iff_integrable_sq_norm hAvgMeas).2 hLeft, ?_⟩
  calc
    _ ≤ ∫ x, ∫ z, g x z ∂m := integral_mono hLeft hRight hPoint
    _ = ∫ z, ∫ x, g x z ∂volume ∂m := integral_integral_swap hProd
    _ = _ := by simp only [hshift, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul, I]

omit [CompleteSpace W] in
theorem projector_averageTranslations_l2_sq_le {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : Continuous Y) (hY₂ : MemLp Y 2 volume) :
    (∫ x, ‖projectorAverageTranslations m r Y x‖ ^ 2) ≤ ∫ x, ‖Y x‖ ^ 2 :=
  (projector_averageTranslations_memLp_two hm r hY hY₂).2

omit [CompleteSpace W] in
theorem continuous_projectorAverageTranslations {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : Continuous Y) : Continuous (projectorAverageTranslations m r Y) := by
  let F (x z : E) := Y (x + r • z)
  have hFc : Continuous (Function.uncurry F) :=
    hY.comp (continuous_fst.add (continuous_const.smul continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := m) hFc
    (isCompact_closedBall (0 : E) 1)
  rw [Measure.restrict_eq_self_of_ae_mem hm] at h
  exact h

omit [CompleteSpace W] in
/-- Differentiate the chart average by averaging the actual derivatives. -/
theorem hasFDerivAt_projectorAverageTranslations {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : ContDiff ℝ 1 Y) (x : E) :
    HasFDerivAt (projectorAverageTranslations m r Y)
      (projectorAverageTranslations m r (fderiv ℝ Y) x) x := by
  let F (x z : E) := Y (x + r • z)
  let k := closedBall (0 : E) 1
  have hmc : m.restrict k = m := Measure.restrict_eq_self_of_ae_mem hm
  have hF : ContDiff ℝ 1 (Function.uncurry F) :=
    hY.comp (contDiff_fst.add (contDiff_const.smul contDiff_snd))
  have h := hasFDerivAt_integral_of_contDiffOn (μ := m) (x₀ := x) (f := F)
    (show univ ∈ 𝓝 x from univ_mem) (isCompact_closedBall (0 : E) 1)
    (measure_ne_top m k) (subset_refl k) hF.contDiffOn
  have he (z : E) : fderiv ℝ (fun a ↦ F a z) x = fderiv ℝ Y (x + r • z) := by
    have h₀ : HasFDerivAt (fun a : E ↦ a + r • z) (1 : E →L[ℝ] E) x :=
      (hasFDerivAt_id x).add_const _
    have hh := (hY.differentiable (by decide) (x + r • z)).hasFDerivAt.comp x h₀
    have hEq : (Y ∘ fun a : E ↦ a + r • z) = (fun a : E ↦ F a z) := by
      funext a
      rfl
    rw [hEq] at hh
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] using hh.fderiv
  rw [hmc] at h
  simp_rw [he] at h
  exact h

omit [CompleteSpace W] in
theorem contDiff_one_projectorAverageTranslations {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (projectorAverageTranslations m r Y) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_projectorAverageTranslations hm r
    (hY.continuous_fderiv (by decide)), hasFDerivAt_projectorAverageTranslations hm r hY⟩

omit [CompleteSpace W] in
/-- Euclidean smoothing preserves the first derivative L² bound. -/
theorem projector_averageTranslations_fderiv_l2_sq_le {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) (r : ℝ) {Y : E → W}
    (hY : ContDiff ℝ 1 Y) (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    (∫ x, ‖fderiv ℝ (projectorAverageTranslations m r Y) x‖ ^ 2) ≤ ∫ x, ‖fderiv ℝ Y x‖ ^ 2 := by
  simp_rw [fun x ↦ (hasFDerivAt_projectorAverageTranslations hm r hY x).fderiv]
  exact projector_averageTranslations_l2_sq_le hm r (hY.continuous_fderiv (by decide)) hDY

end

end YauGap.Rotation
