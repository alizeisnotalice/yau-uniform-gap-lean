module

public import YauGap.Rotation.ProjectorTraceRadial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal ContDiff Pointwise

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The probability measure obtained by restricting volume to the unit ball. -/
def projectorUnitBallProbability (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (volume (closedBall (0 : E) 1))⁻¹ • volume.restrict (closedBall 0 1)

theorem projector_unitBall_volume_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < (volume (closedBall (0 : E) 1)).toReal := by
  exact ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume (show (ball (0 : E) 1).Nonempty from
      ⟨0, mem_ball_self zero_lt_one⟩)).trans_le (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne

instance projectorUnitBallProbability_isProbability :
    IsProbabilityMeasure (projectorUnitBallProbability E) where
  measure_univ := by
    have ht : volume (closedBall (0 : E) 1) ≠ ⊤ :=
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
    have h₀ : volume (closedBall (0 : E) 1) ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp (projector_unitBall_volume_pos E)).1.ne'
    rw [projectorUnitBallProbability, smul_apply, smul_eq_mul, restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel h₀ ht]

omit [Nontrivial E] in
theorem ae_mem_projectorUnitBallProbability :
    ∀ᵐ z ∂projectorUnitBallProbability E, z ∈ closedBall (0 : E) 1 := by
  rw [ae_iff]
  change projectorUnitBallProbability E (closedBall (0 : E) 1)ᶜ = 0
  rw [projectorUnitBallProbability, smul_apply, smul_eq_mul,
    Measure.restrict_apply isClosed_closedBall.measurableSet.compl, compl_inter_self, measure_empty, mul_zero]

omit [Nontrivial E] in
/-- Dilation and translation of the normalized unit ball give a normalized ball
average at the stated radius and center. -/
theorem projectorAverageTranslations_unitBall_eq (Y : E → W) {r : ℝ} (hr : 0 < r) (x : E) :
    projectorAverageTranslations (projectorUnitBallProbability E) r Y x =
      (volume (closedBall (0 : E) 1)).toReal⁻¹ • projectorLocalConvolution (fun _ ↦ 1) r Y x := by
  have hpre : (fun z : E ↦ x + z) ⁻¹' closedBall x r = closedBall (0 : E) r := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have hT := (measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding Y (closedBall x r)
  change (∫ z in (fun z : E ↦ x + z) ⁻¹' closedBall x r, Y (x + z)) =
    (∫ z in closedBall x r, Y z) at hT
  rw [hpre] at hT
  have hScale := Measure.setIntegral_comp_smul_of_pos (volume : Measure E)
    (fun z : E ↦ Y (x + z)) (closedBall (0 : E) 1) hr
  rw [smul_unitClosedBall, Real.norm_of_nonneg hr.le, hT] at hScale
  rw [projectorAverageTranslations, projectorUnitBallProbability, integral_smul_measure,
    ENNReal.toReal_inv, hScale, projectorLocalConvolution]
  simp only [mul_one, integral_smul]

/-- The growth estimate for ball averages in the probability normalization used in
the radial trace inequality. -/
theorem projector_probabilityBall_trace_energy (n : ℕ) (hd : Module.finrank ℝ E = n + 1)
    {μ : Measure E} [SFinite μ] {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hGrowth : ∀ z, μ (closedBall z r) ≤ ENNReal.ofReal (κ * r ^ n))
    {Y : E → W} (hYc : Continuous Y) (hY : MemLp Y 2 volume) :
    (∫⁻ y, ENNReal.ofReal
      (‖projectorAverageTranslations (projectorUnitBallProbability E) r Y y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (κ / ((volume (closedBall (0 : E) 1)).toReal * r)) *
        ∫⁻ z, ENNReal.ofReal (‖Y z‖ ^ 2) := by
  let V := (volume (closedBall (0 : E) 1)).toReal
  have hV : 0 < V := projector_unitBall_volume_pos E
  have hEq (y : E) : ENNReal.ofReal
      (‖projectorAverageTranslations (projectorUnitBallProbability E) r Y y‖ ^ 2) =
      ENNReal.ofReal ((V⁻¹) ^ 2) *
        ENNReal.ofReal (‖projectorLocalConvolution (fun _ ↦ 1) r Y y‖ ^ 2) := by
    rw [projectorAverageTranslations_unitBall_eq Y hr, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hV.le), mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hEq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' (le_refl _) (projector_ballAverage_trace_energy n hd hr hκ hGrowth hYc hY)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have he : (V⁻¹) ^ 2 * (V * κ / r) = κ / (V * r) := by field_simp
  rw [he]

end

end YauGap.Rotation
