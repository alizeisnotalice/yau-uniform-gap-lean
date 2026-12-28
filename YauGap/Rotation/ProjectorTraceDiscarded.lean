module

public import YauGap.Rotation.ProjectorTraceScale

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The squared trace of the part discarded by smoothing at scale εr is bounded by
a constant times εσ, times the original first-derivative energy. Both the smoothing
approximation and upper-growth trace inequality are applied at their actual scales. -/
theorem projector_discarded_smoothing_trace (n : ℕ) (hd : Module.finrank ℝ E = n + 1)
    {μ : Measure E} [SFinite μ] {r ε σ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hGrowth : ∀ s : ℝ, 0 < s → s ≤ ε * r → ∀ z,
      μ (closedBall z s) ≤ ENNReal.ofReal ((σ / r) * s ^ n))
    {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) {Y : E → W} (hY : ContDiff ℝ 1 Y)
    (hY₂ : MemLp Y 2 volume) (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    (∫⁻ y, ENNReal.ofReal (‖projectorAverageTranslations m (ε * r) Y y - Y y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (34 * ε * σ / (volume (closedBall (0 : E) 1)).toReal) *
        ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ Y z‖ ^ 2) := by
  let s := ε * r
  let κ := σ / r
  let Y' := projectorAverageTranslations m s Y
  let U (y : E) := Y' y - Y y
  let V := (volume (closedBall (0 : E) 1)).toReal
  let A := fderiv ℝ Y
  let A' := projectorAverageTranslations m s A
  let J := ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2)
  have hs : 0 < s := mul_pos hε hr
  have hκ : 0 ≤ κ := div_nonneg hσ hr.le
  have hv : 0 < V := projector_unitBall_volume_pos E
  have hY'c : ContDiff ℝ 1 Y' := contDiff_one_projectorAverageTranslations hm s hY
  have hUc : ContDiff ℝ 1 U := hY'c.sub hY
  have hU₂ : MemLp U 2 volume :=
    (projector_averageTranslations_memLp_two hm s hY.continuous hY₂).1.sub hY₂
  have hA' (x : E) : fderiv ℝ Y' x = A' x :=
    (hasFDerivAt_projectorAverageTranslations hm s hY x).fderiv
  have hDU (x : E) : fderiv ℝ U x = A' x - A x := by
    rw [show U = Y' - Y from rfl, fderiv_sub (hY'c.differentiable (by decide) x)
      (hY.differentiable (by decide) x), hA']
  have hA'₂ : MemLp A' 2 volume :=
    (projector_averageTranslations_memLp_two hm s (hY.continuous_fderiv (by decide)) hDY).1
  have hDU₂ : MemLp (fderiv ℝ U) 2 volume := by
    have he : fderiv ℝ U = A' - A := by funext x; exact hDU x
    rw [he]
    exact hA'₂.sub hDY
  have hUL : (∫⁻ y, ENNReal.ofReal (‖U y‖ ^ 2)) ≤ ENNReal.ofReal (s ^ 2) * J := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal
      (hU₂.integrable_norm_pow (by decide : 2 ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h₂ := ofReal_integral_eq_lintegral_ofReal
      (hDY.integrable_norm_pow (by decide : 2 ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    change _ ≤ ENNReal.ofReal (s ^ 2) * (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2))
    rw [← h₁, ← h₂, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (projector_mollification_error_sq hm hs.le hY hY₂ hDY)
  have hAL : (∫⁻ x, ENNReal.ofReal (‖A' x‖ ^ 2)) ≤ J := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal
      (hA'₂.integrable_norm_pow (by decide : 2 ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h₂ := ofReal_integral_eq_lintegral_ofReal
      (hDY.integrable_norm_pow (by decide : 2 ≠ 0)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    change _ ≤ ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2)
    rw [← h₁, ← h₂]
    exact ENNReal.ofReal_le_ofReal
      (projector_averageTranslations_l2_sq_le hm s (hY.continuous_fderiv (by decide)) hDY)
  have hDUL : (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ U y‖ ^ 2)) ≤ 4 * J := by
    calc
      _ ≤ ∫⁻ y, (2 : ℝ≥0∞) * ENNReal.ofReal (‖A' y‖ ^ 2) +
          2 * ENNReal.ofReal (‖A y‖ ^ 2) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (‖fderiv ℝ U y‖ ^ 2) ≤
          (2 : ℝ≥0∞) * ENNReal.ofReal (‖A' y‖ ^ 2) + 2 * ENNReal.ofReal (‖A y‖ ^ 2)
        have ht : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [hDU, ht, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A' y) (A y)) 2
        nlinarith only [hh, sq_nonneg (‖A' y‖ - ‖A y‖)]
      _ = 2 * (∫⁻ y, ENNReal.ofReal (‖A' y‖ ^ 2)) + 2 * J := by
        have hc := continuous_projectorAverageTranslations hm s (hY.continuous_fderiv (by decide))
        have hfm : Measurable (fun y : E ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (‖A' y‖ ^ 2)) :=
          measurable_const.mul (hc.norm.pow 2).measurable.ennreal_ofReal
        rw [lintegral_add_left hfm, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * J + 2 * J := add_le_add (mul_le_mul' le_rfl hAL) le_rfl
      _ = _ := by rw [← add_mul]; norm_num
  have htrace := projector_euclidean_trace_scale n hd hs hκ hGrowth hUc hU₂ hDU₂
  calc
    _ ≤ ENNReal.ofReal (2 * κ / (V * s)) * (ENNReal.ofReal (s ^ 2) * J) +
        ENNReal.ofReal (8 * κ * s / V) * (4 * J) :=
      htrace.trans (add_le_add (mul_le_mul' le_rfl hUL) (mul_le_mul' le_rfl hDUL))
    _ = _ := by
      change ENNReal.ofReal (2 * κ / (V * s)) * (ENNReal.ofReal (s ^ 2) * J) +
        ENNReal.ofReal (8 * κ * s / V) * (4 * J) = ENNReal.ofReal (34 * ε * σ / V) * J
      have h₄ : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      have ha : 0 ≤ 2 * κ / (V * s) := by positivity
      have hb : 0 ≤ 8 * κ * s / V := by positivity
      rw [h₄, ← mul_assoc (ENNReal.ofReal (2 * κ / (V * s))),
        ← mul_assoc (ENNReal.ofReal (8 * κ * s / V)), ← add_mul,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hEq : (2 * κ / (V * s)) * s ^ 2 + (8 * κ * s / V) * 4 = 34 * ε * σ / V := by
        dsimp only [κ, s]
        field_simp
        ring
      rw [hEq]

end

end YauGap.Rotation
