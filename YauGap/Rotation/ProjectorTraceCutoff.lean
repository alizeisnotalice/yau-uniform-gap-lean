module

public import YauGap.Rotation.ProjectorTraceScale

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal ContDiff Topology

namespace YauGap.Rotation

noncomputable section

/-- Restricting to an active patch only needs the growth hypothesis at centers in
that patch. An intersecting ball of radius s lies in a ball of radius 3s about one
such center. -/
theorem projector_restrict_measure_growth {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) (μ : Measure X) (K : Set X)
    {r κ : ℝ} (_hκ : 0 ≤ κ)
    (hGrowth : ∀ x ∈ K, ∀ s : ℝ, 0 < s → s ≤ 3 * r →
      μ (ball x s) ≤ ENNReal.ofReal (κ * s ^ n)) :
    ∀ s : ℝ, 0 < s → s ≤ r → ∀ x,
      μ.restrict K (closedBall x s) ≤ ENNReal.ofReal ((κ * 3 ^ n) * s ^ n) := by
  intro s hs hsr x
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
  by_cases h : (closedBall x s ∩ K).Nonempty
  · obtain ⟨y, hy, hyK⟩ := h
    have hsub : closedBall x s ∩ K ⊆ ball y (3 * s) := by
      rintro z ⟨hz, _⟩
      apply mem_ball.mpr
      refine (dist_triangle z x y).trans_lt ?_
      rw [dist_comm x y]
      linarith only [mem_closedBall.mp hz, mem_closedBall.mp hy, hs]
    refine ((measure_mono hsub).trans (hGrowth y hyK (3 * s) (by positivity) (by linarith))).trans_eq ?_
    rw [mul_pow, mul_assoc]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The localized Euclidean trace estimate, including the contribution from
differentiating the cutoff. Both volume energies are restricted to its support
neighborhood. -/
theorem projector_euclidean_trace_cutoff (n : ℕ) (hd : Module.finrank ℝ E = n + 1)
    {μ : Measure E} [SFinite μ] {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hGrowth : ∀ s : ℝ, 0 < s → s ≤ r → ∀ z,
      μ (closedBall z s) ≤ ENNReal.ofReal (κ * s ^ n))
    {K : Set E} (hK : IsClosed K) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψK : ∀ x ∉ K, ψ x = 0) (hψ₀ : ∀ x, ‖ψ x‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hDψ : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L / r)
    {Y : E → W} (hY : ContDiff ℝ 1 Y) (hY₂ : MemLp Y 2 volume)
    (hDY : MemLp (fderiv ℝ Y) 2 volume) :
    let V := (volume (closedBall (0 : E) 1)).toReal
    let E₀ := ∫⁻ x in K, ENNReal.ofReal (‖Y x‖ ^ 2)
    let E₁ := ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ Y x‖ ^ 2)
    (∫⁻ x, ENNReal.ofReal (‖ψ x • Y x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * κ / (V * r)) * E₀ +
      ENNReal.ofReal (8 * κ * r / V) * (ENNReal.ofReal (2 * (L / r) ^ 2) * E₀ + 2 * E₁) := by
  let U (x : E) := ψ x • Y x
  let v := (volume (closedBall (0 : E) 1)).toReal
  let a := 2 * (L / r) ^ 2
  let f (x : E) := ‖Y x‖ ^ 2
  let g (x : E) := ‖fderiv ℝ Y x‖ ^ 2
  let F := K.indicator f
  let G := K.indicator g
  let E₀ := ∫⁻ x in K, ENNReal.ofReal (f x)
  let E₁ := ∫⁻ x in K, ENNReal.ofReal (g x)
  have hUc : ContDiff ℝ 1 U := hψ.smul hY
  have hLr : 0 ≤ L / r := div_nonneg hL hr.le
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (sq_nonneg _)
  have hF (x : E) : 0 ≤ F x :=
    (indicator_nonneg (s := K) (f := f) fun _ _ ↦ sq_nonneg _) x
  have hG (x : E) : 0 ≤ G x :=
    (indicator_nonneg (s := K) (f := g) fun _ _ ↦ sq_nonneg _) x
  have hQ (x : E) : ‖U x‖ ^ 2 ≤ F x := by
    by_cases hx : x ∈ K
    · change ‖ψ x • Y x‖ ^ 2 ≤ K.indicator f x
      rw [indicator_of_mem hx]
      change ‖ψ x • Y x‖ ^ 2 ≤ ‖Y x‖ ^ 2
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ₀ x)
    · simp only [F, indicator_of_notMem hx, U, hψK x hx, zero_smul, norm_zero]
      norm_num
  have hD (x : E) : ‖fderiv ℝ U x‖ ^ 2 ≤ a * F x + 2 * G x := by
    by_cases hx : x ∈ K
    · have hDψY : fderiv ℝ U x =
          ψ x • fderiv ℝ Y x + (fderiv ℝ ψ x).smulRight (Y x) := by
        exact ((hψ.differentiable (by decide) x).hasFDerivAt.smul
          (hY.differentiable (by decide) x).hasFDerivAt).fderiv
      have hn : ‖fderiv ℝ U x‖ ≤ ‖fderiv ℝ Y x‖ + (L / r) * ‖Y x‖ := by
        rw [hDψY]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ₀ x)
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hDψ x) (norm_nonneg _)
      have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
      dsimp only [F, G]
      rw [indicator_of_mem hx, indicator_of_mem hx]
      dsimp only [a, f, g]
      nlinarith only [hh, sq_nonneg (‖fderiv ℝ Y x‖ - (L / r) * ‖Y x‖)]
    · have hn : U =ᶠ[𝓝 x] (0 : E → W) := by
        filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
        simp only [U, hψK z hz, zero_smul, Pi.zero_apply]
      have hDU := hn.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_zero] at hDU
      simp only [hDU, F, G, indicator_of_notMem hx, norm_zero, Pi.zero_apply]
      norm_num
  have hFi : Integrable F volume := (hY₂.integrable_norm_pow (by decide)).indicator hK.measurableSet
  have hGi : Integrable G volume := (hDY.integrable_norm_pow (by decide)).indicator hK.measurableSet
  have hU₂ : MemLp U 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hUc.continuous.aestronglyMeasurable).2
    refine hFi.mono' (hUc.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hQ x
  have hDU₂ : MemLp (fderiv ℝ U) 2 volume := by
    have hc := hUc.continuous_fderiv (by decide)
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    refine ((hFi.const_mul a).add (hGi.const_mul 2)).mono' (hc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hD x
  have hFin : (∫⁻ x, ENNReal.ofReal (F x)) = E₀ := by
    have he (x : E) : ENNReal.ofReal (F x) = K.indicator (fun x ↦ ENNReal.ofReal (f x)) x := by
      by_cases hx : x ∈ K
      · simp only [F, indicator_of_mem hx]
      · simp only [F, indicator_of_notMem hx, ENNReal.ofReal_zero]
    simp_rw [he, lintegral_indicator hK.measurableSet]
    rfl
  have hGin : (∫⁻ x, ENNReal.ofReal (G x)) = E₁ := by
    have he (x : E) : ENNReal.ofReal (G x) = K.indicator (fun x ↦ ENNReal.ofReal (g x)) x := by
      by_cases hx : x ∈ K
      · simp only [G, indicator_of_mem hx]
      · simp only [G, indicator_of_notMem hx, ENNReal.ofReal_zero]
    simp_rw [he, lintegral_indicator hK.measurableSet]
    rfl
  have hU0 : (∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2)) ≤ E₀ := by
    rw [← hFin]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hQ x)
  have hU1 : (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ U x‖ ^ 2)) ≤ ENNReal.ofReal a * E₀ + 2 * E₁ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (F x) + 2 * ENNReal.ofReal (G x) := by
        apply lintegral_mono
        intro x
        change _ ≤ ENNReal.ofReal a * ENNReal.ofReal (F x) + 2 * ENNReal.ofReal (G x)
        have h₂ : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h₂, ← ENNReal.ofReal_mul ha,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (mul_nonneg ha (hF x)) (mul_nonneg (by norm_num) (hG x))]
        exact ENNReal.ofReal_le_ofReal (hD x)
      _ = _ := by
        have hM : Measurable (fun x ↦ ENNReal.ofReal a * ENNReal.ofReal (F x)) :=
          measurable_const.mul (((hY.continuous.norm.pow 2).measurable.indicator
            hK.measurableSet).ennreal_ofReal)
        rw [lintegral_add_left hM, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by norm_num), hFin, hGin]
  have htrace := projector_euclidean_trace_scale n hd hr hκ hGrowth hUc hU₂ hDU₂
  dsimp only
  refine htrace.trans (add_le_add (mul_le_mul' le_rfl hU0) (mul_le_mul' le_rfl hU1))

end

end YauGap.Rotation
