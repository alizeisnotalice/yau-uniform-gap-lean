module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace YauGap.Spectral

/-- Uniform approximability by bounded finite-dimensional families gives
strong subsequential compactness in the actual norm topology. -/
theorem normal_chain_compact_of_finite_dimensional_approximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℕ → E)
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ ∃ (v : ℕ → V) (C : ℝ),
        (∀ i, ‖v i‖ ≤ C) ∧ ∀ i, ‖u i - (v i : E)‖ < ε) :
    ∃ W : E, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => u (s i)) atTop (𝓝 W) := by
  have hTot : TotallyBounded (range u) := by
    refine Metric.totallyBounded_iff.mpr ?_
    intro ε hε
    obtain ⟨V, hV, v, C, hBound, hdist⟩ := hApprox (ε / 2) (by linarith)
    let : FiniteDimensional ℝ V := hV
    let K : Set E := Subtype.val '' Metric.closedBall (0 : V) C
    have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_subtypeVal
    obtain ⟨centers, hfinite, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
      (ε / 2) (by linarith)
    refine ⟨centers, hfinite, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hiK : (v i : E) ∈ K := by
      refine ⟨v i, ?_, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hBound i
    obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp (hcover hiK)
    have h₁ : dist (u i) (v i : E) < ε / 2 := by
      simpa only [dist_eq_norm] using hdist i
    have h₂ : dist (v i : E) c < ε / 2 := hci
    refine mem_iUnion₂.mpr ⟨c, hc, ?_⟩
    have ht := dist_triangle (u i) (v i : E) c
    change dist (u i) c < ε
    linarith
  have hCompact : IsCompact (closure (range u)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot.closure, isClosed_closure.isComplete⟩
  obtain ⟨W, _, s, hs, hlim⟩ := hCompact.isSeqCompact (fun i => subset_closure (mem_range_self i))
  exact ⟨W, s, hs, hlim⟩

/-- The spectral compactness reduction. Finite-dimensional projections with
bounded low-frequency pieces and the inverse-threshold square-tail estimate
yield an actual norm-convergent subsequence. The construction of projections
for the ambient geometric operator is a separate input. -/
theorem normal_chain_compact_of_spectral_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℕ → E) (V : ℕ → Submodule ℝ E)
    (hFinite : ∀ k, FiniteDimensional ℝ (V k))
    (P : ∀ k, ℕ → V k) (bound : ℕ → ℝ)
    (hLow : ∀ k i, ‖P k i‖ ≤ bound k) (C : ℝ)
    (hTail : ∀ k i, ‖u i - (P k i : E)‖^2 ≤ C / ((k : ℝ) + 1)) :
    ∃ W : E, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => u (s i)) atTop (𝓝 W) := by
  apply normal_chain_compact_of_finite_dimensional_approximation u
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε^2)
  have hk₀ : 0 < (k : ℝ) + 1 := by positivity
  have hε₂ : 0 < ε^2 := sq_pos_of_pos hε
  have hTail' : C / ((k : ℝ) + 1) < ε^2 := by
    apply (div_lt_iff₀ hk₀).mpr
    have hh := (div_lt_iff₀ hε₂).mp hk
    nlinarith
  refine ⟨V k, hFinite k, P k, bound k, hLow k, fun i => ?_⟩
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hTail k i).trans_lt hTail')


/-- Interpolate the exact spectral integrals of the square coefficient
density between the (L^2) and (H^1) weights. Here the nonnegative
spectral multiplier is (\lambda) and (f) is the squared coefficient
density. -/
theorem normal_chain_spectral_interpolation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (weight f : X → ℝ≥0∞) (hWeight : AEMeasurable weight μ) (hf : AEMeasurable f μ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (∫⁻ x, (weight x)^β * f x ∂μ) ≤
      (∫⁻ x, f x ∂μ)^(1 - β) * (∫⁻ x, weight x * f x ∂μ)^β := by
  have hpt (x : X) : (weight x)^β * f x = (f x)^(1 - β) * (weight x * f x)^β := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ₀, mul_left_comm,
      ← ENNReal.rpow_add_of_nonneg (1 - β) β (sub_nonneg.mpr hβ₁) hβ₀,
      sub_add_cancel, ENNReal.rpow_one]
  simp_rw [hpt]
  exact ENNReal.lintegral_mul_norm_pow_le hf (hWeight.mul hf) (sub_nonneg.mpr hβ₁) hβ₀
    (sub_add_cancel 1 β)

/-- Small spectral (L^2) error and bounded spectral (H^1) energy imply
small (H^β) error for every (0<β<1). This gives the interpolation input
to the moving-trace argument when the geometric operator supplies the
spectral representation. -/
theorem normal_chain_spectral_interpolation_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (weight : X → ℝ≥0∞) (hWeight : AEMeasurable weight μ)
    (f : ℕ → X → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hL2 : Tendsto (fun i => ∫⁻ x, f i x ∂μ) atTop (𝓝 0))
    (hH1 : ∀ i, (∫⁻ x, weight x * f i x ∂μ) ≤ B) :
    Tendsto (fun i => ∫⁻ x, (weight x)^β * f i x ∂μ) atTop (𝓝 0) := by
  have hpow := Filter.Tendsto.ennrpow_const (1 - β) hL2
  have hU : Tendsto (fun i => (∫⁻ x, f i x ∂μ)^(1 - β) * B^β) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (sub_pos.mpr hβ₁), zero_mul] using
      ENNReal.Tendsto.mul_const (b := B^β) hpow
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hβ₀.le hB))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hU ε hε] with i hi
  exact (normal_chain_spectral_interpolation μ weight (f i) hWeight (hf i) hβ₀.le hβ₁.le).trans <|
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hH1 i) hβ₀.le) _).trans hi

end YauGap.Spectral
