module

public import YauGap.Spectral.NormalChainChoose
public import YauGap.Spectral.NormalChainMidpoint

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Spectral

variable {H : ℕ → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
variable {G : ℕ → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/-- The deterministic selection with a common slowly varying exponent,
allowing both Hilbert and intrinsic form domains to vary with the
surface. It returns an actual reciprocal graph pair at every index. -/
theorem normal_chain_choose_log_sequence (T : ∀ i, Normal.PositiveCompact (H i))
    (e : ∀ i, G i →ₗ[ℝ] H i) (P R : ∀ i, ℝ → G i →ₗ[ℝ] G i)
    (hP : ∀ i t x, e i (P i t x) = (T i).P (Real.exp t)⁻¹ (e i x))
    (hR : ∀ i t x, e i (R i t x) = (T i).R (Real.exp t)⁻¹ (e i x))
    (B : ∀ i, G i →ₗ[ℝ] G i →ₗ[ℝ] ℝ) (hB : ∀ i x, 0 ≤ defect (B i) x)
    (v : ∀ i, G i) (hv : ∀ i, ‖e i (v i)‖ = 1)
    (hvB : Tendsto (fun i => defect (B i) (v i)) atTop (𝓝 0))
    (hBudget : ∀ i p, 2 ≤ p →
      let D (t : ℝ) := defect (B i) (normalChainLiftedFilter (P i) (R i) t p 0 (v i)) +
        defect (B i) (normalChainLiftedFilter (P i) (R i) t p 1 (v i))
      Integrable D ∧ (∫ t, D t) ≤ (16 : ℝ)^p * defect (B i) (v i)) :
    ∃ (p : ℕ → ℕ) (t : ℕ → ℝ) (g q : ∀ i, G i), (∀ i, 2 ≤ p i) ∧ Tendsto p atTop atTop ∧
      (∀ i, ‖e i (g i)‖ = 1 ∧ (T i).op (e i (q i)) = (Real.exp (t i))⁻¹ • e i (g i)) ∧
      Tendsto (fun i => defect (B i) (g i) + defect (B i) (q i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖e i (q i) - e i (g i)‖) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖(2 : ℝ) • (T i).P (Real.exp (t i))⁻¹ (e i (g i)) - e i (g i)‖)
        atTop (𝓝 0) := by
  obtain ⟨p, hp, hpInf, hError⟩ := normal_chain_slow_beta_budget _ hvB
  let b (i : ℕ) := 2 * ((16 : ℝ)^(p i) / normalChainBetaMass (p i) * defect (B i) (v i) +
    normalChainBetaMismatch (p i))
  have hChoose (i : ℕ) := normal_chain_choose_log_frequency (T i) (e i) (P i) (R i)
    (hP i) (hR i) (B i) (hB i) (v i) (hv i) (p i) (hp i)
    (hBudget i (p i) (hp i)).1 (hBudget i (p i) (hp i)).2
  choose t g q hNorm hGraph hBound using hChoose
  have hSq (i : ℕ) : ‖e i (q i) - e i (g i)‖^2 ≤ b i :=
    (le_add_of_nonneg_left (add_nonneg (hB i (g i)) (hB i (q i)))).trans (hBound i)
  have hSqT : Tendsto (fun i => ‖e i (q i) - e i (g i)‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hSq hError
  have hQT : Tendsto (fun i => ‖e i (q i) - e i (g i)‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hSqT
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  refine ⟨p, t, g, q, hp, hpInf, fun i => ⟨hNorm i, hGraph i⟩, ?_, hQT, ?_⟩
  · exact squeeze_zero (fun i => add_nonneg (hB i (g i)) (hB i (q i)))
      (fun i => (le_add_of_nonneg_right (sq_nonneg _)).trans (hBound i)) hError
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hQT
    exact (normal_chain_midpoint_of_reciprocal (T i) (inv_pos.mpr (Real.exp_pos (t i)))
      (e i (g i)) (e i (q i)) (hGraph i)).2

end YauGap.Spectral
