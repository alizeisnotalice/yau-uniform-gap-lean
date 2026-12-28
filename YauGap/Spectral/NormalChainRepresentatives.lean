module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YauGap.Spectral

/-- The pointwise limit of the actual small open-ball averages is an
almost-everywhere representative of the Sobolev limit. The comparison
with closed-ball differentiation uses the vanishing volume of the
spherical level sets only at the tested radii. -/
theorem normal_chain_open_ball_average_representative
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (f W : X → ℝ) (hf : LocallyIntegrable f μ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝[>] 0)) (hPos : ∀ k, 0 < r k)
    (hBoundary : ∀ x k, μ (sphere x (r k)) = 0)
    (hW : ∀ x, Tendsto (fun k => ⨍ y in ball x (r k), f y ∂μ) atTop (𝓝 (W x))) :
    W =ᵐ[μ] f := by
  have hBalls (x : X) (k : ℕ) : μ.restrict (closedBall x (r k)) = μ.restrict (ball x (r k)) := by
    apply Measure.restrict_congr_set
    have hNoSphere : ∀ᵐ y ∂μ, y ∉ sphere x (r k) := by
      have hSet : {y | y ∈ sphere x (r k)} = sphere x (r k) := Set.ext fun _ => Iff.rfl
      simpa only [ae_iff, not_not, hSet] using hBoundary x k
    filter_upwards [hNoSphere] with y hy
    simp only [mem_closedBall, mem_ball, mem_sphere] at *
    exact ⟨fun h => lt_of_le_of_ne h hy, le_of_lt⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hf 1] with x hx
  have hCenter : ∀ᶠ k in atTop, x ∈ closedBall x (1 * r k) :=
    Eventually.of_forall (fun k => by simpa only [one_mul, mem_closedBall, dist_self] using (hPos k).le)
  have hDx := hx (fun _ : ℕ => x) r hr hCenter
  have hMean (k : ℕ) : (⨍ y in closedBall x (r k), f y ∂μ) = ⨍ y in ball x (r k), f y ∂μ := by
    rw [hBalls]
  simp_rw [hMean] at hDx
  exact tendsto_nhds_unique (hW x) hDx

/-- The dyadic radii in the finite normal chain approach zero from above. -/
theorem normal_chain_dyadic_radii_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k : ℕ => R * (1 / 2 : ℝ)^k) atTop (𝓝[>] 0) := by
  have h := (tendsto_const_nhds (x := R)).mul
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num))
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using h, ?_⟩
  exact Eventually.of_forall fun _ => mul_pos hR (pow_pos (by norm_num) _)

end YauGap.Spectral
