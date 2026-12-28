module

public import YauGap.Sampling.VolumeMinimalGrowth

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The density radii of an actual minimal hypersurface admit a positive
lower bound at each fixed configuration. The local comparison constants
and the open-ball growth constant depend only on the dimension. -/
theorem volumeMinimal_densityRadius_basic (hM : Hypersurface M) (hn : 0 < n)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {σ d₀ : ℝ} (hσ : 0 < σ) (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ 1) :
    let μ := volumeSphereTraceMeasure M c
    let d := densityRadius μ n σ d₀
    let A := Real.exp ((n : ℝ) / 4) * 2 ^ n
    (∃ a > 0, ∀ x, a ≤ d x) ∧
      ∀ x y : sphere (0 : E (n + 2)) 1, dist y x ≤ d x / 4 →
        d x / (4 + 2 * A * 2 ^ n) ≤ d y ∧ d y ≤ (A * 2 ^ n) * d x ∧
        ∀ l : ℝ, 0 < l → l ≤ d x / 4 → μ.real (ball y l) ≤ (2 * A * 2 ^ n) * (σ / d x) * l ^ n := by
  let μ := volumeSphereTraceMeasure M c
  let d := densityRadius μ n σ d₀
  let A := Real.exp ((n : ℝ) / 4) * 2 ^ n
  let : IsFiniteMeasure μ := volumeSphereTraceMeasure_isFinite hM hc
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.2 (by positivity))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have h_growth : RadialMassGrowth μ n d₀ A := radialMassGrowth_volumeSphereTraceMeasure hM c hc hd₁
  obtain ⟨a, ha, hd⟩ := densityRadius_uniform_pos_of_radial_growth μ hn hσ hd₀ hA₀ h_growth
  refine ⟨⟨a, ha, hd⟩, ?_⟩
  intro x y hxy
  have hpos : 0 < d x := ha.trans_le (hd x)
  refine ⟨densityRadius_near_lower μ hn hσ hd₀.le hA₀ h_growth hpos hxy,
    densityRadius_near_upper μ hn hσ hd₀.le hA h_growth hpos hxy, ?_⟩
  intro l hl hsmall
  exact (measureReal_mono ball_subset_closedBall (measure_ne_top μ _)).trans
    (closedBall_growth_near_densityRadius μ hn hσ hd₀.le hA₀ h_growth hpos hxy hl hsmall)

end YauGap.Sampling
