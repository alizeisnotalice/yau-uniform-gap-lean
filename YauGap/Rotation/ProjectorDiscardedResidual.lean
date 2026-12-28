module

public import YauGap.Rotation.ProjectorBudget
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

open Filter
open scoped Topology

namespace YauGap.Rotation

/-- The intrinsic residual identity on the discarded union gives vanishing
derivative energy. The weighted support mass uses the actual rMax² loss,
while the cross term pairs an o(√σ) distributional norm against an
O(σ⁻¹ᐟ²) ambient test. -/
theorem projector_discarded_energy_tendsto_zero {ι : Type*} (n : ℕ)
    (patches : ℕ → Finset ι) (r mass : ℕ → ι → ℝ)
    (σ rMax weightedMass eigenvalue energy cross residual dualNorm testNorm : ℕ → ℝ)
    {C K L M T : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hσ : ∀ j, 0 < σ j) (hr : ∀ j i, i ∈ patches j → 0 < r j i)
    (hrMax : ∀ j i, i ∈ patches j → r j i ≤ rMax j) (hMax : Tendsto rMax atTop (𝓝 0))
    (hCost : ∀ j, ∑ i ∈ patches j, σ j * r j i ^ n / r j i ^ 3 ≤ K)
    (hMass : ∀ j i, i ∈ patches j → mass j i ≤ C * (σ j * r j i ^ n / r j i))
    (hWeighted₀ : ∀ j, 0 ≤ weightedMass j)
    (hWeighted : ∀ j, weightedMass j ≤ M * ∑ i ∈ patches j, mass j i)
    (hEigenvalue : ∀ j, |eigenvalue j| ≤ L) (hEnergy₀ : ∀ j, 0 ≤ energy j)
    (hResidualIdentity : ∀ j, energy j = eigenvalue j * weightedMass j - cross j + residual j)
    (hResidual : Tendsto residual atTop (𝓝 0))
    (hDual₀ : ∀ j, 0 ≤ dualNorm j)
    (hDual : Tendsto (fun j ↦ dualNorm j / √(σ j)) atTop (𝓝 0))
    (hTest : ∀ j, σ j * testNorm j ^ 2 ≤ T)
    (hCross : ∀ j, |cross j| ≤ dualNorm j * testNorm j) :
    Tendsto energy atTop (𝓝 0) := by
  have hW (j : ℕ) : weightedMass j ≤ (M * C * K) * rMax j ^ 2 := by
    have hb := sum_discarded_patch_mass (patches j) n (hσ j).le hC (hr j) (hrMax j) (hMass j)
    calc
      _ ≤ M * ∑ i ∈ patches j, mass j i := hWeighted j
      _ ≤ M * (C * rMax j ^ 2 * ∑ i ∈ patches j, σ j * r j i ^ n / r j i ^ 3) :=
        mul_le_mul_of_nonneg_left hb hM
      _ ≤ M * (C * rMax j ^ 2 * K) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCost j) (by positivity)) hM
      _ = _ := by ring
  have hWt : Tendsto weightedMass atTop (𝓝 0) :=
    squeeze_zero hWeighted₀ hW (by simpa using (hMax.pow 2).const_mul (M * C * K))
  have hBound (j : ℕ) : |cross j| ≤ (dualNorm j / √(σ j)) * √T := by
    have hs := Real.sqrt_pos_of_pos (hσ j)
    have hT' : √(σ j) * testNorm j ≤ √T := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt (hσ j).le, Real.sq_sqrt hT]
      exact hTest j
    calc
      _ ≤ dualNorm j * testNorm j := hCross j
      _ = (dualNorm j / √(σ j)) * (√(σ j) * testNorm j) := by
        field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hT' (div_nonneg (hDual₀ j) hs.le)
  have hCt : Tendsto (fun j ↦ |cross j|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hBound (by simpa using hDual.mul_const (√T))
  have hRt : Tendsto (fun j ↦ |residual j|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using hResidual.norm
  have hUpper (j : ℕ) : energy j ≤ L * weightedMass j + |cross j| + |residual j| := by
    rw [hResidualIdentity]
    nlinarith only [mul_le_mul_of_nonneg_right ((le_abs_self (eigenvalue j)).trans (hEigenvalue j)) (hWeighted₀ j),
      neg_le_abs (cross j), le_abs_self (residual j)]
  exact squeeze_zero hEnergy₀ hUpper (by
    simpa only [mul_zero, zero_add] using (((hWt.const_mul L).add hCt).add hRt))

/-- The projector-removal error tends to zero when first taking the sequence limit
at fixed thresholds, then sending the variance threshold and the smoothing scale
to zero in that order. -/
theorem projector_tendsto_of_ordered_thresholds {I : Type*} {l : Filter I} {f : I → ℝ}
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ B ≥ 0,
      ∀ η : ℝ, 0 < η → ∃ e : I → ℝ, Tendsto e l (𝓝 0) ∧
        ∀ᶠ i in l, f i ≤ A * ε + B * η + e i) :
    Tendsto f l (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun q hq ↦ Eventually.of_forall fun i ↦ hq.trans_le (hf i), ?_⟩
  intro q hq
  let ε := min (1 / 2 : ℝ) (q / (4 * (A + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hq (by positivity))
  have hε' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨B, hB, he⟩ := h ε hε hε'
  let η := q / (4 * (B + 1))
  have hη : 0 < η := div_pos hq (by positivity)
  obtain ⟨e, he₀, he⟩ := he η hη
  have hεcost : A * ε ≤ q / 4 := by
    have h' : (A + 1) * ε ≤ q / 4 := by
      have hh := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (q / (4 * (A + 1))))
        (by positivity : 0 ≤ A + 1)
      change _ ≤ (A + 1) * (q / (4 * (A + 1))) at hh
      convert hh using 1
      field_simp
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans h'
  have hηcost : B * η ≤ q / 4 := by
    have h' : (B + 1) * η = q / 4 := by dsimp only [η]; field_simp
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq h'
  have hq₄ : 0 < q / 4 := by positivity
  filter_upwards [he, he₀.eventually (Iio_mem_nhds hq₄)] with i hi he'
  exact hi.trans_lt (by change e i < q / 4 at he'; linarith only [hεcost, hηcost, he', hq])

end YauGap.Rotation
