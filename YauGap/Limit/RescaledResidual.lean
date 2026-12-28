module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Integral bounds for vanishing terms in rescaled Hessian tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Filter
open scoped Topology ENNReal MeasureTheory

private theorem norm_integral_mul_le_sqrt_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) *
      Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h₂ : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := integral_mul_norm_le_Lp_mul_Lq h₂
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  calc
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simpa only [norm_mul] using
      (norm_integral_le_integral_norm (f := fun x => f x * g x) (μ := μ))
    _ ≤ _ := by
      simpa only [← Real.sqrt_eq_rpow, Real.rpow_two,
        Real.norm_eq_abs, sq_abs] using hh

/-- A shrinking regular Hessian energy kills its pairing with tests whose
squared integrals stay bounded, even for varying volume measures. -/
theorem integral_mul_tendsto_zero_of_sq_tendsto_zero {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} {R ψ : ℕ → X → ℝ}
    (hR : ∀ i, MemLp (R i) 2 (μ i)) (hψ : ∀ i, MemLp (ψ i) 2 (μ i))
    (hR₀ : Tendsto (fun i => ∫ x, R i x ^ 2 ∂μ i) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ i in atTop, (∫ x, ψ i x ^ 2 ∂μ i) ≤ B) :
    Tendsto (fun i => ∫ x, R i x * ψ i x ∂μ i) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [hB] with i hi
    exact (norm_integral_mul_le_sqrt_sq (hR i) (hψ i)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))
  · simpa using ((Real.continuous_sqrt.tendsto 0).comp hR₀).mul_const (Real.sqrt B)

/-- Small coefficients contribute a vanishing integral against uniformly
bounded finite masses. The domain and the measure may be arbitrary. -/
theorem integral_tendsto_zero_of_ae_bound {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} [∀ i, IsFiniteMeasure (μ i)] {f : ℕ → X → ℝ}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδnonneg : ∀ᶠ i in atTop, 0 ≤ δ i)
    (hf : ∀ᶠ i in atTop, ∀ᵐ x ∂(μ i), ‖f i x‖ ≤ δ i)
    {M : ℝ} (hM : ∀ᶠ i in atTop, (μ i).real Set.univ ≤ M) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [hδnonneg, hf, hM] with i hi hfi hMi
    calc
      _ ≤ (μ i).real Set.univ * δ i := by simpa [mul_comm] using norm_integral_le_of_norm_le_const hfi
      _ ≤ M * δ i := mul_le_mul_of_nonneg_right hMi hi
  · simpa using hδ.const_mul M

/-- The same estimate when uniform smallness is stated with every positive
threshold. This form does not require choosing a numerical rate. -/
theorem integral_tendsto_zero_of_ae_eventually_small {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} [∀ i, IsFiniteMeasure (μ i)] {f : ℕ → X → ℝ} {M : ℝ}
    (hM : ∀ᶠ i in atTop, (μ i).real Set.univ ≤ M)
    (hf : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ x ∂(μ i), ‖f i x‖ ≤ ε) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let B := max M 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMB : M < B := (le_max_left _ _).trans_lt (lt_add_one _)
  filter_upwards [hM, hf (ε / B) (div_pos hε hB)] with i hi hfi
  rw [dist_zero_right]
  calc
    _ ≤ (μ i).real Set.univ * (ε / B) := by simpa [mul_comm] using norm_integral_le_of_norm_le_const hfi
    _ ≤ M * (ε / B) := mul_le_mul_of_nonneg_right hi (div_pos hε hB).le
    _ < B * (ε / B) := mul_lt_mul_of_pos_right hMB (div_pos hε hB)
    _ = ε := by field_simp

/-- The Euclidean Hessian test residual is the sum of the tested regular
Hessian, the Christoffel correction, and the change in jump coefficient. -/
theorem rescaled_hessian_residual_tendsto_zero {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    {μ : ℕ → Measure X} {m : ℕ → Measure Z}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (m i)]
    {R ψ G : ℕ → X → ℝ} {Q : ℕ → Z → ℝ} {test jump : ℕ → ℝ}
    (hR : ∀ i, MemLp (R i) 2 (μ i)) (hψ : ∀ i, MemLp (ψ i) 2 (μ i))
    (hR₀ : Tendsto (fun i => ∫ x, R i x ^ 2 ∂μ i) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ i in atTop, (∫ x, ψ i x ^ 2 ∂μ i) ≤ B)
    {δ ε : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hδnonneg : ∀ᶠ i in atTop, 0 ≤ δ i) (hεnonneg : ∀ᶠ i in atTop, 0 ≤ ε i)
    (hG : ∀ᶠ i in atTop, ∀ᵐ x ∂(μ i), ‖G i x‖ ≤ δ i)
    (hQ : ∀ᶠ i in atTop, ∀ᵐ z ∂(m i), ‖Q i z‖ ≤ ε i)
    {M N : ℝ} (hM : ∀ᶠ i in atTop, (μ i).real Set.univ ≤ M)
    (hN : ∀ᶠ i in atTop, (m i).real Set.univ ≤ N)
    (htest : ∀ᶠ i in atTop, test i + jump i =
      (∫ x, R i x * ψ i x ∂μ i) + (∫ x, G i x ∂μ i) + (∫ z, Q i z ∂m i)) :
    Tendsto (fun i => test i + jump i) atTop (𝓝 0) := by
  have hA := integral_mul_tendsto_zero_of_sq_tendsto_zero hR hψ hR₀ hB
  have hC := integral_tendsto_zero_of_ae_bound hδ hδnonneg hG hM
  have hJ := integral_tendsto_zero_of_ae_bound hε hεnonneg hQ hN
  exact (by simpa using (hA.add hC).add hJ :
    Tendsto (fun i => (∫ x, R i x * ψ i x ∂μ i) + (∫ x, G i x ∂μ i) +
      (∫ z, Q i z ∂m i)) atTop (𝓝 0)).congr' (htest.mono fun _ h => h.symm)

end YauGap.Limit
