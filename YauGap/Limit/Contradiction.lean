module

public import YauGap.Limit.LineMeasure
public import YauGap.Limit.Oscillation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict

/-! # Exclusion of a sampled concave limit

This module starts after the representation of the trace measure by
one-dimensional variation measures. Both the representation and the positive
density identity are explicit hypotheses. -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Set Filter Function Metric MeasureTheory
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]

/-- Sum of the masses on the line sections in a disintegration, with a
possibly different transverse measure in each coordinate direction. -/
def slicedMass (τ : ι → Measure Y) (l : ι → Y → ℝ → E)
    (F : ι → Y → StieltjesFunction ℝ) (A : Set E) : ℝ≥0∞ :=
  ∑ i, ∫⁻ y, (F i y).measure (l i y ⁻¹' A) ∂τ i

omit [MeasurableSpace E] in
/-- Integrate the flat-point lemma in the transverse coordinates. -/
theorem slicedMass_flat_null (w : E → ℝ) (τ : ι → Measure Y)
    (l : ι → Y → ℝ → E) (F : ι → Y → StieltjesFunction ℝ) (A : Set E)
    (hl : ∀ i y, Differentiable ℝ (l i y))
    (hF : ∀ i, ∀ᵐ y ∂τ i, ∀ t, l i y t ∈ A →
      F i y t = -derivWithin (w ∘ l i y) (Ici t) t ∧
      leftLim (F i y) t = -derivWithin (w ∘ l i y) (Iic t) t)
    (hw : ∀ x ∈ A, HasFDerivAt w (0 : E →L[ℝ] ℝ) x) :
    slicedMass τ l F A = 0 := by
  unfold slicedMass
  refine Finset.sum_eq_zero fun i _ => ?_
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hF i] with y hy
  exact line_variation_flat_null (w ∘ l i y) (F i y) (l i y ⁻¹' A)
    (fun t ht => (hy t ht).1) (fun t ht => (hy t ht).2)
    (fun t ht => line_flat_of_frechet (hw (l i y t) ht) (hl i y t).hasDerivAt)

/-- The final incompatibility. The mass measure can be singular. Only its
restriction to the interior region U is needed. -/
theorem no_flat_limit (μ : Measure E) (w : E → ℝ) (U : Set E)
    (hU : MeasurableSet U) (hpos : 0 < μ U)
    (hflat : ∀ᵐ x ∂μ.restrict U, HasFDerivAt w (0 : E →L[ℝ] ℝ) x)
    (τ : ι → Measure Y) (l : ι → Y → ℝ → E) (F : ι → Y → StieltjesFunction ℝ)
    (hl : ∀ i y, Differentiable ℝ (l i y))
    (hF : ∀ i, ∀ᵐ y ∂τ i, ∀ t, l i y t ∈ U →
      F i y t = -derivWithin (w ∘ l i y) (Ici t) t ∧
      leftLim (F i y) t = -derivWithin (w ∘ l i y) (Iic t) t)
    (V : E → ℝ≥0∞) (c : ℝ≥0∞) (hcpos : 0 < c) (hV : ∀ x ∈ U, c ≤ V x)
    (htrace : ∀ A : Set E, MeasurableSet A → A ⊆ U →
      (∫⁻ x in A, V x ∂μ) = slicedMass τ l F A) : False := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hflat)
  let A := U \ N
  have hm : MeasurableSet A := hU.diff hNm
  have hsub : A ⊆ U := sdiff_subset
  have hnull : slicedMass τ l F A = 0 := by
    apply slicedMass_flat_null w τ l F A hl
    · intro i
      filter_upwards [hF i] with y hy
      exact fun t ht => hy t (hsub ht)
    · intro x hx
      by_contra h
      exact hx.2 (hN h)
  rw [Measure.restrict_apply hNm] at hN0
  have hmass : μ A = μ U := by
    have hi : μ (U ∩ N) = 0 := by rwa [inter_comm]
    exact measure_sdiff_null' hi
  have hle : c * μ A ≤ (∫⁻ x in A, V x ∂μ) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hm fun x hx => hV x (hsub hx)
  rw [htrace A hm hsub, hnull, hmass] at hle
  exact (not_lt_of_ge hle) (pos_iff_ne_zero.mpr (mul_ne_zero hcpos.ne' hpos.ne'))

/-- The local contradiction from summable exceptions and a trace identity. -/
theorem no_sampled_limit (μ : Measure E) (w : E → ℝ) (U s : Set E)
    (hU : MeasurableSet U) (hpos : 0 < μ U)
    (hc : ConcaveOn ℝ s w) (B : ℕ → Set E) (r e : ℕ → ℝ)
    (hB : (∑' k, (μ.restrict U) (B k)) ≠ ∞)
    (hr : ∀ᶠ k in atTop, 0 < r k) (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ x ∈ U, ∀ᶠ k in atTop, closedBall x (r k) ⊆ s)
    (hosc : ∀ x ∈ U, ∀ᶠ k in atTop, x ∉ B k →
      ∀ y ∈ closedBall x (r k), w x - w y ≤ e k * r k)
    (τ : ι → Measure Y) (l : ι → Y → ℝ → E) (F : ι → Y → StieltjesFunction ℝ)
    (hl : ∀ i y, Differentiable ℝ (l i y))
    (hF : ∀ i, ∀ᵐ y ∂τ i, ∀ t, l i y t ∈ U →
      F i y t = -derivWithin (w ∘ l i y) (Ici t) t ∧
      leftLim (F i y) t = -derivWithin (w ∘ l i y) (Iic t) t)
    (V : E → ℝ≥0∞) (c : ℝ≥0∞) (hcpos : 0 < c) (hV : ∀ x ∈ U, c ≤ V x)
    (htrace : ∀ A : Set E, MeasurableSet A → A ⊆ U →
      (∫⁻ x in A, V x ∂μ) = slicedMass τ l F A) : False := by
  have hflat := ae_flat_of_sampling (μ.restrict U) hc B r e hB hr he
    (ae_restrict_of_forall_mem hU hs) (ae_restrict_of_forall_mem hU hosc)
  exact no_flat_limit μ w U hU hpos hflat τ l F hl hF V c hcpos hV htrace

end YauGap.Limit
