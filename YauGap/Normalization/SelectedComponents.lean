module

public import YauGap.Normalization.PhysicalSelection

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

theorem meanConstantMass_selectedMeasure (hM : Hypersurface M)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (f : E (n+2) → ℝ) :
    meanConstantMass (selectedMeasure (areaProbability M) a q) f =
      (a^2/q)*meanConstantMass (areaProbability M) f := by
  let : IsProbabilityMeasure (areaProbability M) := Normal.area_probability hM
  rw [meanConstantMass_prob (areaProbability M) f,meanConstantMass,integral_selectedMeasure _ hq,selectedMeasure,
    measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
    show (areaProbability M).real univ=1 by simp [measureReal_def],mul_one]
  field_simp [ha.ne',hq.ne']

/-- Simultaneous area scaling multiplies the centered defect by the exact
positive mass renormalization, for any smooth trace. -/
theorem centeredIntrinsicDefect_selectedMeasure (hM : Hypersurface M)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (ℓ : ℝ) (f : E (n+2) → ℝ) :
    centeredIntrinsicDefect M (selectedMeasure (areaProbability M) a q) ℓ f =
      (a^2/q)*centeredIntrinsicDefect M (areaProbability M) ℓ f := by
  unfold centeredIntrinsicDefect
  rw [integral_selectedMeasure _ hq,integral_selectedMeasure _ hq,meanConstantMass_selectedMeasure hM ha hq]
  ring

theorem centeredIntrinsicDefect_selectedMeasure_nonneg (hM : Hypersurface M) (hn : 0 < n)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    0 ≤ centeredIntrinsicDefect M (selectedMeasure (areaProbability M) a q) ((n:ℝ)/2) f := by
  rw [centeredIntrinsicDefect_selectedMeasure hM ha hq]
  exact mul_nonneg (by positivity) (centeredIntrinsicDefect_areaProbability_nonneg hM hn hf)

/-- The actual positive total cost controls each of its five nonnegative
components in the exact selected measure and chosen graph normal parameter. -/
theorem normalizedSurfaceCost_components (hM : Hypersurface M) (hn : 0 < n)
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (t : ℝ)
    {f g : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    let μ := selectedMeasure (areaProbability M) a q
    let N := normalizedSurfaceCost hM t μ (g := g) hf.continuous
    (0 ≤ centeredIntrinsicDefect M μ ((n:ℝ)/2) f ∧ centeredIntrinsicDefect M μ ((n:ℝ)/2) f ≤ N) ∧
    (0 ≤ centeredIntrinsicDefect M μ ((n:ℝ)/2) g ∧ centeredIntrinsicDefect M μ ((n:ℝ)/2) g ≤ N) ∧
    (0 ≤ meanConstantMass μ f ∧ meanConstantMass μ f ≤ N) ∧
    (0 ≤ meanConstantMass μ g ∧ meanConstantMass μ g ≤ N) ∧
    (0 ≤ μ.real univ*reflectionMass hM t f hf.continuous ∧
      μ.real univ*reflectionMass hM t f hf.continuous ≤ N) := by
  let μ := selectedMeasure (areaProbability M) a q
  have h₁ := centeredIntrinsicDefect_selectedMeasure_nonneg hM hn ha hq hf
  have h₂ := centeredIntrinsicDefect_selectedMeasure_nonneg hM hn ha hq hg
  have h₃ : 0 ≤ meanConstantMass μ f := by unfold meanConstantMass; positivity
  have h₄ : 0 ≤ meanConstantMass μ g := by unfold meanConstantMass; positivity
  have h₅ : 0 ≤ μ.real univ*reflectionMass hM t f hf.continuous :=
    mul_nonneg (by positivity) (reflectionMass_nonneg hM t hf.continuous)
  dsimp only
  unfold normalizedSurfaceCost
  exact ⟨⟨h₁,by linarith⟩,⟨h₂,by linarith⟩,⟨h₃,by linarith⟩,⟨h₄,by linarith⟩,⟨h₅,by linarith⟩⟩

/-- Componentwise selected bounds: no cancellation between positive
intrinsic, constant-part, or normal errors is used in the limiting sequence. -/
theorem normalizedSurfaceCost_tendsto_components (hn : 0 < n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (a q t : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    (f g : ℕ → E (n+2) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hN : Tendsto (fun i => normalizedSurfaceCost (hM i) (t i)
      (selectedMeasure (areaProbability (M i)) (a i) (q i)) (g := g i) (hf i).continuous) atTop (𝓝 0)) :
    let μ := fun i => selectedMeasure (areaProbability (M i)) (a i) (q i)
    Tendsto (fun i => centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (f i)) atTop (𝓝 0) ∧
    Tendsto (fun i => centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (g i)) atTop (𝓝 0) ∧
    Tendsto (fun i => meanConstantMass (μ i) (f i)) atTop (𝓝 0) ∧
    Tendsto (fun i => meanConstantMass (μ i) (g i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (μ i).real univ*reflectionMass (hM i) (t i) (f i) (hf i).continuous) atTop (𝓝 0) := by
  have h (i : ℕ) := normalizedSurfaceCost_components (hM i) hn (ha i) (hq i) (t i) (hf i) (hg i)
  exact ⟨squeeze_zero (fun i => (h i).1.1) (fun i => (h i).1.2) hN,
    squeeze_zero (fun i => (h i).2.1.1) (fun i => (h i).2.1.2) hN,
    squeeze_zero (fun i => (h i).2.2.1.1) (fun i => (h i).2.2.1.2) hN,
    squeeze_zero (fun i => (h i).2.2.2.1.1) (fun i => (h i).2.2.2.1.2) hN,
    squeeze_zero (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2) hN⟩

end YauGap.Normalization
