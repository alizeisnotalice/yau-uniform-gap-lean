module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace YauGap.Rotation

/-- Two-sided domination of a finite measure gives a measurable real density with the
same bounds at every point. The Radon–Nikodym derivative is clipped on a null set. -/
theorem exists_bounded_real_density {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [SigmaFinite μ] [IsFiniteMeasure ν] {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b ≠ ⊤) (hlo : a • μ ≤ ν) (hhi : ν ≤ b • μ) :
    ∃ ρ : E → ℝ, Measurable ρ ∧ Integrable ρ μ ∧
      (∀ x, a.toReal ≤ ρ x ∧ ρ x ≤ b.toReal) ∧
      ∀ f : E → ℝ, (∫ x, ρ x * f x ∂μ) = ∫ x, f x ∂ν := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hhi
  have hm := ν.measurable_rnDeriv μ
  have h₁ : (fun _ : E ↦ a) ≤ᵐ[μ] ν.rnDeriv μ := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
    exact hlo s
  have h₂ : ν.rnDeriv μ ≤ᵐ[μ] (fun _ : E ↦ b) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
    exact hhi s
  let ρ (x : E) : ℝ := min b.toReal (max a.toReal (ν.rnDeriv μ x).toReal)
  have hρ : ρ =ᵐ[μ] fun x ↦ (ν.rnDeriv μ x).toReal := by
    filter_upwards [h₁, h₂] with x hx hy
    have ht : ν.rnDeriv μ x ≠ ⊤ := ne_top_of_le_ne_top hb hy
    change min b.toReal (max a.toReal (ν.rnDeriv μ x).toReal) = (ν.rnDeriv μ x).toReal
    rw [max_eq_right (ENNReal.toReal_mono ht hx), min_eq_right (ENNReal.toReal_mono hb hy)]
  have hInt : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable
      (by rw [Measure.lintegral_rnDeriv hac]; exact measure_ne_top _ _)
  refine ⟨ρ, measurable_const.min (measurable_const.max hm.ennreal_toReal),
    hInt.congr hρ.symm, fun x ↦ ⟨?_, min_le_left _ _⟩, ?_⟩
  · exact le_min (ENNReal.toReal_mono hb hab) (le_max_left _ _)
  · intro f
    calc
      _ = ∫ x, (ν.rnDeriv μ x).toReal * f x ∂μ :=
        integral_congr_ae (hρ.mono fun _ hx ↦ congrArg (· * f _) hx)
      _ = _ := integral_toReal_rnDeriv_mul hac

end YauGap.Rotation
