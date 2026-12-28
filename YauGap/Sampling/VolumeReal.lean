module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Set
open scoped ENNReal

/-- Transfer the nonnegative weighted volume bound back to the real
integral. Finiteness of the bound proves integrability of the integrand
on the requested region. -/
theorem real_weighted_volume_integral_of_lintegral_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (S : Set X) (z ρ : X → ℝ) (hz : Measurable z) (hρ : Measurable ρ)
    {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hbound : (∫⁻ x in S, ENNReal.ofReal (σ / ρ x ^ 2) * ENNReal.ofReal (z x ^ 2) ∂ν) ≤
      ENNReal.ofReal C) :
    IntegrableOn (fun x => σ * z x ^ 2 / ρ x ^ 2) S ν ∧
      (∫ x in S, σ * z x ^ 2 / ρ x ^ 2 ∂ν) ≤ C := by
  let g (x : X) := σ * z x ^ 2 / ρ x ^ 2
  have hgm : Measurable g := (measurable_const.mul (hz.pow_const _)).div (hρ.pow_const _)
  have hnonneg : 0 ≤ᵐ[ν.restrict S] g := Eventually.of_forall (fun x => by dsimp [g]; positivity)
  have heq (x : X) :
      ENNReal.ofReal (σ / ρ x ^ 2) * ENNReal.ofReal (z x ^ 2) = ENNReal.ofReal (g x) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [g]
    ring
  simp_rw [heq] at hbound
  have hfinite : (∫⁻ x in S, ENNReal.ofReal (g x) ∂ν) < ∞ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 hfinite⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hgm.aestronglyMeasurable]
  simpa [ENNReal.toReal_ofReal hC] using
    (ENNReal.toReal_le_toReal hfinite.ne ENNReal.ofReal_ne_top).2 hbound

end YauGap.Sampling
