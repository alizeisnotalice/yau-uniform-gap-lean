module

public import YauGap.Poincare.Ball
public import YauGap.Poincare.Global
public import YauGap.RayleighLocalPoincare
public import YauGap.RayleighVariation

/-! # Positivity of the Rayleigh infimum on a fixed hypersurface

The constant is obtained after fixing the hypersurface. It depends on the
chosen chart cover and the area of the overlaps. -/

@[expose] public noncomputable section

namespace YauGap

open MeasureTheory Set
open scoped ContDiff ENNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Continuous restrictions on the compact surface are integrable. -/
theorem surface_integrable_of_continuousOn (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContinuousOn f M) : Integrable f (surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h : Integrable f ((surfaceMeasure M).restrict M) :=
    hf.integrableOn_compact hM.1
  simpa only [surfaceMeasure, Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using h

theorem surface_local_poincare (hM : Hypersurface M) :
    ∀ x ∈ M, ∃ O : Set (E (n + 2)), IsOpen O ∧ x ∈ O ∧ ∃ C > 0,
      ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
        (∫ y in O, ∫ z in O, (f y - f z)^2 ∂surfaceMeasure M ∂surfaceMeasure M) ≤
          C * dirichletEnergy M f := by
  apply exists_surface_local_poincare hM
  intro x r U hr ho hU g hg
  exact Poincare.ball_oscillation_le hr ho hU g hg

/-- A Poincaré constant works simultaneously for all zero-mean smooth tests on M. -/
theorem surface_poincare (hM : Hypersurface M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, f x ∂surfaceMeasure M) = 0 → surfaceMass M f ≤ C * dirichletEnergy M f := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hsupp : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  refine Poincare.global_of_local_pair hM.1 hM.2.1 hsupp ?_ (ContDiff ℝ ∞)
    (dirichletEnergy M) ?_ (fun f _ => dirichletEnergy_nonneg M f) (surface_local_poincare hM)
  · rintro O ho ⟨x, hx, hxO⟩
    exact ENNReal.toReal_pos (surfaceMeasure_pos_of_mem_open hM.2.2.2.1 ho hx hxO).ne'
      (measure_ne_top _ _)
  · intro f hf
    exact ⟨surface_integrable_of_continuousOn hM hf.continuous.continuousOn,
      surface_integrable_of_continuousOn hM (hf.continuous.pow 2).continuousOn⟩

/-- Strict positivity holds for the infimum, with no attainment assumption. -/
theorem firstRayleighValue_pos (hM : Hypersurface M) (hn : 0 < n) :
    0 < firstRayleighValue M := by
  obtain ⟨C, hC, h⟩ := surface_poincare hM
  refine lt_of_lt_of_le (one_div_pos.mpr hC) ((isGLB_firstRayleighValue hM hn).2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  rw [rayleighQuotient, div_le_div_iff₀ hC hf.2.2, one_mul, mul_comm _ C]
  exact h f hf.1 hf.2.1

end YauGap
