module

public import YauGap.Resolvent.FullL2
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Probability.Kernel.Disintegration.Integral

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory ProbabilityTheory Set YauGap.Resolvent
open scoped ENNReal InnerProductSpace ProbabilityTheory

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Disintegrating an actual coupling identifies its transition averages
with the represented operator on every surface L² class. -/
theorem volumeCoupling_condKernel_ae (hM : Hypersurface M)
    (P : ScalarL2 M →L[ℝ] ScalarL2 M)
    (π : Measure (E (n + 2) × E (n + 2))) [IsFiniteMeasure π]
    (h_fst : π.fst = surfaceMeasure M) (h_snd : π.snd = surfaceMeasure M)
    (h_pair : ∀ u v : ScalarL2 M,
      (∫ xy, u xy.1 * v xy.2 ∂π) = ⟪u, P v⟫_ℝ)
    (v : ScalarL2 M) :
    (fun x => ∫ y, v y ∂π.condKernel x) =ᵐ[surfaceMeasure M] (P v : E (n + 2) → ℝ) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hv : Integrable v (surfaceMeasure M) := (Lp.memLp v).integrable (by norm_num)
  have h_prod : Integrable (fun xy : E (n + 2) × E (n + 2) => v xy.2) π := by
    have hv_snd : Integrable v π.snd := h_snd.symm ▸ hv
    exact (integrable_map_measure hv_snd.1 measurable_snd.aemeasurable).1 hv_snd
  have h_condnorm := (h_prod.1.ae_integrable_condKernel_iff.2 h_prod).2
  rw [h_fst] at h_condnorm
  have h_kernel : Integrable (fun x => ∫ y, v y ∂π.condKernel x) (surfaceMeasure M) := by
    apply h_condnorm.mono'
    · have h := h_prod.1.integral_condKernel
      rw [h_fst] at h
      exact h
    · exact ae_of_all _ (fun _ => norm_integral_le_integral_norm _)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ h_kernel
    ((Lp.memLp (P v)).integrable (by norm_num)) ?_
  intro A hA _
  let u : ScalarL2 M := indicatorConstLp 2 hA.nullMeasurableSet
    (measure_ne_top (surfaceMeasure M) A) 1
  have hu : (u : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hu_prod : ∀ᵐ xy ∂π, u xy.1 = A.indicator (fun _ => 1) xy.1 := by
    let H (μ : Measure (E (n + 2))) : Prop :=
      (u : E (n + 2) → ℝ) =ᵐ[μ] A.indicator (fun _ => 1)
    exact ae_of_ae_map measurable_fst.aemeasurable (show H π.fst from (congrArg H h_fst).mpr hu)
  have h_left : (∫ xy, u xy.1 * v xy.2 ∂π) =
      ∫ xy in A ×ˢ (univ : Set (E (n + 2))), v xy.2 ∂π := by
    rw [← integral_indicator (hA.prod MeasurableSet.univ)]
    apply integral_congr_ae
    filter_upwards [hu_prod] with xy hxy
    rw [hxy]
    by_cases hx : xy.1 ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (show xy ∈ A ×ˢ univ from ⟨hx, mem_univ _⟩), one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem, zero_mul]
      exact fun hp => hx hp.1
  have h_right : ⟪u, P v⟫_ℝ = ∫ x in A, (P v) x ∂surfaceMeasure M := by
    rw [L2.inner_def, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [RCLike.inner_apply', RCLike.conj_to_real, hx]
    by_cases h : x ∈ A <;> simp [h]
  have h_cond := Measure.setIntegral_condKernel_univ_right hA h_prod.integrableOn
  rw [h_fst] at h_cond
  calc
    _ = ∫ xy in A ×ˢ (univ : Set (E (n + 2))), v xy.2 ∂π := h_cond
    _ = _ := h_left.symm.trans ((h_pair u v).trans h_right)

/-- The other marginal gives stationarity of the same conditional kernel. -/
theorem volumeCoupling_condKernel_stationary
    (π : Measure (E (n + 2) × E (n + 2))) [IsFiniteMeasure π]
    (h_fst : π.fst = surfaceMeasure M) (h_snd : π.snd = surfaceMeasure M) :
    π.condKernel ∘ₘ surfaceMeasure M = surfaceMeasure M := by
  rw [← h_fst, ← Measure.snd_compProd, π.disintegrate π.condKernel, h_snd, h_fst]

end YauGap.Sampling
