module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

@[expose] public section

open scoped ContDiff Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A regular parametrization has an ambient smooth left inverse near its parameter point. -/
theorem exists_smoothLocalLeftInverse {X : D → E} {x : D}
    (hX : ContDiffAt ℝ ∞ X x) (himm : Injective (fderiv ℝ X x)) :
    ∃ Y : E → D, ContDiffAt ℝ ∞ Y (X x) ∧ (Y ∘ X) =ᶠ[𝓝 x] id := by
  obtain ⟨S, hS⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional himm
  let g := S ∘ X
  have hg : ContDiffAt ℝ ∞ g x := S.contDiff.contDiffAt.comp x hX
  have hId : S.comp (fderiv ℝ X x) = ContinuousLinearMap.id ℝ D :=
    ContinuousLinearMap.ext hS
  have hD : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ D).toContinuousLinearMap x := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ D) x
    rw [← hId]
    exact S.comp_hasFDerivAt (hX.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  have hx : x ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD (by simp)
  refine ⟨e.symm ∘ S, ?_, e.eventually_left_inverse hx⟩
  have hy : ContDiffAt ℝ ∞ e.symm (S (X x)) := hg.to_localInverse hD (by simp)
  exact hy.comp (X x) S.contDiff.contDiffAt

/-- A continuous transition to a regular parametrization is smooth if its composite is smooth. -/
theorem contDiffAt_of_regular_comp {X : D → E} {x : D}
    (hX : ContDiffAt ℝ ∞ X x) (himm : Injective (fderiv ℝ X x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : F} {t : F → D}
    (ht : Tendsto t (𝓝 u) (𝓝 x)) (hx : t u = x) (hcomp : ContDiffAt ℝ ∞ (X ∘ t) u) :
    ContDiffAt ℝ ∞ t u := by
  obtain ⟨Y, hY, hYX⟩ := exists_smoothLocalLeftInverse hX himm
  have hYt : ContDiffAt ℝ ∞ Y ((X ∘ t) u) := by simpa [Function.comp_apply, hx] using hY
  have hEq : t =ᶠ[𝓝 u] Y ∘ (X ∘ t) :=
    (ht.eventually hYX).mono fun v hv => hv.symm
  exact (hYt.comp u hcomp).congr_of_eventuallyEq hEq

end

end YauGap.Geometry
