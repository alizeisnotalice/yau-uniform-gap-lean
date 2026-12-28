module

public import YauGap.Normal.MeshLimit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Two identical marginals and reversibility of the limiting coupling -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} {hM : Hypersurface M}
  {P : ScalarL2 M →L[ℝ] ScalarL2 M}

structure ContinuousJoint (hM : Hypersurface M) (P : ScalarL2 M →L[ℝ] ScalarL2 M)
    (π : Measure (E (n+2) × E (n+2))) : Prop where
  left : π.map Prod.fst = surfaceMeasure M
  right : π.map Prod.snd = surfaceMeasure M
  symm : π.map Prod.swap = π
  pair : ∀ (f g : E (n+2) → ℝ) (hf : Continuous f) (hg : Continuous g),
    (∫ z, f z.1 * g z.2 ∂π) = ⟪surfaceL2 hM f hf,P (surfaceL2 hM g hg)⟫_ℝ

theorem Markov.continuous_joint (h : Markov hM P) :
    ∃ π : Measure (E (n+2) × E (n+2)), IsFiniteMeasure π ∧ ContinuousJoint hM P π := by
  obtain ⟨μ,hμ⟩ := Mesh.exists_compact_joint h
  let F : M × M → E (n+2) × E (n+2) := fun z => (z.1.val,z.2.val)
  have hm : Measurable F := by unfold F; fun_prop
  let π := (μ : Measure (M × M)).map F
  have hp (f g : E (n+2) → ℝ) (hf : Continuous f) (hg : Continuous g) :
      (∫ z, f z.1 * g z.2 ∂π) = ⟪surfaceL2 hM f hf,P (surfaceL2 hM g hg)⟫_ℝ := by
    unfold π
    rw [integral_map hm.aemeasurable
      (show Continuous (fun z : E (n+2) × E (n+2) => f z.1 * g z.2) by fun_prop).aestronglyMeasurable]
    exact hμ f g hf hg
  have hs : π.map Prod.swap = π := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro f g
    rw [integral_map measurable_swap.aemeasurable
      (show Continuous (fun z : E (n+2) × E (n+2) => f z.1 * g z.2) by fun_prop).aestronglyMeasurable]
    change (∫ z, f z.2 * g z.1 ∂π) = _
    conv_lhs => enter [2,z]; rw [mul_comm]
    rw [hp g f g.continuous f.continuous,hp f g f.continuous g.continuous,
      real_inner_comm, h.symm]
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hl : π.map Prod.fst = surfaceMeasure M := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := hp f (fun _ => 1) f.continuous continuous_const
    change _ = ⟪_,P (surfaceOneL2 hM)⟫_ℝ at h1
    simpa only [mul_one,h.one,inner_surfaceL2_one] using h1
  refine ⟨π,inferInstance,hl,?_,hs,hp⟩
  calc
    _ = (π.map Prod.swap).map Prod.fst := (Measure.map_map measurable_fst measurable_swap).symm
    _ = _ := by rw [hs,hl]

end YauGap.Normal
