module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Flat points and the variation measure on a line (Section 6.5)

At two flat points of a concave function the negative derivative takes the
same value. The entire *closed* interval between them is null for the
variation measure. Countably many such intervals cover all the flat points.
This includes singleton sets and does not depend on measurability of the set. -/

@[expose] public section

namespace YauGap.Limit

open Set MeasureTheory Function

/-- A countable cover by intervals with endpoints in the set. -/
theorem null_of_null_intervals (μ : Measure ℝ) (A : Set ℝ)
    (h : ∀ a ∈ A, ∀ b ∈ A, μ (Icc a b) = 0) : μ A = 0 := by
  obtain ⟨L, hL, hLc, hLx⟩ := exists_countable_subset_mem_closure_inter_Iic A
  obtain ⟨R, hR, hRc, hRx⟩ := exists_countable_subset_mem_closure_inter_Ici A
  have cover : A ⊆ ⋃ a ∈ L, ⋃ b ∈ R, Icc a b := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := closure_nonempty_iff.mp
      (show (closure (L ∩ Iic x)).Nonempty from ⟨x, hLx x hx⟩)
    obtain ⟨b, hb, hxb⟩ := closure_nonempty_iff.mp
      (show (closure (R ∩ Ici x)).Nonempty from ⟨x, hRx x hx⟩)
    exact mem_biUnion ha (mem_biUnion hb ⟨hax, hxb⟩)
  apply measure_mono_null cover
  exact (measure_biUnion_null_iff hLc).mpr fun a ha =>
    (measure_biUnion_null_iff hRc).mpr fun b hb => h a (hL ha) b (hR hb)

/-- A Stieltjes measure gives no mass to any level set on which both
one-sided values agree. -/
theorem stieltjes_level_null (F : StieltjesFunction ℝ) (c : ℝ) (A : Set ℝ)
    (h : ∀ x ∈ A, F x = c ∧ leftLim F x = c) : F.measure A = 0 := by
  refine null_of_null_intervals _ _ fun a ha b hb => ?_
  rw [F.measure_Icc, (h b hb).1, (h a ha).2]
  simp

/-- The variation measure of the negative derivative on a line vanishes
on the differentiable points with zero derivative. Its values outside
the set can be taken from any monotone right-continuous extension. -/
theorem line_variation_flat_null (g : ℝ → ℝ) (F : StieltjesFunction ℝ)
    (A : Set ℝ)
    (hr : ∀ x ∈ A, F x = -derivWithin g (Ici x) x)
    (hl : ∀ x ∈ A, leftLim F x = -derivWithin g (Iic x) x)
    (hflat : ∀ x ∈ A, HasDerivAt g 0 x) : F.measure A = 0 := by
  refine stieltjes_level_null F 0 A fun x hx => ?_
  have hg := hflat x hx
  rw [hr x hx, hl x hx,
    hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x),
    hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)]
  simp

/-- The chain rule applies on each line through a flat point, with no
ambient almost-everywhere restriction. -/
theorem line_flat_of_frechet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {l : ℝ → E} {t : ℝ} {v : E}
    (hw : HasFDerivAt w (0 : E →L[ℝ] ℝ) (l t))
    (hl : HasDerivAt l v t) : HasDerivAt (w ∘ l) 0 t := by
  simpa using hw.comp_hasDerivAt t hl

end YauGap.Limit
