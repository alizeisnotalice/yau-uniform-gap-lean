module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Bases

/-! # Measurable localization of chart comparisons

A second-countable domain allows a countable disjoint partition subordinate
to any open cover. This avoids boundary regularity assumptions on the
measurable subsets used in the area formula. -/

@[expose] public noncomputable section

namespace YauGap.Area

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Function

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] {U S : Set X}

/-- A countably additive property that holds on all measurable subsets of each
member of an open cover holds on the whole measurable set. -/
theorem measurable_local_to_global (hS : MeasurableSet S) (hSU : S ⊆ U) (P : Set X → Prop)
    (he : P ∅)
    (hu : ∀ t : ℕ → Set X, (∀ i, MeasurableSet (t i)) → (∀ i, t i ⊆ U) →
      Pairwise (Disjoint on t) → (∀ i, P (t i)) → P (⋃ i, t i))
    (hloc : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ A ⊆ O, MeasurableSet A → P A) :
    P S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact he
  choose W hW hmem hP using
    (show ∀ y : U, ∃ O, IsOpen O ∧ y.val ∈ O ∧ ∀ A ⊆ O, MeasurableSet A → P A
      from fun y => hloc y y.property)
  obtain ⟨T, ht, hT⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hc (y) (hy : y ∈ S) : ∃ i ∈ T, y ∈ W i := by
    have h : y ∈ ⋃ i ∈ T, W i := by
      rw [hT]
      exact mem_iUnion.mpr ⟨⟨y, hSU hy⟩, hmem _⟩
    simpa only [Set.mem_iUnion, exists_prop] using h
  obtain ⟨z, hz, _⟩ := hc x hx
  obtain ⟨φ, hφ⟩ := ht.exists_eq_range ⟨z, hz⟩
  let V := fun i => S ∩ W (φ i)
  have hV (i) : MeasurableSet (V i) := hS.inter (hW _).measurableSet
  have hpart : ⋃ i, disjointed V i = S := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) ?_
    intro y hy
    obtain ⟨i, hi, hiy⟩ := hc y hy
    rw [hφ] at hi
    obtain ⟨j, rfl⟩ := hi
    exact mem_iUnion.mpr ⟨j, hy, hiy⟩
  rw [← hpart]
  exact hu _ (MeasurableSet.disjointed hV)
    (fun i => (disjointed_subset V i).trans (inter_subset_left.trans hSU))
    (disjoint_disjointed V)
    (fun i => hP (φ i) _ ((disjointed_subset V i).trans inter_subset_right)
      (MeasurableSet.disjointed hV i))

variable [MeasurableSpace Y]

/-- The image measure and the integral of the density can be compared on the
whole parameter set with the same constant used in the local bounds. -/
theorem image_measure_comparison
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (J : X → ℝ≥0∞)
    (hS : MeasurableSet S) (hSU : S ⊆ U) (hinj : InjOn f U)
    (hfm : ∀ A ⊆ U, MeasurableSet A → MeasurableSet (f '' A))
    (K : ℝ≥0∞)
    (hloc : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ A ⊆ O, MeasurableSet A →
      ν (f '' A) ≤ K * (∫⁻ x in A, J x ∂μ) ∧ (∫⁻ x in A, J x ∂μ) ≤ K * ν (f '' A)) :
    ν (f '' S) ≤ K * (∫⁻ x in S, J x ∂μ) ∧ (∫⁻ x in S, J x ∂μ) ≤ K * ν (f '' S) := by
  refine measurable_local_to_global hS hSU
    (fun A => ν (f '' A) ≤ K * (∫⁻ x in A, J x ∂μ) ∧
      (∫⁻ x in A, J x ∂μ) ≤ K * ν (f '' A)) (by simp) ?_ hloc
  intro t ht htU hd hcomp
  have hd' : Pairwise (Disjoint on fun i => f '' t i) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have he := hinj (htU j hy) (htU i hx) hxy
    exact Set.disjoint_left.mp (hd hij) hx (he ▸ hy)
  have hm (i) : MeasurableSet (f '' t i) := hfm _ (htU i) (ht i)
  rw [image_iUnion, measure_iUnion hd' hm, lintegral_iUnion ht hd,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun i => (hcomp i).1,
    tsum_le_tsum fun i => (hcomp i).2⟩

end YauGap.Area
