module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact

/-! # Propagation on a connected compact set

A neighborhood estimate can be propagated along overlaps meeting the
underlying set. The neighborhoods are open in the ambient space. Their
intersections away from the underlying set play no role. -/

@[expose] public section

namespace YauGap.Poincare

open Set

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- Globalize a local property by using overlaps on the support and a finite cover. -/
theorem propagate_on_compact
    (hc : IsCompact K) (hk : IsConnected K)
    (good localBound : Set X → Prop)
    (hempty : good ∅)
    (hunion : ∀ S T : Set X, IsOpen S → IsOpen T → good S → good T → good (S ∪ T))
    (hbase : ∃ S, IsOpen S ∧ (K ∩ S).Nonempty ∧ good S)
    (hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ localBound U)
    (hstep : ∀ S T : Set X, IsOpen S → IsOpen T → localBound S → good T →
      (K ∩ (S ∩ T)).Nonempty → good S) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ good O := by
  classical
  let G : Set X := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ good U}
  let W : Set X := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ K ∩ U, y ∉ G}
  have hoG : IsOpen G := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨U, ho, hx, hu⟩
    exact ⟨U, fun y hy => ⟨U, ho, hy, hu⟩, ho, hx⟩
  have hoW : IsOpen W := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨U, ho, hx, hu⟩
    exact ⟨U, fun y hy => ⟨U, ho, hy, hu⟩, ho, hx⟩
  have hcover : K ⊆ G ∪ W := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inl hxG
    obtain ⟨S, hoS, hxS, hs⟩ := hloc x hx
    refine Or.inr ⟨S, hoS, hxS, ?_⟩
    rintro y ⟨hy, hyS⟩ ⟨T, hoT, hyT, ht⟩
    exact hxG ⟨S, hoS, hxS, hstep S T hoS hoT hs ht ⟨y, hy, hyS, hyT⟩⟩
  have hKG : K ⊆ G := by
    intro x hx
    rcases hcover hx with hg | hw
    · exact hg
    obtain ⟨S, hs, ⟨z, hz, hzS⟩, hgS⟩ := hbase
    obtain ⟨y, hy, hyG, U, hoU, hyU, hu⟩ := hk.isPreconnected G W hoG hoW hcover
      ⟨z, hz, S, hs, hzS, hgS⟩ ⟨x, hx, hw⟩
    exact (hu y ⟨hy, hyU⟩ hyG).elim
  choose O ho hmem hg using (show ∀ x : K, ∃ U, IsOpen U ∧ x.val ∈ U ∧ good U from
    fun x => hKG x.property)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩)
  have h_open (s : Finset K) : IsOpen (⋃ i ∈ s, O i) :=
    isOpen_biUnion (fun i _ => ho i)
  refine ⟨_, h_open t, ht, ?_⟩
  clear ht
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using hempty
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hunion _ _ (ho i) (h_open s) (hg i) ih

end YauGap.Poincare
