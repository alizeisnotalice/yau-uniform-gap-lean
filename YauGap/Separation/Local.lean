module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order

/-! # Local sides of a codimension-one wall and transition functions -/

@[expose] public noncomputable section

open Set Filter Topology

namespace YauGap.Separation

variable {B : Type*} [TopologicalSpace B] {D : Set B}

/-- The part with label `b` in a neighborhood `V` away from the wall `D`. -/
def part (D V : Set B) (label : B → Bool) (b : Bool) : Set B :=
  {y | y ∈ V ∧ y ∉ D ∧ label y = b}

/-- In arbitrarily small neighborhoods of the center on the wall, each of
the two labeled regions is connected and accumulates at the center. -/
def SplitsAt (D : Set B) (label : B → Bool) (x : B) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∀ b,
    IsPreconnected (part D W label b) ∧ x ∈ closure (part D W label b)

/-- A chart can also be disjoint from the wall. The values on the wall do
not matter. -/
structure SideChart (D : Set B) where
  base : Set B
  isOpen : IsOpen base
  label : B → Bool
  cont : ContinuousOn label (base \ D)
  splits : ∀ x ∈ base, x ∈ D → SplitsAt D label x

private theorem side_nonempty {x : B} {S : Set B} (hx : x ∈ closure S) : S.Nonempty := by
  by_contra! h
  simp [h] at hx

theorem SplitsAt.exists_label {x : B} {label : B → Bool} (hs : SplitsAt D label x)
    {V : Set B} (hV : V ∈ 𝓝 x) (b : Bool) : ∃ y ∈ V, y ∉ D ∧ label y = b := by
  obtain ⟨W, _, hWV, hw⟩ := hs V hV
  obtain ⟨y, hy⟩ := side_nonempty (hw b).2
  exact ⟨y, hWV hy.1, hy.2⟩

theorem SplitsAt.factors {x : B} {c d : B → Bool} {V : Set B}
    (hc : SplitsAt D c x) (hV : V ∈ 𝓝 x) (hd : ContinuousOn d (V \ D)) :
    ∃ f : Bool → Bool, ∀ᶠ y in 𝓝[Dᶜ] x, d y = f (c y) := by
  obtain ⟨W, hw, hwV, hsplit⟩ := hc V hV
  have hn (b : Bool) : (part D W c b).Nonempty := side_nonempty (hsplit b).2
  choose z hz using hn
  refine ⟨fun b => d (z b), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hw, self_mem_nhdsWithin] with y hy hyD
  exact (hsplit (c y)).1.constant (hd.mono fun _ h => ⟨hwV h.1, h.2.1⟩)
    ⟨hy, hyD, rfl⟩ (hz (c y))

theorem SplitsAt.flip {x : B} {c d : B → Bool} {V : Set B}
    (hc : SplitsAt D c x) (hd : SplitsAt D d x) (hV : V ∈ 𝓝 x)
    (hdc : ContinuousOn d (V \ D)) :
    ∃ b : Bool, ∀ᶠ y in 𝓝[Dᶜ] x, (c y ^^ d y) = b := by
  obtain ⟨f, hf⟩ := hc.factors hV hdc
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨y, hy, hyD, hb⟩ := hd.exists_label (eventually_nhdsWithin_iff.mp hf) b
    exact ⟨c y, (hy hyD).symm.trans hb⟩
  have hne : f false ≠ f true :=
    (Finite.injective_iff_surjective.mpr hsurj).ne (by decide)
  refine ⟨f false, hf.mono fun y hy => ?_⟩
  rw [hy]
  cases h : c y
  · simp
  · revert hne
    cases f true <;> cases f false <;> decide

namespace SideChart

variable {x : B} (C A : SideChart D)

theorem neBot (hx : x ∈ C.base) : NeBot (𝓝[Dᶜ] x) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  by_cases h : x ∈ D
  · rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨y, hy, hD, _⟩ := (C.splits x hx h).exists_label hV false
    exact ⟨y, hy, hD⟩
  · exact subset_closure h

theorem exists_transition (hD : IsClosed D) (hx : x ∈ C.base ∩ A.base) :
    ∃ b : Bool, ∀ᶠ y in 𝓝[Dᶜ] x, (C.label y ^^ A.label y) = b := by
  by_cases h : x ∈ D
  · exact (C.splits x hx.1 h).flip (A.splits x hx.2 h)
      (A.isOpen.mem_nhds hx.2) A.cont
  · have hloc (H : SideChart D) (hh : x ∈ H.base) :
        ∀ᶠ y in 𝓝 x, H.label y = H.label x := by
      have ht := H.cont.continuousAt ((H.isOpen.sdiff hD).mem_nhds ⟨hh, h⟩)
      exact ht.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (mem_singleton_self _))
    exact ⟨_, ((hloc C hx.1).and (hloc A hx.2)).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ he => congrArg₂ (· ^^ ·) he.1 he.2⟩

end SideChart

end YauGap.Separation
