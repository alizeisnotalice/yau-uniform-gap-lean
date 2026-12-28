module

public import YauGap.Separation.Local
public import Mathlib.Topology.Covering.Basic

/-! # A locally constant change of sides, including at points of the wall -/

@[expose] public noncomputable section

open Set Filter Topology

namespace YauGap.Separation.SideChart

variable {B : Type*} [TopologicalSpace B] {D : Set B} {x : B}

def changeSide (hD : IsClosed D) (C A : SideChart D) (x : B) : Bool := by
  classical
  exact if hx : x ∈ C.base ∩ A.base then (C.exists_transition A hD hx).choose else false

theorem changeSide_spec (hD : IsClosed D) {C A : SideChart D} (hx : x ∈ C.base ∩ A.base) :
    ∀ᶠ y in 𝓝[Dᶜ] x, (C.label y ^^ A.label y) = changeSide hD C A x := by
  rw [changeSide, dite_eq_left hx]
  exact (C.exists_transition A hD hx).choose_spec

theorem changeSide_eq (hD : IsClosed D) {C A : SideChart D} (hx : x ∈ C.base ∩ A.base)
    (hout : x ∉ D) : changeSide hD C A x = (C.label x ^^ A.label x) :=
  ((changeSide_spec hD hx).self_of_nhdsWithin hout).symm

theorem changeSide_local (hD : IsClosed D) {C A : SideChart D}
    (hx : x ∈ C.base ∩ A.base) :
    ∀ᶠ y in 𝓝 x, changeSide hD C A y = changeSide hD C A x := by
  have hh := eventually_nhdsWithin_iff.mp (changeSide_spec hD hx)
  filter_upwards [(C.isOpen.inter A.isOpen).mem_nhds hx, eventually_eventually_nhds.mpr hh]
    with y hy he
  have := C.neBot hy.1
  obtain ⟨z, hz, h⟩ :=
    ((changeSide_spec hD hy).and (eventually_nhdsWithin_iff.mpr he)).exists
  exact hz.symm.trans h

theorem changeSide_self (hD : IsClosed D) {C : SideChart D} (hx : x ∈ C.base) :
    changeSide hD C C x = false := by
  have := C.neBot hx
  obtain ⟨y, hy⟩ := (changeSide_spec hD (C := C) (A := C) ⟨hx, hx⟩).exists
  rw [← hy]
  cases C.label y <;> rfl

theorem changeSide_comp (hD : IsClosed D) {C A H : SideChart D}
    (hx : x ∈ C.base ∩ A.base ∩ H.base) (b : Bool) :
    ((b ^^ changeSide hD C A x) ^^ changeSide hD A H x) =
      (b ^^ changeSide hD C H x) := by
  have := C.neBot hx.1.1
  obtain ⟨y, h₁, h₂, h₃⟩ := ((changeSide_spec hD hx.1).and
    ((changeSide_spec hD (C := A) (A := H) ⟨hx.1.2, hx.2⟩).and
      (changeSide_spec hD (C := C) (A := H) ⟨hx.1.1, hx.2⟩))).exists
  rw [← h₁, ← h₂, ← h₃]
  cases b <;> cases C.label y <;> cases A.label y <;> cases H.label y <;> rfl

/-- The two labels form a two-sheeted covering. The fiber over a wall
point records a choice between the two local germs. -/
def sideCover (hD : IsClosed D) (a : B → SideChart D) (ha : ∀ x, x ∈ (a x).base) :
    FiberBundleCore (SideChart D) B Bool where
  baseSet := base
  isOpen_baseSet := isOpen
  indexAt := a
  mem_baseSet_at := ha
  coordChange C A x b := b ^^ changeSide hD C A x
  coordChange_self C _ hx b := by rw [changeSide_self hD hx]; cases b <;> rfl
  coordChange_comp _ _ _ _ hx b := changeSide_comp hD hx b
  continuousOn_coordChange C A := by
    intro p hp
    have hloc := (continuous_fst.tendsto p).eventually (changeSide_local hD (C := C) (A := A) hp.1)
    have hconst : ∀ᶠ q : B × Bool in 𝓝 p, q.2 = p.2 :=
      (continuous_snd.tendsto p).eventually
        (isOpen_discrete _ |>.mem_nhds (mem_singleton_self _))
    apply ContinuousAt.continuousWithinAt
    refine (continuousAt_const (y := p.2 ^^ changeSide hD C A p.1)).congr_of_eventuallyEq ?_
    filter_upwards [hloc, hconst] with q h₁ h₂
    exact congrArg₂ (· ^^ ·) h₂ h₁

end YauGap.Separation.SideChart
