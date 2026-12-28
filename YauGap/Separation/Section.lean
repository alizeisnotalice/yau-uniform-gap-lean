module

public import YauGap.Separation.Transition

/-! # From a section of the double cover to a consistent choice of sides -/

@[expose] public noncomputable section

open Set Filter Topology

namespace YauGap.Separation

variable {B : Type*} [TopologicalSpace B] {D : Set B}

def GlobalSides (D : Set B) (c : B → Bool) : Prop :=
  ContinuousOn c Dᶜ ∧ ∀ x ∈ D, SplitsAt D c x

theorem global_of_local {a : B → SideChart D} (ha : ∀ x, x ∈ (a x).base)
    (c : B → Bool) (h : ∀ x, ∃ b, ∀ᶠ y in 𝓝[Dᶜ] x, c y = (b ^^ (a x).label y)) :
    GlobalSides D c := by
  constructor
  · intro x hx
    obtain ⟨b, hb⟩ := h x
    have hp : ∀ᶠ y in 𝓝[Dᶜ] x, (a x).label y = (a x).label x := by
      have he : 𝓝[Dᶜ] x ≤ 𝓝[(a x).base \ D] x :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (inter_mem (mem_nhdsWithin_of_mem_nhds ((a x).isOpen.mem_nhds (ha x))) self_mem_nhdsWithin))
      exact (((a x).cont x ⟨ha x, hx⟩).mono_left he).eventually
        ((isOpen_discrete _).mem_nhds (mem_singleton_self _))
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hb.and hp).mono fun y hy => hy.1.trans
      ((congrArg (b ^^ ·) hy.2).trans (hb.self_of_nhdsWithin hx).symm)
  · intro x hx V hV
    obtain ⟨b, hb⟩ := h x
    obtain ⟨W, hw, hwV, hh⟩ := (a x).splits x (ha x) hx _
      (inter_mem hV (eventually_nhdsWithin_iff.mp hb))
    refine ⟨W, hw, fun _ hy => (hwV hy).1, fun t => ?_⟩
    have he : part D W c t = part D W (a x).label (b ^^ t) := by
      ext y
      simp only [part, mem_ofPred_eq]
      refine and_congr_right fun hy => and_congr_right fun hyD => ?_
      rw [(hwV hy).2 hyD]
      cases b <;> cases t <;> cases (a x).label y <;> decide
    rw [he]
    exact hh _

open SideChart

theorem sides_of_section (hD : IsClosed D) (a : B → SideChart D)
    (ha : ∀ x, x ∈ (a x).base) (s : B → (sideCover hD a ha).TotalSpace)
    (hs : Continuous s) (hp : ∀ y, (s y).proj = y) : ∃ c, GlobalSides D c := by
  let Z := sideCover hD a ha
  let g (y : B) : Bool := (s y).snd
  let c (y : B) := g y ^^ (a y).label y
  refine ⟨c, global_of_local ha c ?_⟩
  intro x
  let C := a x
  let f (y : B) := (Z.localTriv C (s y)).2
  have hmem : s x ∈ (Z.localTriv C).source := by
    rw [Z.mem_localTriv_source, hp]
    exact ha x
  have hct : ContinuousAt f x :=
    ((Z.localTriv C).toOpenPartialHomeomorph.continuousAt hmem |>.comp hs.continuousAt).snd
  have hloc : ∀ᶠ y in 𝓝 x, f y = f x :=
    hct.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (mem_singleton_self _))
  refine ⟨f x, ?_⟩
  filter_upwards [hloc.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (C.isOpen.mem_nhds (ha x)), self_mem_nhdsWithin] with y hy hCy hD'
  have he : f y = (g y ^^ changeSide hD (a y) C y) := by
    change (g y ^^ changeSide hD (a (s y).proj) C (s y).proj) = _
    rw [hp]
  rw [← hy, he, changeSide_eq hD ⟨ha y, hCy⟩ hD']
  change (g y ^^ (a y).label y) = ((g y ^^ ((a y).label y ^^ C.label y)) ^^ C.label y)
  cases g y <;> cases (a y).label y <;> cases C.label y <;> rfl

end YauGap.Separation
