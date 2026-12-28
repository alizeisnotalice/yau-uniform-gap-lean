module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Inverse germs determine a chart on open neighborhoods -/

@[expose] public noncomputable section

open Set Topology Filter

namespace YauGap.Separation

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

private theorem open_inter_preimage {F : A → B} {U : Set A} {V : Set B}
    (hu : IsOpen U) (hv : IsOpen V) (h : ∀ x ∈ U, ContinuousAt F x) :
    IsOpen (U ∩ F ⁻¹' V) := by
  exact isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hu.mem_nhds hx.1)
    ((h x hx.1).preimage_mem_nhds (hv.mem_nhds hx.2))

theorem chart_of_germs {D : Set B} {R : Set A} (F : A → B) (G : B → A)
    {x : A} {y : B} (hxy : F x = y)
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt F z ∧ G (F z) = z ∧ (F z ∈ D ↔ z ∈ R))
    (hg : ∀ᶠ t in 𝓝 y, ContinuousAt G t ∧ F (G t) = t) :
    ∃ e : OpenPartialHomeomorph B A, y ∈ e.source ∧ e y = x ∧
      (∀ t ∈ e.source, t ∈ D ↔ e t ∈ R) ∧ (∀ t, e t = G t) ∧ (∀ z, e.symm z = F z) := by
  obtain ⟨U, hu, ho, hxu⟩ := mem_nhds_iff.mp hf
  obtain ⟨V, hv, hv', hyv⟩ := mem_nhds_iff.mp hg
  have hgi : G y = x := hxy ▸ (hu hxu).2.1
  let e : OpenPartialHomeomorph B A :=
    { toFun := G
      invFun := F
      source := V ∩ G ⁻¹' U
      target := U ∩ F ⁻¹' V
      map_source' := fun t ht => ⟨ht.2, show F (G t) ∈ V by rw [(hv ht.1).2]; exact ht.1⟩
      map_target' := fun z hz => ⟨hz.2, show G (F z) ∈ U by rw [(hu hz.1).2.1]; exact hz.1⟩
      left_inv' := fun _ ht => (hv ht.1).2
      right_inv' := fun _ hz => (hu hz.1).2.1
      open_source := open_inter_preimage hv' ho fun _ h => (hv h).1
      open_target := open_inter_preimage ho hv' fun _ h => (hu h).1
      continuousOn_toFun := fun _ h => (hv h.1).1.continuousWithinAt
      continuousOn_invFun := fun _ h => (hu h.1).1.continuousWithinAt }
  refine ⟨e, ⟨hyv, show G y ∈ U by rw [hgi]; exact hxu⟩, hgi, ?_, fun _ => rfl, fun _ => rfl⟩
  intro t ht
  have h : F (G t) ∈ D ↔ G t ∈ R := (hu ht.2).2.2
  rw [(hv ht.1).2] at h
  exact h

end YauGap.Separation
