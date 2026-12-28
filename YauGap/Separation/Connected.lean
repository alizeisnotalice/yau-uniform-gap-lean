module

public import YauGap.Separation.Section

/-! # The two global labels give connected domains with common frontier -/

@[expose] public noncomputable section

open Set Filter Topology

namespace YauGap.Separation

variable {B : Type*} [TopologicalSpace B] {D : Set B} {c : B → Bool}

def side (D : Set B) (c : B → Bool) (b : Bool) : Set B :=
  {x | x ∉ D ∧ c x = b}

omit [TopologicalSpace B] in
theorem side_union (D : Set B) (c : B → Bool) :
    side D c false ∪ side D c true = Dᶜ := by
  ext x
  simp only [side, mem_union, mem_ofPred_eq, mem_compl_iff]
  cases c x <;> simp

omit [TopologicalSpace B] in
theorem side_disjoint (D : Set B) (c : B → Bool) :
    Disjoint (side D c false) (side D c true) := by
  exact disjoint_left.mpr fun _ h₁ h₂ => Bool.false_ne_true (h₁.2.symm.trans h₂.2)

namespace GlobalSides

variable (hc : GlobalSides D c) (hD : IsClosed D)

include hc hD in
theorem isOpen_side (b : Bool) : IsOpen (side D c b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hu : Dᶜ ∈ 𝓝 x := hD.isOpen_compl.mem_nhds hx.1
  have he : ∀ᶠ y in 𝓝 x, c y = c x := (hc.1.continuousAt hu).preimage_mem_nhds
    ((isOpen_discrete _).mem_nhds (mem_singleton_self _))
  exact (he.and hu).mono fun _ hy => ⟨hy.2, hy.1.trans hx.2⟩

include hc in
theorem subset_closure_side (b : Bool) : D ⊆ closure (side D c b) := by
  intro x hx
  refine mem_closure_iff_nhds.mpr fun V hV => ?_
  obtain ⟨y, hy, ha⟩ := (hc.2 x hx).exists_label hV b
  exact ⟨y, hy, ha⟩

include hc hD in
theorem closure_side (b : Bool) : closure (side D c b) = side D c b ∪ D := by
  refine Subset.antisymm ?_ (union_subset subset_closure (hc.subset_closure_side b))
  intro x hx
  by_cases h : x ∈ D
  · exact Or.inr h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _
    ((hc.isOpen_side hD (c x)).mem_nhds (show x ∈ side D c (c x) from ⟨h, rfl⟩))
  exact Or.inl ⟨h, hy.2.symm.trans hy'.2⟩

include hc hD in
theorem frontier_side (b : Bool) : frontier (side D c b) = D := by
  rw [frontier, hc.closure_side hD, (hc.isOpen_side hD b).interior_eq]
  ext x
  change (x ∈ side D c b ∪ D ∧ x ∉ side D c b) ↔ x ∈ D
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hs => hs.1 h⟩⟩

include hc hD in
/-- Any nontrivial relatively clopen part of a side must reach the wall. -/
theorem reaches_wall (hB : IsPreconnected (univ : Set B)) (hne : D.Nonempty)
    (b : Bool) {U V : Set B} (hu : IsOpen U) (hv : IsOpen V)
    (hcov : side D c b ⊆ U ∪ V) (hsep : ∀ x ∈ side D c b, x ∈ U → x ∈ V → False)
    (hpart : (side D c b ∩ U).Nonempty) :
    (D ∩ closure (side D c b ∩ U)).Nonempty := by
  let S := side D c b ∩ U
  have ho : IsOpen S := (hc.isOpen_side hD b).inter hu
  obtain ⟨x, hx⟩ := hne
  have hxo : x ∈ Sᶜ := fun h => h.1.1 hx
  have hcov' : (univ : Set B) ⊆ closure S ∪ Sᶜ :=
    fun y _ => or_iff_not_imp_right.mpr fun hy => subset_closure (not_not.mp hy)
  obtain ⟨z, _, hz, hout⟩ := isPreconnected_closed_iff.mp hB _ _
    isClosed_closure ho.isClosed_compl hcov'
    (hpart.mono fun y hy => ⟨mem_univ _, subset_closure hy⟩) ⟨x, mem_univ _, hxo⟩
  have hh : z ∈ closure (side D c b) := closure_mono inter_subset_left hz
  rw [hc.closure_side hD] at hh
  rcases hh with hs | hd
  · have hzv := (hcov hs).resolve_left (fun hu' => hout ⟨hs, hu'⟩)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hz V (hv.mem_nhds hzv)
    exact (hsep y hy'.1 hy'.2 hy).elim
  · exact ⟨z, hd, hz⟩

include hc hD in
theorem connected_side (hB : IsPreconnected (univ : Set B)) (hd : IsConnected D)
    (b : Bool) : IsConnected (side D c b) := by
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨y, _, hy⟩ := (hc.2 x hx).exists_label univ_mem b
  refine ⟨⟨y, hy⟩, ?_⟩
  intro U V hu hv hcov h₁ h₂
  by_contra hsep
  have hno : ∀ z ∈ side D c b, z ∈ U → z ∈ V → False :=
    fun z hz zu zv => hsep ⟨z, hz, zu, zv⟩
  have hc₁ := hc.reaches_wall hD hB hd.nonempty b hu hv hcov hno h₁
  have hc₂ := hc.reaches_wall hD hB hd.nonempty b hv hu
    (hcov.trans (union_comm _ _).subset) (fun z hz zv zu => hno z hz zu zv) h₂
  have hcover : D ⊆ closure (side D c b ∩ U) ∪ closure (side D c b ∩ V) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hcov]
    exact hc.subset_closure_side b
  obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hd.isPreconnected _ _
    isClosed_closure isClosed_closure hcover hc₁ hc₂
  obtain ⟨W, hw, _, hsplit⟩ := hc.2 z hz _ univ_mem
  obtain ⟨u, huW, hus, huu⟩ := mem_closure_iff_nhds.mp hz₁ _ hw
  obtain ⟨v, hvW, hvs, hvv⟩ := mem_closure_iff_nhds.mp hz₂ _ hw
  obtain ⟨w, hw', hw₁, hw₂⟩ := (hsplit b).1 U V hu hv (fun _ h => hcov h.2)
    ⟨u, ⟨huW, hus⟩, huu⟩ ⟨v, ⟨hvW, hvs⟩, hvv⟩
  exact hno w hw'.2 hw₁ hw₂

end GlobalSides

end YauGap.Separation
