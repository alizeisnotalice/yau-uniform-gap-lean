module

public import YauGap.Separation.Global

/-! # The complementary domains in ambient coordinates -/

@[expose] public noncomputable section

open Set Filter Topology Metric

namespace YauGap.Separation

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool}

theorem region_mem_iff {x : Round n} {b : Bool} :
    x.val ∈ region M c b ↔ x.val ∉ M ∧ c x = b := by
  change x.val ∈ Subtype.val '' side (wall M) c b ↔ x ∈ side (wall M) c b
  exact Subtype.val_injective.mem_set_image

theorem region_subset (M : Set (E (n+2))) (c : Round n → Bool) (b : Bool) :
    region M c b ⊆ Round n \ M := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.property, hx.1⟩

theorem region_disjoint (M : Set (E (n+2))) (c : Round n → Bool) :
    Disjoint (region M c false) (region M c true) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hy
  exact Bool.false_ne_true (hx.2.symm.trans (region_mem_iff.mp hy).2)

theorem region_union (M : Set (E (n+2))) (c : Round n → Bool) :
    region M c false ∪ region M c true = Round n \ M := by
  unfold region
  rw [← image_union, side_union]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, h, rfl⟩

namespace GlobalSides

theorem region_connected (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    IsConnected (region M c b) :=
  (hc.connected_side (wall_closed hM) (round_preconnected n) (wall_connected hM) b).image
    _ continuous_subtypeVal.continuousOn

theorem region_open (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    ∃ O : Set (E (n+2)), IsOpen O ∧ region M c b = Round n ∩ O := by
  obtain ⟨O, ho, hO⟩ := IsInducing.subtypeVal.isOpen_iff.mp (hc.isOpen_side (wall_closed hM) b)
  refine ⟨O, ho, ?_⟩
  rw [region, ← hO, Subtype.image_preimage_val]

theorem region_closure (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    closure (region M c b) = region M c b ∪ M := by
  have hr : IsClosed (Round n) := isClosed_sphere
  rw [region, hr.isClosedEmbedding_subtypeVal.closure_image_eq, hc.closure_side (wall_closed hM),
    image_union, wall_image hM]

theorem region_measurable (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    MeasurableSet (region M c b) := by
  obtain ⟨O, ho, he⟩ := hc.region_open hM b
  rw [he]
  exact isClosed_sphere.measurableSet.inter ho.measurableSet

end GlobalSides

/-- Both complementary domains are connected, are relatively open in the
round sphere and have exactly the embedded hypersurface as their relative
boundary. All choices occur after the input hypersurface is specified. -/
theorem two_sided_separation (hM : Hypersurface M) (hn : 0 < n) :
    ∃ A B : Set (E (n+2)), IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = Round n \ M ∧ closure A = A ∪ M ∧ closure B = B ∪ M ∧
      (∃ O, IsOpen O ∧ A = Round n ∩ O) ∧ (∃ O, IsOpen O ∧ B = Round n ∩ O) := by
  obtain ⟨c, hc⟩ := exists_global_sides hM hn
  exact ⟨_, _, hc.region_connected hM false, hc.region_connected hM true,
    region_disjoint M c, region_union M c, hc.region_closure hM false,
    hc.region_closure hM true, hc.region_open hM false, hc.region_open hM true⟩

end YauGap.Separation
