module

public import YauGap.Geometry.ReillyBoundaryNeighborhood
public import YauGap.Geometry.ReillySplitChartBox
public import YauGap.Separation.Regions

@[expose] public section

open Function Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

private theorem isConnected_subset_one_relative_open {S B D₁ D₂ O₁ O₂ : Set (LocalAmbient n)}
    (hB : IsConnected B) (hSub : B ⊆ D₁ ∪ D₂) (hOpen₁ : IsOpen O₁) (hOpen₂ : IsOpen O₂)
    (hD₁ : D₁ = S ∩ O₁) (hD₂ : D₂ = S ∩ O₂) (hDisj : Disjoint D₁ D₂) : B ⊆ D₁ ∨ B ⊆ D₂ := by
  by_contra hn
  obtain ⟨x, hxB, hx1⟩ := not_subset.mp (fun h => hn (Or.inl h))
  obtain ⟨y, hyB, hy2⟩ := not_subset.mp (fun h => hn (Or.inr h))
  have hx2 : x ∈ D₂ := (hSub hxB).resolve_left hx1
  have hy1 : y ∈ D₁ := (hSub hyB).resolve_right hy2
  have hBS : B ⊆ S := fun z hz => (hSub hz).elim
    (fun hd => (show z ∈ S ∩ O₁ from hD₁ ▸ hd).1)
    (fun hd => (show z ∈ S ∩ O₂ from hD₂ ▸ hd).1)
  have hBO : B ⊆ O₁ ∪ O₂ := fun z hz => (hSub hz).elim
    (fun hd => Or.inl (show z ∈ S ∩ O₁ from hD₁ ▸ hd).2)
    (fun hd => Or.inr (show z ∈ S ∩ O₂ from hD₂ ▸ hd).2)
  have hBO₁ : (B ∩ O₁).Nonempty := ⟨y, hyB, (show y ∈ S ∩ O₁ from hD₁ ▸ hy1).2⟩
  have hBO₂ : (B ∩ O₂).Nonempty := ⟨x, hxB, (show x ∈ S ∩ O₂ from hD₂ ▸ hx2).2⟩
  obtain ⟨z, hzB, hz₁, hz₂⟩ := hB.isPreconnected O₁ O₂ hOpen₁ hOpen₂ hBO hBO₁ hBO₂
  have hzD₁ : z ∈ D₁ := by rw [hD₁]; exact ⟨hBS hzB, hz₁⟩
  have hzD₂ : z ∈ D₂ := by rw [hD₂]; exact ⟨hBS hzB, hz₂⟩
  exact Set.disjoint_left.mp hDisj hzD₁ hzD₂

private theorem image_closedCoordinateBox_subset_closure_image
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} (hab : ∀ j, a j < b j) (hReg : Area.Regular O X)
    (hSub : closedCoordinateBox a b ⊆ O) :
    X '' closedCoordinateBox a b ⊆ closure (X '' openCoordinateBox a b) := by
  have hC : ContinuousOn X (closure (openCoordinateBox a b)) := by
    rw [closure_openCoordinateBox hab]
    exact hReg.2.1.continuousOn.mono hSub
  rw [← closure_openCoordinateBox hab]
  exact hC.image_closure

/-- The open halves of a normal-coordinate box lie in opposite complementary regions.
Their respective closed halves lie in the closures of those regions. -/
theorem normalCoordinateBox_opposite_regions
    {M D₁ D₂ O₁ O₂ V : Set (LocalAmbient n)} {q : LocalAmbient n}
    (hq : q ∈ M ∩ V) (hV : IsOpen V)
    (hD₁ : D₁ = sphere 0 1 ∩ O₁) (hD₂ : D₂ = sphere 0 1 ∩ O₂)
    (hOpen₁ : IsOpen O₁) (hOpen₂ : IsOpen O₂) (hDisj : Disjoint D₁ D₂)
    (hUnion : D₁ ∪ D₂ = sphere 0 1 \ M) (hcl₁ : M ⊆ closure D₁) (hcl₂ : M ⊆ closure D₂)
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1)) (hab : ∀ j, a j < b j)
    (hai : a i < 0) (hbi : 0 < b i) (hReg : Area.Regular O X)
    (hSub : closedCoordinateBox a b ⊆ O)
    (hChart : ∀ p ∈ O, ‖X p‖ = 1 ∧ (X p ∈ M ↔ p i = 0))
    (hCover : sphere 0 1 ∩ V ⊆ X '' openCoordinateBox a b) :
    let L := X '' openCoordinateBox a (update b i 0)
    let R := X '' openCoordinateBox (update a i 0) b
    let KL := X '' closedCoordinateBox a (update b i 0)
    let KR := X '' closedCoordinateBox (update a i 0) b
    (L ⊆ D₁ ∧ R ⊆ D₂ ∧ KL ⊆ closure D₁ ∧ KR ⊆ closure D₂) ∨
      (L ⊆ D₂ ∧ R ⊆ D₁ ∧ KL ⊆ closure D₂ ∧ KR ⊆ closure D₁) := by
  let bl := update b i (0 : ℝ)
  let ar := update a i (0 : ℝ)
  let L := X '' openCoordinateBox a bl
  let R := X '' openCoordinateBox ar b
  have hCutL : openCoordinateBox a bl = openCoordinateBox a b ∩ {p | p i < 0} :=
    openCoordinateBox_lower_split hbi.le
  have hCutR : openCoordinateBox ar b = openCoordinateBox a b ∩ {p | 0 < p i} :=
    openCoordinateBox_upper_split hai.le
  have hOn (p : LocalModel (n + 1)) (hp : p ∈ openCoordinateBox a b) :
      X p ∈ sphere 0 1 ∧ (X p ∈ M ↔ p i = 0) := by
    have h := hChart p (hSub (openCoordinateBox_subset_closed a b hp))
    exact ⟨by simpa only [mem_sphere, dist_zero_right] using h.1, h.2⟩
  have hIntoL : L ⊆ D₁ ∪ D₂ := by
    rw [hUnion]
    rintro _ ⟨p, hp, rfl⟩
    rw [hCutL] at hp
    exact ⟨(hOn p hp.1).1, fun h => (ne_of_lt hp.2) ((hOn p hp.1).2.mp h)⟩
  have hIntoR : R ⊆ D₁ ∪ D₂ := by
    rw [hUnion]
    rintro _ ⟨p, hp, rfl⟩
    rw [hCutR] at hp
    exact ⟨(hOn p hp.1).1, fun h => (ne_of_gt hp.2) ((hOn p hp.1).2.mp h)⟩
  have hAll : (D₁ ∪ D₂) ∩ V ⊆ L ∪ R := by
    rw [hUnion]
    rintro y ⟨⟨hyS, hyM⟩, hyV⟩
    obtain ⟨p, hp, rfl⟩ := hCover ⟨hyS, hyV⟩
    rcases lt_or_gt_of_ne (fun h => hyM ((hOn p hp).2.mpr h)) with hp' | hp'
    · exact Or.inl ⟨p, hCutL.symm ▸ ⟨hp, hp'⟩, rfl⟩
    · exact Or.inr ⟨p, hCutR.symm ▸ ⟨hp, hp'⟩, rfl⟩
  have hStrictL (j : Fin (n + 1)) : a j < bl j := by
    by_cases hj : j = i
    · subst j; simpa [bl] using hai
    · simpa [bl, update_of_ne hj] using hab j
  have hStrictR (j : Fin (n + 1)) : ar j < b j := by
    by_cases hj : j = i
    · subst j; simpa [ar] using hbi
    · simpa [ar, update_of_ne hj] using hab j
  have hConn (a' b' : Fin (n + 1) → ℝ) (hStrict : ∀ j, a' j < b' j)
      (hSub' : closedCoordinateBox a' b' ⊆ O) : IsConnected (X '' openCoordinateBox a' b') :=
    (isConnected_openCoordinateBox hStrict).image X
      (hReg.2.1.continuousOn.mono ((openCoordinateBox_subset_closed a' b').trans hSub'))
  have hSubL : closedCoordinateBox a bl ⊆ O := (closedCoordinateBox_lower_split_subset hbi.le).trans hSub
  have hSubR : closedCoordinateBox ar b ⊆ O := (closedCoordinateBox_upper_split_subset hai.le).trans hSub
  have hCloseL := image_closedCoordinateBox_subset_closure_image hStrictL hReg hSubL
  have hCloseR := image_closedCoordinateBox_subset_closure_image hStrictR hReg hSubR
  rcases isConnected_subset_one_relative_open (hConn a bl hStrictL hSubL) hIntoL
    hOpen₁ hOpen₂ hD₁ hD₂ hDisj with hL₁ | hL₂ <;>
    rcases isConnected_subset_one_relative_open (hConn ar b hStrictR hSubR) hIntoR
      hOpen₁ hOpen₂ hD₁ hD₂ hDisj with hR₁ | hR₂
  · obtain ⟨y, hyV, hy₂⟩ := mem_closure_iff.mp (hcl₂ hq.1) V hV hq.2
    exact (Set.disjoint_left.mp hDisj ((union_subset hL₁ hR₁) (hAll ⟨Or.inr hy₂, hyV⟩)) hy₂).elim
  · exact Or.inl ⟨hL₁, hR₂, hCloseL.trans (closure_mono hL₁), hCloseR.trans (closure_mono hR₂)⟩
  · exact Or.inr ⟨hL₂, hR₁, hCloseL.trans (closure_mono hL₂), hCloseR.trans (closure_mono hR₁)⟩
  · obtain ⟨y, hyV, hy₁⟩ := mem_closure_iff.mp (hcl₁ hq.1) V hV hq.2
    exact (Set.disjoint_left.mp hDisj hy₁ ((union_subset hL₂ hR₂) (hAll ⟨Or.inl hy₁, hyV⟩))).elim

/-- The two half-boxes match the two actual complementary regions, after possibly
exchanging the labels. -/
theorem normalCoordinateBox_regions
    {M V : Set (LocalAmbient n)} {q : LocalAmbient n} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    (hq : q ∈ M ∩ V) (hV : IsOpen V)
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1)) (hab : ∀ j, a j < b j)
    (hai : a i < 0) (hbi : 0 < b i) (hReg : Area.Regular O X)
    (hSub : closedCoordinateBox a b ⊆ O)
    (hChart : ∀ p ∈ O, ‖X p‖ = 1 ∧ (X p ∈ M ↔ p i = 0))
    (hCover : sphere 0 1 ∩ V ⊆ X '' openCoordinateBox a b) :
    ∃ left : Bool,
      X '' openCoordinateBox a (update b i 0) ⊆ Separation.region M c left ∧
      X '' openCoordinateBox (update a i 0) b ⊆ Separation.region M c (!left) ∧
      X '' closedCoordinateBox a (update b i 0) ⊆ closure (Separation.region M c left) ∧
      X '' closedCoordinateBox (update a i 0) b ⊆ closure (Separation.region M c (!left)) := by
  obtain ⟨U₁, hU₁, hD₁⟩ := hc.region_open hM false
  obtain ⟨U₂, hU₂, hD₂⟩ := hc.region_open hM true
  have hcl₁ : M ⊆ closure (Separation.region M c false) := by
    rw [hc.region_closure hM false]
    exact subset_union_right
  have hcl₂ : M ⊆ closure (Separation.region M c true) := by
    rw [hc.region_closure hM true]
    exact subset_union_right
  rcases normalCoordinateBox_opposite_regions hq hV hD₁ hD₂ hU₁ hU₂
    (Separation.region_disjoint M c) (Separation.region_union M c) hcl₁ hcl₂
    i hab hai hbi hReg hSub hChart hCover with hp | hp
  · exact ⟨false, hp⟩
  · exact ⟨true, hp⟩

end

end YauGap.Geometry
