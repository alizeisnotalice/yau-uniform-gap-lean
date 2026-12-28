module

public import YauGap.Geometry.ReillyChartNeighborhood

@[expose] public section

open Function Set

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

abbrev openCoordinateBox (a b : Fin n → ℝ) : Set (LocalModel n) :=
  WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (a j) (b j))

abbrev closedCoordinateBox (a b : Fin n → ℝ) : Set (LocalModel n) :=
  WithLp.toLp 2 '' Icc a b

theorem closure_openCoordinateBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    closure (openCoordinateBox a b) = closedCoordinateBox a b := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  change closure (e '' Set.pi univ (fun j => Ioo (a j) (b j))) = e '' Icc a b
  have hCl (S : Set (Fin n → ℝ)) : closure (e '' S) = e '' closure S :=
    e.toHomeomorph.isClosedEmbedding.closure_image_eq S
  rw [hCl, closure_pi_set]
  have he : Set.pi univ (fun j => closure (Ioo (a j) (b j))) = Icc a b := by
    simp_rw [closure_Ioo (ne_of_lt (hab _))]
    ext p
    simp only [Set.mem_pi, mem_univ, true_implies, mem_Icc, Pi.le_def, forall_and]
  rw [he]

theorem isConnected_openCoordinateBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsConnected (openCoordinateBox a b) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have h : IsConnected (Set.pi univ (fun j => Ioo (a j) (b j))) :=
    isConnected_univ_pi.mpr fun j => ⟨nonempty_Ioo.mpr (hab j), isPreconnected_Ioo⟩
  exact h.image e e.continuous.continuousOn

theorem openCoordinateBox_subset_closed (a b : Fin n → ℝ) :
    openCoordinateBox a b ⊆ closedCoordinateBox a b := by
  apply image_mono
  intro z hz
  exact ⟨fun i => ((mem_pi.mp hz i (mem_univ _)).1).le,
    fun i => ((mem_pi.mp hz i (mem_univ _)).2).le⟩

theorem closedCoordinateBox_mono {a a' b b' : Fin n → ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    closedCoordinateBox a b ⊆ closedCoordinateBox a' b' := by
  apply image_mono
  intro z hz
  exact ⟨le_trans ha hz.1, le_trans hz.2 hb⟩

theorem closedCoordinateBox_lower_split_subset {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {c : ℝ} (hc : c ≤ b i) : closedCoordinateBox a (update b i c) ⊆ closedCoordinateBox a b := by
  apply closedCoordinateBox_mono le_rfl
  intro j
  by_cases h : j = i
  · subst j
    simpa [update_self] using hc
  · rw [update_of_ne h]

theorem closedCoordinateBox_upper_split_subset {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {c : ℝ} (hc : a i ≤ c) : closedCoordinateBox (update a i c) b ⊆ closedCoordinateBox a b := by
  apply closedCoordinateBox_mono _ le_rfl
  intro j
  by_cases h : j = i
  · subst j
    simpa [update_self] using hc
  · rw [update_of_ne h]

theorem update_upper_le_self {b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ} (hc : c ≤ b i) :
    update b i c ≤ b := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [update_self] using hc
  · rw [update_of_ne h]

theorem self_le_update_lower {a : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ} (hc : a i ≤ c) :
    a ≤ update a i c := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [update_self] using hc
  · rw [update_of_ne h]

theorem chartCoordinateFace_mono (X : LocalModel (n + 1) → LocalModel m)
    {a a' b b' : Fin (n + 1) → ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    (i : Fin (n + 1)) (c : ℝ) :
    chartCoordinateFace X a b i c ⊆ chartCoordinateFace X a' b' i c := by
  apply image_mono
  apply image_mono
  intro z hz
  exact ⟨fun j => (ha (i.succAbove j)).trans (hz.1 j),
    fun j => (hz.2 j).trans (hb (i.succAbove j))⟩

theorem chartCoordinateFace_lower_split_at_cut (X : LocalModel (n + 1) → LocalModel m)
    (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) :
    chartCoordinateFace X a (update b i c) i c = chartCoordinateFace X a b i c := by
  unfold chartCoordinateFace
  have h : update b i c ∘ i.succAbove = b ∘ i.succAbove :=
    funext fun j => update_of_ne (Fin.succAbove_ne i j) _ _
  rw [h]

theorem chartCoordinateFace_upper_split_at_cut (X : LocalModel (n + 1) → LocalModel m)
    (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) :
    chartCoordinateFace X (update a i c) b i c = chartCoordinateFace X a b i c := by
  unfold chartCoordinateFace
  have h : update a i c ∘ i.succAbove = a ∘ i.succAbove :=
    funext fun j => update_of_ne (Fin.succAbove_ne i j) _ _
  rw [h]

/-- The open lower half-box consists exactly of the points below the cut in the open box. -/
theorem openCoordinateBox_lower_split {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {c : ℝ} (hc : c ≤ b i) :
    openCoordinateBox a (update b i c) = openCoordinateBox a b ∩ {p | p i < c} := by
  ext p
  obtain ⟨z, rfl⟩ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.surjective p
  change WithLp.toLp 2 z ∈ WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (a j) (update b i c j)) ↔
    WithLp.toLp 2 z ∈ WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (a j) (b j)) ∧ z i < c
  have hMem (K : Set (Fin (n + 1) → ℝ)) : WithLp.toLp 2 z ∈ WithLp.toLp 2 '' K ↔ z ∈ K := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact (WithLp.toLp_injective 2 he) ▸ hy
    · exact mem_image_of_mem _
  simp only [hMem]
  constructor
  · intro h
    have hi := mem_pi.mp h i (mem_univ _)
    simp only [update_self, mem_Ioo] at hi
    refine ⟨?_, hi.2⟩
    apply Set.mem_pi.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      exact ⟨hi.1, hi.2.trans_le hc⟩
    · simpa only [update_of_ne hji] using mem_pi.mp h j hj
  · rintro ⟨h, hi⟩
    apply Set.mem_pi.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      have hzi : z i ∈ Ioo (a i) (b i) := mem_pi.mp h i hj
      simpa only [update_self] using (show z i ∈ Ioo (a i) c from ⟨hzi.1, hi⟩)
    · simpa only [update_of_ne hji] using mem_pi.mp h j hj

/-- The open upper half-box consists exactly of the points above the cut in the open box. -/
theorem openCoordinateBox_upper_split {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {c : ℝ} (hc : a i ≤ c) :
    openCoordinateBox (update a i c) b = openCoordinateBox a b ∩ {p | c < p i} := by
  ext p
  obtain ⟨z, rfl⟩ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.surjective p
  change WithLp.toLp 2 z ∈ WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (update a i c j) (b j)) ↔
    WithLp.toLp 2 z ∈ WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (a j) (b j)) ∧ c < z i
  have hMem (K : Set (Fin (n + 1) → ℝ)) : WithLp.toLp 2 z ∈ WithLp.toLp 2 '' K ↔ z ∈ K := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact (WithLp.toLp_injective 2 he) ▸ hy
    · exact mem_image_of_mem _
  simp only [hMem]
  constructor
  · intro h
    have hi := mem_pi.mp h i (mem_univ _)
    simp only [update_self, mem_Ioo] at hi
    refine ⟨?_, hi.1⟩
    apply Set.mem_pi.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      exact ⟨hc.trans_lt hi.1, hi.2⟩
    · simpa only [update_of_ne hji] using mem_pi.mp h j hj
  · rintro ⟨h, hi⟩
    apply Set.mem_pi.mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      have hzi : z i ∈ Ioo (a i) (b i) := mem_pi.mp h i hj
      simpa only [update_self] using (show z i ∈ Ioo c (b i) from ⟨hi, hzi.2⟩)
    · simpa only [update_of_ne hji] using mem_pi.mp h j hj

theorem mem_chartCoordinateFace_of_coord_eq
    {X : LocalModel (n + 1) → LocalModel m} {a b : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} {c : ℝ} {p : LocalModel (n + 1)}
    (hp : p ∈ closedCoordinateBox a b) (hi : p i = c) :
    X p ∈ chartCoordinateFace X a b i c := by
  obtain ⟨z, hz, rfl⟩ := hp
  let y (j : Fin n) := z (i.succAbove j)
  have hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    ⟨fun j => hz.1 (i.succAbove j), fun j => hz.2 (i.succAbove j)⟩
  refine ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, ?_⟩
  apply congrArg X
  rw [coordinateFaceLift_eq_insertNth]
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simpa only [WithLp.ofLp_toLp, Fin.insertNth_apply_same] using hi.symm
  · simp only [Fin.insertNth_apply_succAbove, y]

theorem coordinateFaceLift_split_fst (i : Fin (n + 1)) (p : LocalModel (n + 1)) :
    coordinateFaceLift i (p i) (coordinateFaceSplit i p).1 = p := by
  apply (coordinateFaceSplit i).injective
  rw [coordinateFaceSplit_coordinateFaceLift, ← coordinateFaceSplit_apply_snd i p]

theorem coordinateFaceLift_split_fst_coord (i : Fin (n + 1)) (p : LocalModel (n + 1))
    (t : ℝ) (j : Fin (n + 1)) :
    coordinateFaceLift i t (coordinateFaceSplit i p).1 j = update (fun k => p k) i t j := by
  rw [coordinateFaceLift_eq_insertNth]
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp
  · simp [coordinateFaceSplit_apply_fst, Fin.succAbove_ne]

theorem coordinateFaceLift_mem_closedCoordinateBox {a b : Fin (n + 1) → ℝ}
    {p : LocalModel (n + 1)} {i : Fin (n + 1)} {c : ℝ}
    (hp : p ∈ closedCoordinateBox a b) (hc : a i ≤ c ∧ c ≤ b i) :
    coordinateFaceLift i c (coordinateFaceSplit i p).1 ∈ closedCoordinateBox a b := by
  apply mapsTo_coordinateFaceLift_box hc
  obtain ⟨z, hz, rfl⟩ := hp
  let y := fun j : Fin n => z (i.succAbove j)
  refine ⟨y, ⟨fun j => hz.1 (i.succAbove j), fun j => hz.2 (i.succAbove j)⟩, ?_⟩
  ext j
  rw [coordinateFaceSplit_apply_fst]

theorem mem_closedCoordinateBox_iff {a b : Fin (n + 1) → ℝ} {p : LocalModel (n + 1)} :
    p ∈ closedCoordinateBox a b ↔ ∀ j, a j ≤ p j ∧ p j ≤ b j := by
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    exact ⟨hz.1 j, hz.2 j⟩
  · intro h
    exact ⟨fun j => p j, ⟨fun j => (h j).1, fun j => (h j).2⟩, rfl⟩

theorem mem_closedCoordinateBox_lower_split {a b : Fin (n + 1) → ℝ} {p : LocalModel (n + 1)}
    {i : Fin (n + 1)} {c : ℝ} (hp : p ∈ closedCoordinateBox a b) (hi : p i ≤ c) :
    p ∈ closedCoordinateBox a (update b i c) := by
  apply mem_closedCoordinateBox_iff.mpr
  intro j
  have hj := mem_closedCoordinateBox_iff.mp hp j
  by_cases h : j = i
  · subst j; simpa only [update_self] using And.intro hj.1 hi
  · simpa only [update_of_ne h] using hj

theorem mem_closedCoordinateBox_upper_split {a b : Fin (n + 1) → ℝ} {p : LocalModel (n + 1)}
    {i : Fin (n + 1)} {c : ℝ} (hp : p ∈ closedCoordinateBox a b) (hi : c ≤ p i) :
    p ∈ closedCoordinateBox (update a i c) b := by
  apply mem_closedCoordinateBox_iff.mpr
  intro j
  have hj := mem_closedCoordinateBox_iff.mp hp j
  by_cases h : j = i
  · subst j; simpa only [update_self] using And.intro hi hj.2
  · simpa only [update_of_ne h] using hj

end

end YauGap.Geometry
