module

public import YauGap.Separation.Collar
public import YauGap.Separation.Flat
public import YauGap.Separation.Connected

/-! # Two global sides of an embedded hypersurface in the round sphere -/

@[expose] public noncomputable section

open Set Filter Topology Metric Module

namespace YauGap.Separation

variable {n : ℕ} {M : Set (E (n+2))}

theorem wall_closed (hM : Hypersurface M) : IsClosed (wall M) :=
  hM.1.isClosed.preimage continuous_subtypeVal

theorem wall_image (hM : Hypersurface M) :
    Subtype.val '' wall M = M := by
  refine Subset.antisymm (image_preimage_subset _ _) ?_
  intro x hx
  have hr : x ∈ Round n := by simp [Round, hM.2.2.1 x hx]
  exact ⟨⟨x, hr⟩, hx, rfl⟩

theorem wall_connected (hM : Hypersurface M) : IsConnected (wall M) := by
  have he := wall_image hM
  have hc : IsConnected (Subtype.val '' wall M) := by rw [he]; exact hM.2.1
  exact ⟨image_nonempty.mp hc.nonempty, IsInducing.subtypeVal.isPreconnected_image.mp
    hc.isPreconnected⟩

theorem round_preconnected (n : ℕ) : IsPreconnected (univ : Set (Round n)) := by
  have hdim : 1 < Module.rank ℝ (E (n+2)) :=
    one_lt_rank_of_one_lt_finrank (by simp [E])
  have h := (isConnected_sphere hdim 0 (show 0 ≤ (1 : ℝ) by norm_num)).isPreconnected
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_val]
  exact h

theorem covering_charts (hM : Hypersurface M) (x : Round n) :
    ∃ C : SideChart (wall M), x ∈ C.base := by
  by_cases hx : x ∈ wall M
  · obtain ⟨e, hx', he⟩ := exists_flattening hM hx
    exact ⟨flatChart e he, hx'⟩
  · exact ⟨⟨(wall M)ᶜ, (wall_closed hM).isOpen_compl, fun _ => false, continuousOn_const,
      fun _ h₁ h₂ => (h₁ h₂).elim⟩, hx⟩

/-- The choice of local normal directions does not need to be consistent.
The section of the covering supplies coherent labels. -/
theorem exists_global_sides (hM : Hypersurface M) (hn : 0 < n) :
    ∃ c, GlobalSides (wall M) c := by
  choose a ha using covering_charts hM
  let Z := SideChart.sideCover (wall_closed hM) a ha
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  have honto : Function.Surjective Z.proj := fun y => ⟨⟨y, false⟩, rfl⟩
  obtain ⟨q, _⟩ := (wall_connected hM).nonempty
  obtain ⟨s, hs, he⟩ := sphere_has_section hn q hcov honto
  exact sides_of_section (wall_closed hM) a ha s hs he

def region (M : Set (E (n+2))) (c : Round n → Bool) (b : Bool) : Set (E (n+2)) :=
  Subtype.val '' side (wall M) c b

end YauGap.Separation
