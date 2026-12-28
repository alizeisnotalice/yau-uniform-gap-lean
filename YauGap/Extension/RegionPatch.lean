module

public import YauGap.Extension.EquatorPatch
public import YauGap.Extension.HalfBall
public import YauGap.Extension.Sides
public import YauGap.Extension.Interior

/-! # The two true sides in a local normal chart -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff

namespace YauGap.Extension

open Harmonic Geometry Separation Regularity

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
  {M V O : Set (E (n+2))} {c : Round n → Bool} {q : E (n+2)} {b : Bool}

theorem ray_neg {t : ℝ} : t ∈ interior (ray false) ↔ t < 0 := by
  simp [ray]

theorem ray_pos {t : ℝ} : t ∈ interior (ray true) ↔ 0 < t := by
  simp [ray]

theorem region_by_sign {left : Bool} {t : ℝ} (hm : q ∈ M ↔ t = 0)
    (hl : t < 0 → q ∈ region M c left) (hr : 0 < t → q ∈ region M c (!left)) :
    (q ∈ region M c left ↔ t ∈ interior (ray false)) ∧
    (q ∈ region M c (!left) ↔ t ∈ interior (ray true)) := by
  have hd : Disjoint (region M c left) (region M c (!left)) := by
    cases left
    · exact region_disjoint M c
    · exact (region_disjoint M c).symm
  rw [ray_neg, ray_pos]
  refine ⟨⟨fun h => ?_, hl⟩, ⟨fun h => ?_, hr⟩⟩
  · exact lt_of_not_ge fun h' => h'.eq_or_lt.elim
      (fun he => (region_subset M c _ h).2 (hm.mpr he.symm))
      (fun hp => disjoint_left.mp hd h (hr hp))
  · exact lt_of_not_ge fun h' => h'.eq_or_lt.elim
      (fun he => (region_subset M c _ h).2 (hm.mpr he))
      (fun hp => disjoint_left.mp hd (hl hp) h)

/-- Flatten a chosen side at any wall point in the same equator used for the
weak solution. The side need not agree with a globally prescribed orientation. -/
theorem exists_region_patch (hi : i '' unitSphere n = equator (n+1)) (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) (hD : region M c b = unitSphere n ∩ O) (hq : q ∈ M)
    (j : Fin (n+1)) :
    ∃ U : Set (E (n+1)), ∃ X : E (n+1) → E ((n+1)+2), ∃ z ∈ U, ∃ side : Bool,
      Patch (equator (n+1)) U X ∧ X z = i q ∧ z j = 0 ∧
      (∀ p ∈ U, X p ∈ i.toContinuousLinearMap.adjoint ⁻¹' O ↔ p j ∈ interior (ray side)) ∧
      (∀ p ∈ U, X p ∈ i '' M ↔ p j = 0) := by
  obtain ⟨U,X,hX,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  obtain ⟨ν,Y,L,a,d,V,had,ha,hd,hv,hxv,hr,hb,hF,_,_,_,_,_,_,hcover⟩ :=
    exists_sphericalInterface_box hX hx hM.2.2.1 j (A := univ) univ_mem
  let F := euclideanSphericalNormalStrip X ν j
  have hp := lifted_box_patch hi hr hb (fun p h => (hF p h).1) hv hcover
  have hxS : X x ∈ sphere 0 1 := by
    simpa only [mem_sphere,dist_zero_right] using hM.2.2.1 _ hq
  obtain ⟨z,hz,hzx⟩ := hcover ⟨hxS,hxv⟩
  have hzo := hb (openCoordinateBox_subset_closed a d hz)
  obtain ⟨left, hl, hu, _, _⟩ := normalCoordinateBox_regions hM hc ⟨hq,hxv⟩ hv j
    had ha hd hr hb hF hcover
  rw [openCoordinateBox_lower_split hd.le] at hl
  rw [openCoordinateBox_upper_split ha.le] at hu
  have hpos : z j = 0 := (hF z hzo).2.mp (hzx.symm ▸ hq)
  refine ⟨openCoordinateBox a d ∩ F ⁻¹' V, i ∘ F, z, ⟨hz,show F z ∈ V from (show F z = X x from hzx).symm ▸ hxv⟩,
    if b = left then false else true, hp, congrArg i hzx, hpos, ?_, ?_⟩
  · rintro p ⟨hpb,_⟩
    have hpo := hb (openCoordinateBox_subset_closed a d hpb)
    have hsign := region_by_sign (c := c) (left := left) (hF p hpo).2
      (fun h => hl ⟨p,⟨hpb,h⟩,rfl⟩) (fun h => hu ⟨p,⟨hpb,h⟩,rfl⟩)
    have he : F p ∈ O ↔ F p ∈ region M c b := by
      rw [hD, mem_inter_iff]
      exact (and_iff_right (show F p ∈ unitSphere n from (hF p hpo).1)).symm
    change i.toContinuousLinearMap.adjoint (i (F p)) ∈ O ↔ _
    rw [adjoint_isometry_apply, he]
    split_ifs with h
    · rw [h]
      exact hsign.1
    · have h' : b = !left := by cases b <;> cases left <;> simp at h ⊢
      rw [h']
      exact hsign.2
  · intro p hp'
    change i (F p) ∈ i '' M ↔ _
    rw [i.injective.mem_set_image]
    exact (hF p (hb (openCoordinateBox_subset_closed a d hp'.1))).2

end YauGap.Extension
