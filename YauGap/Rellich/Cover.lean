module

public import YauGap.Definitions
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Finite covers with uniform multiplicity

The charts are fixed while the radius tends to zero. A maximal separated
subfamily of a finite net gives a bound on overlap independent of radius. -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open Metric Set

variable {X : Type*} [MetricSpace X] {K : Set X} {r : ℝ}

/-- A finite separated set whose open balls cover a compact set. -/
theorem exists_separated_cover (hc : IsCompact K) (hr : 0 < r) :
    ∃ s : Finset X, (↑s : Set X) ⊆ K ∧
      (∀ x ∈ K, ∃ y ∈ s, x ∈ ball y r) ∧
      (↑s : Set X).Pairwise (fun y z => r / 2 ≤ dist y z) := by
  classical
  have hr' := half_pos hr
  obtain ⟨A, hAK, hAf, hKA⟩ := hc.elim_finite_subcover_image
    (b := K) (c := fun x => ball x (r/2)) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hr'⟩)
  let R := fun y z : X => r / 2 ≤ dist y z
  let P := {S : Set X | S ⊆ A ∧ S.Pairwise R}
  have hPf : P.Finite := hAf.powerset.subset (fun _ h => h.1)
  obtain ⟨S, hS⟩ := hPf.exists_maximal ⟨∅, empty_subset _, pairwise_empty R⟩
  have hSA : S ⊆ A := hS.1.1
  have hSR : S.Pairwise R := hS.1.2
  have hSf := hAf.subset hSA
  have hnear (x : X) (hx : x ∈ A) : ∃ y ∈ S, dist x y < r / 2 := by
    by_contra! h
    have hxS : x ∉ S := fun hxS => by simpa using (hr'.trans_le (h x hxS))
    have hI : insert x S ∈ P := by
      refine ⟨insert_subset hx hSA, pairwise_insert.mpr ⟨hSR, ?_⟩⟩
      intro y hy _
      exact ⟨h y hy, by change r/2 ≤ dist y x; rw [dist_comm]; exact h y hy⟩
    exact hxS (hS.2 hI (subset_insert x S) (mem_insert_self x S))
  refine ⟨hSf.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hSA.trans hAK
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hKA hx)
    obtain ⟨z, hz, hyz⟩ := hnear y hy
    refine ⟨z, hSf.mem_toFinset.mpr hz, mem_ball.mpr ?_⟩
    exact (dist_triangle x y z).trans_lt (by linarith [mem_ball.mp hxy])
  · simpa only [Set.Finite.coe_toFinset] using hSR

variable {n : ℕ} {s : Finset (E n)}

/-- At any point the overlap count of the closed balls is at most five to the dimension. -/
theorem overlap_card_le (hr : 0 < r)
    (hsep : (↑s : Set (E n)).Pairwise (fun y z => r / 2 ≤ dist y z))
    (t : Finset (E n)) (ht : t ⊆ s) (x : E n) (hx : ∀ y ∈ t, x ∈ closedBall y r) :
    t.card ≤ 5 ^ n := by
  classical
  let a := (r/2)⁻¹
  let F := fun y : E n => a • (y - x)
  have ha : 0 < a := inv_pos.mpr (half_pos hr)
  have hinj : Function.Injective F := by
    intro y z h
    exact sub_left_injective (b := x) (smul_right_injective _ ha.ne' h)
  have hF (y : E n) : ‖F y‖ = a * dist y x := by
    rw [show F y = a • (y - x) by rfl, norm_smul, Real.norm_of_nonneg ha.le, dist_eq_norm]
  have hsmall : ∀ u ∈ t.image F, ‖u‖ ≤ 2 := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    rw [hF, show a = (r/2)⁻¹ by rfl, inv_mul_le_iff₀ (half_pos hr)]
    linarith [mem_closedBall'.mp (hx y hy)]
  have hbig : ∀ u ∈ t.image F, ∀ v ∈ t.image F, u ≠ v → 1 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hdist := hsep (ht hy) (ht hz) (ne_of_apply_ne F huv)
    rw [← dist_eq_norm]
    simp only [F, dist_smul₀, dist_sub_right, Real.norm_of_nonneg ha.le]
    rw [show a = (r/2)⁻¹ by rfl, le_inv_mul_iff₀ (half_pos hr), mul_one]
    exact hdist
  simpa only [Finset.card_image_of_injective t hinj, E, finrank_euclideanSpace_fin] using
    Besicovitch.card_le_of_separated (t.image F) hsmall hbig

end YauGap.Rellich
