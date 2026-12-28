module

public import YauGap.Extension.HalfBall
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Topology

/-! # The fixed hyperplane and reflected half-spaces -/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace YauGap.Seeley

open Extension

variable {n : ℕ} (i : Fin (n+1)) (b : Bool) {x : E (n+1)}

def side : Set (E (n+1)) := (fun x => x i) ⁻¹' ray b

theorem side_closed : IsClosed (side i b) := by
  apply IsClosed.preimage (coord_continuous i)
  cases b
  · exact isClosed_Iic
  · exact isClosed_Ici

theorem side_convex : Convex ℝ (side i b) := by
  have h : Convex ℝ (ray b) := by
    cases b
    · exact convex_Iic _
    · exact convex_Ici _
  exact h.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

theorem side_interior : interior (side i b) = (fun x : E (n+1) => x i) ⁻¹' interior (ray b) :=
  ((coord_open i).preimage_interior_eq_interior_preimage (coord_continuous i) _).symm

theorem side_uniqueDiffOn : UniqueDiffOn ℝ (side i b) := by
  apply uniqueDiffOn_convex (side_convex i b)
  rw [side_interior]
  cases b
  · exact ⟨EuclideanSpace.single i (-1 : ℝ), by simp [ray]⟩
  · exact ⟨EuclideanSpace.single i (1 : ℝ), by simp [ray]⟩

theorem side_closure : closure (interior (side i b)) = side i b := by
  rw [side_interior, ← (coord_open i).preimage_closure_eq_closure_preimage (coord_continuous i)]
  cases b <;> simp [side, ray]

theorem side_union : side i b ∪ side i (!b) = univ := by
  apply eq_univ_of_forall
  intro y
  cases b
  · exact le_total (y i) 0
  · exact le_total 0 (y i)

theorem side_inter (hs : x ∈ side i b) (ht : x ∈ side i (!b)) : x i = 0 := by
  cases b
  · exact le_antisymm hs ht
  · exact le_antisymm ht hs

def normal : E (n+1) →L[ℝ] E (n+1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))

def parallel : E (n+1) →L[ℝ] E (n+1) := ContinuousLinearMap.id ℝ _ - normal i

def reflect (a : ℝ) : E (n+1) →L[ℝ] E (n+1) := parallel i + a • normal i

theorem reflect_coord (a : ℝ) (y : E (n+1)) : reflect i a y i = a * y i := by
  simp [reflect, parallel, normal]

theorem reflect_fixed (a : ℝ) (hx : x i = 0) : reflect i a x = x := by
  simp [reflect, parallel, normal, hx]

theorem reflect_maps {a : ℝ} (ha : a < 0) :
    MapsTo (reflect i a) (side i (!b)) (side i b) := by
  intro y hy
  change reflect i a y i ∈ ray b
  rw [reflect_coord]
  cases b
  · exact mul_nonpos_of_nonpos_of_nonneg ha.le hy
  · exact mul_nonneg_of_nonpos_of_nonpos ha.le hy

theorem reflect_maps_interior {a : ℝ} (ha : a < 0) :
    MapsTo (reflect i a) (interior (side i (!b))) (interior (side i b)) := by
  rw [side_interior, side_interior]
  intro y hy
  change reflect i a y i ∈ interior (ray b)
  rw [reflect_coord]
  cases b <;> simp only [ray, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true, mem_preimage, interior_Iic, interior_Ici, mem_Ioi, mem_Iio] at hy ⊢
  · exact mul_neg_of_neg_of_pos ha hy
  · exact mul_pos_of_neg_of_neg ha hy

end YauGap.Seeley
