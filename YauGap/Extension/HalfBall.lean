module

public import YauGap.Geometry.ReillyFaceGeometry
public import YauGap.Regularity.Shift
public import YauGap.Regularity.Jet

/-! # Hemiballs in flattened coordinates and tangential shifts -/

@[expose] public noncomputable section

open Filter Set Metric Function
open scoped ContDiff Topology

namespace YauGap.Extension

open Regularity Geometry

variable {n : ℕ} {i : Fin (n+1)} {c : E (n+1)} {r : ℝ} {η : E (n+1) → ℝ}

def ray (b : Bool) : Set ℝ := if b then Ici 0 else Iic 0

def halfBall (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ) : Set (E (n+1)) :=
  closedBall c r ∩ (fun x => x i) ⁻¹' ray b

theorem coord_open (i : Fin (n+1)) : IsOpenMap (fun x : E (n+1) => x i) :=
  isOpenMap_snd.comp (coordinateFaceSplit i).toHomeomorph.isOpenMap

theorem coord_continuous (i : Fin (n+1)) : Continuous (fun x : E (n+1) => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem compact_halfBall (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ) :
    IsCompact (halfBall i b c r) := by
  have hc : IsClosed (ray b) := by
    cases b
    · exact isClosed_Iic
    · exact isClosed_Ici
  exact (isCompact_closedBall c r).inter_right (hc.preimage (coord_continuous i))

instance compactSpace_halfBall (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ) :
    CompactSpace (halfBall i b c r) := isCompact_iff_compactSpace.mp (compact_halfBall i b c r)

theorem halfBall_subset (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ) :
    halfBall i b c r ⊆ closedBall c r := inter_subset_left

theorem mem_interior_halfBall {x : E (n+1)} {b : Bool} :
    x ∈ interior (halfBall i b c r) ↔ x ∈ interior (closedBall c r) ∧ x i ∈ interior (ray b) := by
  rw [halfBall, interior_inter,
    ← (coord_open i).preimage_interior_eq_interior_preimage (coord_continuous i)]
  rfl

theorem tangent_coordinate_zero (i : Fin (n+1)) (h : E n) :
    coordinateFaceLinear i h i = 0 := by
  simp [coordinateFaceLinear]

theorem normal_coordinate_shift (i : Fin (n+1)) (h : E n) (x : E (n+1)) :
    shift η (coordinateFaceLinear i h) x i = x i := by
  simp [shift, tangent_coordinate_zero]

theorem shifted_halfBall (i : Fin (n+1)) (b : Bool) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ interior (closedBall c r)) :
    ∀ᶠ h in 𝓝 (0 : E n), ∀ x ∈ interior (closedBall c r),
      shift η (coordinateFaceLinear i h) x ∈ interior (halfBall i b c r) ↔
        x ∈ interior (halfBall i b c r) := by
  have ha : Tendsto (coordinateFaceLinear i) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (coordinateFaceLinear i).continuous.tendsto 0
  filter_upwards [ha.eventually (eventually_shift_regular hη hc)] with h hr x hx
  have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
  rw [mem_interior_halfBall, mem_interior_halfBall, normal_coordinate_shift]
  exact and_congr (iff_of_true (hm hx) hx) Iff.rfl

end YauGap.Extension
