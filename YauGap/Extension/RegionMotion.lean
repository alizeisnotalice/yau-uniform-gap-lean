module

public import YauGap.Extension.RegionPatch
public import YauGap.Extension.Tangential
public import YauGap.Extension.EquatorWeak

/-! # Tangential regularity at every point of the geometric interface -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff

namespace YauGap.Extension

open Harmonic Geometry Separation Regularity

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
  {M O : Set (E (n+2))} {c : Round n → Bool} {q : E (n+2)} {b : Bool}
  {hE : Hypersurface (equator (n+1))} {f : E ((n+1)+2) → ℝ}

theorem WeakDirichlet.motion_at_wall (w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) f)
    (hi : i '' unitSphere n = equator (n+1)) (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) (hD : region M c b = unitSphere n ∩ O) (hq : q ∈ M)
    (j : Fin (n+1)) :
    ∃ U : Set (E (n+1)), ∃ X : E (n+1) → E ((n+1)+2), ∃ z ∈ U, ∃ side : Bool, ∃ r : ℝ,
      0 < r ∧ closedBall z r ⊆ U ∧ Patch (equator (n+1)) U X ∧ X z = i q ∧ z j = 0 ∧
      (∀ y ∈ U, X y ∈ i.toContinuousLinearMap.adjoint ⁻¹' O ↔ y j ∈ interior (ray side)) ∧
      (∀ y ∈ U, X y ∈ i '' M ↔ y j = 0) ∧
      ∃ p : E n → JetSpace (halfBall j side z r), TangentialMotion j side z r p ∧
        Tendsto (fun k => jetL2 (halfBall j side z r) (w.seq k ∘ X)) atTop (𝓝 (p 0)) ∧
        ∀ t : variations (halfBall j side z r), helmholtz (halfBall j side z r) X 0 (p 0) t.val = 0 := by
  obtain ⟨U,X,z,hz,side,hX,hxz,hzj,hs,hm⟩ := exists_region_patch hi hM hc hD hq j
  obtain ⟨r,hr,hu,hB⟩ := exists_coercive_ball hX (Nat.succ_pos n) hz 0
  refine ⟨U,X,z,hz,side,r,hr,hu,hX,hxz,hzj,hs,hm,w.tangential_on_halfBall hX hr hu ?_ hB⟩
  intro y hy
  rw [hs y (hu (interior_subset hy)), mem_interior_halfBall, and_iff_right hy]

end YauGap.Extension
