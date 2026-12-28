module

public import YauGap.Extension.HalfBall
public import YauGap.Extension.Variation
public import YauGap.Extension.JetTranslation

/-! # Tangential smoothness of both slots of the Dirichlet jet -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology

namespace YauGap.Extension

open Regularity Geometry

variable {n : ℕ} {M O : Set (E ((n+1)+2))} {U : Set (E (n+1))}
    {X : E (n+1) → E ((n+1)+2)} {f : E ((n+1)+2) → ℝ} {hM : Hypersurface M}
    {i : Fin (n+1)} {b : Bool} {c : E (n+1)} {r : ℝ}

/-- Tangential differentiation is in the fixed Hilbert space on a half-ball.
At each small parameter the translation holds almost everywhere on the plateau. -/
def TangentialMotion (i : Fin (n+1)) (b : Bool) (c : E (n+1)) (r : ℝ)
    (p : E n → JetSpace (halfBall i b c r)) : Prop :=
  ContDiffAt ℝ ∞ p 0 ∧ ∀ᶠ h in 𝓝 (0 : E n),
    ∀ᵐ x : halfBall i b c r ∂jetMeasure (halfBall i b c r), x.val ∈ ball c (r/4) →
      p h x = jetRep (p 0) (x.val + coordinateFaceLinear i h)

namespace WeakDirichlet

variable (w : WeakDirichlet hM O f)

set_option maxHeartbeats 900000 in
theorem tangential_on_halfBall (hX : Patch M U X) (hr : 0 < r)
    (hu : closedBall c r ⊆ U)
    (hD : ParamSide (halfBall i b c r) (closedBall c r) X O)
    (hB : IsCoercive (restrictedForm (variations (closedBall c r)).subtypeL
      (helmholtz (closedBall c r) X 0))) :
    ∃ p : E n → JetSpace (halfBall i b c r), TangentialMotion i b c r p ∧
      Tendsto (fun j => jetL2 (halfBall i b c r) (w.seq j ∘ X)) atTop (𝓝 (p 0)) ∧
      ∀ z : variations (halfBall i b c r), helmholtz (halfBall i b c r) X 0 (p 0) z.val = 0 := by
  let η : ContDiffBump c :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hs : tsupport η ⊆ interior (closedBall c r) := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_ball (show η.rOut < r by change r/2 < r; linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have hsU := hs.trans (interior_subset.trans hu)
  have hk := halfBall_subset i b c r
  obtain ⟨p, hp⟩ := w.exists_jet_family hX (hk.trans hu) (coordinateFaceLinear i)
    η.contDiff η.hasCompactSupport hsU
  have hp0 := hp.self_of_nhds
  rw [map_zero, shift_zero, comp_id] at hp0
  refine ⟨p, ⟨?_, ?_⟩, hp0, w.localized hX (hk.trans hu) (hD.image_subset hk) hp0⟩
  · exact w.smooth_jet_family hX hk hu hD (coordinateFaceLinear i) η.contDiff
      η.hasCompactSupport hs (shifted_halfBall i b η.contDiff η.hasCompactSupport hs)
      (coercive_smaller hX hk hu hB) hp
  · have ha : Tendsto (coordinateFaceLinear i) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (coordinateFaceLinear i).continuous.tendsto 0
    filter_upwards [hp, ha.eventually (eventually_shift_regular η.contDiff η.hasCompactSupport),
      ha.eventually (eventually_shift_patch hX η.contDiff η.hasCompactSupport hsU)] with h ht hj hy
    apply jet_motion_eq (s := fun j => w.seq j ∘ X) (η := η) _ _ hp0 ht isOpen_ball
      (fun x hx => η.one_of_mem_closedBall (ball_subset_closedBall hx))
    · have hm := mapsTo_iff_image_subset.mpr
        (shift_image_eq (hs.trans interior_subset) hj.1.injective hj.2.1).subset
      intro x hx
      refine ⟨hm hx.1, ?_⟩
      change shift η (coordinateFaceLinear i h) x i ∈ ray b
      rw [normal_coordinate_shift]
      exact hx.2
    · exact fun j x hx => ((w.smooth j).comp_contDiffOn hX.2.1).contDiffAt
        (hX.1.mem_nhds (hu (hk hx)))
    · exact fun j x hx => ((w.smooth j).comp_contDiffOn hy.2.1).contDiffAt
        (hX.1.mem_nhds (hu (hk hx)))

end WeakDirichlet

end YauGap.Extension
