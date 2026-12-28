module

public import YauGap.Extension.BoundaryRepresentative
public import YauGap.Harmonic.BoundarySobolev

/-! # Estimates of every order on actual one-sided charts -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Metric
open scoped ContDiff Topology Distributions

namespace YauGap.Extension

open Harmonic Geometry Regularity Separation

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M O : Set (E (n+2))} {c : Round n → Bool} {q : E (n+2)} {b : Bool}
    {hE : Hypersurface (equator (n+1))} {f : E (n+2) → ℝ}

theorem region_lift (hi : i '' unitSphere n = equator (n+1))
    (hE : Hypersurface (equator (n+1))) (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (b : Bool) (hf : ContDiff ℝ ∞ f) :
    ∃ O, IsOpen O ∧ region M c b = unitSphere n ∩ O ∧
      ∃ w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f),
      Tendsto (fun j => sideJetL2 (region M c b) (w.seq j ∘ i)
        ((w.smooth j).comp i.toContinuousLinearMap.contDiff)) atTop
        (𝓝 (harmonicSideJet (region M c b) f hf)) := by
  obtain ⟨O,ho,he⟩ := region_rel_open hc hM b
  have hC := region_coercive hc hM b
  have htrace := harmonicSideJet_same_trace (D := region M c b) f hf
  have hsub : M ⊆ unitSphere n := fun _ hx => hM.2.2.1 _ hx
  exact ⟨O,ho,he,dirichlet_equator_lift (M := M) hi hE he ho hf
    ⟨htrace, exists_smooth_approximants_of_same_trace hsub
      (region_boundary_disjoint M c b) f hf htrace, fun _ hg hs => harmonicSideJet_weak hC f hf hg hs,
      fun _ hq => harmonicSideJet_minimal hC f hf hq⟩⟩

theorem WeakDirichlet.all_orders_at_wall
    (w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f))
    (hi : i '' unitSphere n = equator (n+1)) (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) (hD : region M c b = unitSphere n ∩ O) (hq : q ∈ M)
    (j : Fin (n+1)) :
    ∃ U : Set (E (n+1)), ∃ X : E (n+1) → E ((n+1)+2), ∃ z ∈ U, ∃ s : Bool, ∃ r : ℝ,
      0 < r ∧ closedBall z r ⊆ U ∧ Patch (equator (n+1)) U X ∧ X z = i q ∧ z j = 0 ∧
      (∀ y ∈ U, X y ∈ i.toContinuousLinearMap.adjoint ⁻¹' O ↔ y j ∈ interior (ray s)) ∧
      (∀ y ∈ U, X y ∈ i '' M ↔ y j = 0) ∧
      ∃ p : JetSpace (halfBall j s z r),
        Tendsto (fun k => jetL2 (halfBall j s z r) (w.seq k ∘ X)) atTop (𝓝 p) ∧
        ∀ k, NormalL2 volume (range (coordinateFaceLinear j)) (coordinateVector j) k
          (jetDistribution (W := boundarySobolevRegion j s z r) valueSlot p) := by
  obtain ⟨U,X,z,hz,s,r,hr,hU,hX,hq',hzj,hs,hm,p,hp,ht,hw⟩ :=
    w.motion_at_wall hi hM hc hD hq j
  refine ⟨U,X,z,hz,s,r,hr,hU,hX,hq',hzj,hs,hm,p 0,ht,
    normalL2_weakDirichlet_halfBall hX hr hU (s := fun k => w.seq k ∘ X) ?_ hp ht hw⟩
  intro k y hy
  exact ((w.smooth k).comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds (hU hy.1))

end YauGap.Extension
