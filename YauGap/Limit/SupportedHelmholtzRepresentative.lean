module

public import YauGap.Limit.SupportedHelmholtzInterior
public import YauGap.Limit.SupportedHelmholtzSmooth
public import YauGap.Extension.Representative
public import YauGap.Extension.BoundaryRepresentative
public import YauGap.Seeley.Local

/-! # From a one-sided smooth Sobolev representative to the actual trace problem -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff

namespace YauGap.Limit

open Harmonic Geometry Regularity Separation Extension

variable {n : ℕ} {M O : Set (E ((n+1)+2))} {U : Set (E (n+1))}
    {X : E (n+1) → E ((n+1)+2)} {f : E ((n+1)+2) → ℝ} {hM : Hypersurface M}
    {i : Fin (n+1)} {b : Bool} {c : E (n+1)} {r ρ : ℝ}

theorem WeakHelmholtzDirichlet.jet_scalar {lam:ℝ} (w : WeakHelmholtzDirichlet lam hM O f) (hX : Patch M U X)
    (hU : closedBall c r ⊆ U) {p : JetSpace (halfBall i b c r)}
    (hp : Tendsto (fun j => jetL2 (halfBall i b c r) (w.seq j ∘ X)) atTop (𝓝 p)) :
    (fun y => w.u (X y)) =ᵐ[volume.restrict (halfBall i b c r)] fun y => valueSlot (jetRep p y) := by
  apply (ae_restrict_iff_subtype (compact_halfBall i b c r).measurableSet).mpr
  have he := jet_value_ae_of_surfaceL2_tendsto hM hX ((halfBall_subset i b c r).trans hU)
    w.seq w.smooth hp w.values
  filter_upwards [he] with y hy
  rw [jetRep_coe]
  exact hy.symm

theorem WeakHelmholtzDirichlet.boundary_representative {lam:ℝ} (w : WeakHelmholtzDirichlet lam hM O f) (hX : Patch M U X)
    (hr : 0 < r) (hU : closedBall c r ⊆ U)
    (hs : ∀ y ∈ U, X y ∈ O ↔ y i ∈ interior (ray b))
    {p : JetSpace (halfBall i b c r)}
    (hp : Tendsto (fun j => jetL2 (halfBall i b c r) (w.seq j ∘ X)) atTop (𝓝 p))
    (hρ : 0 < ρ) {g : E (n+1) → ℝ} (hg : ContDiffOn ℝ ∞ g (halfBall i b c ρ))
    (he : (fun y => valueSlot (jetRep p y)) =ᵐ[volume.restrict (interior (halfBall i b c ρ))] g) :
    LocalRepresentative w.u O (X c) := by
  obtain ⟨G,hG,hge⟩ := Seeley.halfBall_extension hρ hg
  let V := ball c (min r (ρ/4))
  have hvr : V ⊆ closedBall c r :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hsv : V ∩ X ⁻¹' O ⊆ halfBall i b c (ρ/4) := by
    intro y hy
    exact ⟨ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hy.1),
      show y i ∈ ray b from interior_subset ((hs y (hU (hvr hy.1))).mp hy.2)⟩
  have hvi : V ∩ X ⁻¹' O ⊆ interior (halfBall i b c ρ) := by
    intro y hy
    rw [mem_interior_halfBall]
    exact ⟨interior_maximal ball_subset_closedBall isOpen_ball
      (closedBall_subset_ball (show ρ/4 < ρ by linarith) (hsv hy).1),
      (hs y (hU (hvr hy.1))).mp hy.2⟩
  have hvk : V ∩ X ⁻¹' O ⊆ halfBall i b c r := fun _ hy => ⟨hvr hy.1, (hsv hy).2⟩
  have ho : IsOpen (V ∩ X ⁻¹' O) := (hX.2.1.continuousOn.mono (hvr.trans hU)).isOpen_inter_preimage
    isOpen_ball w.isOpen
  apply ambient_on_side hM hX w.isOpen (V := V) isOpen_ball (hvr.trans hU)
    (mem_ball_self (lt_min hr (by positivity))) hG
  filter_upwards [(w.jet_scalar hX hU hp).filter_mono (ae_mono (Measure.restrict_mono_set _ hvk)),
    he.filter_mono (ae_mono (Measure.restrict_mono_set _ hvi)),
    ae_restrict_mem (μ := volume) ho.measurableSet] with y hy hz hm
  exact (hy.trans hz).trans (hge (hsv hm)).symm

end YauGap.Limit
