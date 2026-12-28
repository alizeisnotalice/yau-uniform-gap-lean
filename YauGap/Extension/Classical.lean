module

public import YauGap.Extension.WallJet
public import YauGap.Harmonic.BoundarySmooth

/-! # Smooth representatives up to the separating hypersurface -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology

namespace YauGap.Extension

open Harmonic Geometry Regularity Separation

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool} {f : E (n+2) → ℝ}

theorem smooth_harmonicSideJet (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (hf : ContDiff ℝ ∞ f) (b : Bool) :
    ∃ F : E (n+2) → ℝ, ∃ _ : ContDiff ℝ ∞ F,
      ∀ᵐ q ∂sideMeasure (region M c b),
        valueSlot (harmonicSideJet (region M c b) f hf q) = F q := by
  obtain ⟨i,hi⟩ := exists_equator_isometry n
  have hE := hypersurface_equator (n+1) (Nat.succ_pos n)
  obtain ⟨O,ho,hD,w,hp⟩ := region_lift hi hE hM hc b hf
  suffices ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧ ∀ᵐ q ∂sideMeasure (region M c b),
      valueSlot (harmonicSideJet (region M c b) f hf q) = F q by
    obtain ⟨F,hF,he⟩ := this
    exact ⟨F,hF,he⟩
  apply smooth_side_of_boundary w hi hD ho hp
  intro q hq hn
  rw [hc.region_closure hM b] at hq
  have hqm : q ∈ M := Or.resolve_left hq hn
  obtain ⟨U,X,z,hz,s,r,hr,hU,hX,hq',hzj,hs,hm,p,hmot,ht,hw⟩ :=
    w.motion_at_wall hi hM hc hD hqm (Fin.last n)
  have hseq (k : ℕ) (y) (hy : y ∈ halfBall (Fin.last n) s z r) :
      ContDiffAt ℝ ∞ (w.seq k ∘ X) y :=
    ((w.smooth k).comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds (hU hy.1))
  obtain ⟨ρ,hρ,_,g,hg,he⟩ :=
    exists_smooth_ae_weakDirichlet_halfBall hX hzj hr hU hseq hmot ht hw
  rw [← hq']
  exact w.boundary_representative hX hr hU hs ht hρ hg he

end YauGap.Extension
