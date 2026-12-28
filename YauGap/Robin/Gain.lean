module

public import YauGap.Robin.Motion
public import YauGap.Extension.Gluing

/-! # Interior regularity of the Robin trace along the true hypersurface -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Topology Metric
open scoped ContDiff

namespace YauGap.Robin

open Regularity Harmonic Geometry Extension Resolvent

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M : Set (E (n+2))} {K U : Set (E (n+1))} {X : E (n+1) → E ((n+1)+2)}
    {j : Fin (n+1)} {D : Set (E n)} {η : E (n+1) → ℝ}
    {hM : Hypersurface M} {u : ScalarL2 M}
    {s : ℝ} {b : E (n+2) → ℝ}

theorem Data.local_smooth (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1)) (hb : ContDiff ℝ ∞ b) (hs : 0 < s)
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    {y : E n} (hy : coordinateFaceLinear j y ∈ U) :
    LocalRepresentative u univ (wallChart i X j y) := by
  let A := coordinateFaceLinear j
  let c := A y
  obtain ⟨r,hr,hk,hB⟩ := exists_coercive_ball hX (Nat.succ_pos n) hy 0
  let η : ContDiffBump c :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let K := closedBall c r
  let D := A ⁻¹' K
  let W := A ⁻¹' ball c η.rIn
  have hD : IsCompact D := (face_closedEmbedding j).isCompact_preimage (isCompact_closedBall c r)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have ht : tsupport η ⊆ interior K := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_ball (show η.rOut < r by change r/2 < r; linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have hW : W ⊆ D := preimage_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by change r/4 ≤ r; linarith)))
  have hU := ht.trans (interior_subset.trans hk)
  obtain ⟨p,hp⟩ := w.exists_shift_limits hi hX hplane hk (D := D) rfl η.contDiff η.hasCompactSupport hU
  have hsm := w.smooth_motion hi hb hs hX hplane hk rfl η.contDiff η.hasCompactSupport ht hB hp
  have hT := (trace K D).contDiff.contDiffAt.comp 0 hsm
  have he := shift_data hX hplane η.contDiff η.hasCompactSupport hU
  have htrans : ∀ᶠ h in 𝓝 (0 : E n), ∀ᵐ x : D ∂jetMeasure D,
      x.val ∈ W → (trace K D (p h)) x = u (wallChart i X j (x.val + h)) := by
    filter_upwards [hp,he] with h hlim hh
    filter_upwards [w.local_trace hi hh.1 hh.2 hk rfl hlim] with x hx hw
    change (p h).snd x = _
    rw [hx, shift_wall, comp_apply, shift, comp_apply,
      η.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
  obtain ⟨V,ho,hyV,hV,f,hf,hrep⟩ :=
    exists_local_smooth_ae_of_contDiffAt_translationFamily
      (u := fun z => u (wallChart i X j z)) hD (show IsOpen W from isOpen_ball.preimage A.continuous)
      hW (show y ∈ W from mem_ball_self η.rIn_pos) hT htrans
  refine ambient_on_side hM (patch_wallChart hi hM hX hplane) isOpen_univ ho
    (hV.trans (hW.trans (preimage_mono hk))) hyV hf ?_
  simpa only [preimage_univ, inter_univ] using hrep

theorem Data.smooth_trace (w : Data hM s b u) (hn : 0 < n) (hb : ContDiff ℝ ∞ b) (hs : 0 < s) :
    ∃ a : E (n+2) → ℝ, ∃ ha : ContDiff ℝ ∞ a, surfaceL2 hM a ha.continuous = u := by
  obtain ⟨i,hi⟩ := exists_equator_isometry n
  obtain ⟨c,hc⟩ := Separation.exists_global_sides hM hn
  obtain ⟨O,_,hO⟩ := region_rel_open hc hM false
  have hlocal (q) (hq : q ∈ M) : LocalRepresentative u univ q := by
    obtain ⟨U,X,z,hz,_,hX,hzq,hzj,_,hm⟩ := exists_region_patch hi hM hc hO hq (Fin.last n)
    let y := (coordinateFaceSplit (Fin.last n) z).1
    have hy : coordinateFaceLinear (Fin.last n) y ∈ U := by
      rw [show coordinateFaceLinear (Fin.last n) y = z from face_preimage hzj]
      exact hz
    have he : wallChart i X (Fin.last n) y = q := by
      apply i.injective
      rw [wallChart_lift hm hy, show coordinateFaceLinear (Fin.last n) y = z from face_preimage hzj,
        hzq]
    rw [← he]
    exact w.local_smooth hi hb hs hX hm hy
  obtain ⟨a,ha,he⟩ := glue_on_side hM isOpen_univ hlocal
  rw [Measure.restrict_univ] at he
  exact ⟨a,ha,Lp.ext ((surfaceL2_ae hM a ha.continuous).trans he.symm)⟩

end YauGap.Robin
