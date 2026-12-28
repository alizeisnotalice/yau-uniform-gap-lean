module

public import YauGap.Robin.Local
public import YauGap.Regularity.Orbit

/-! # Shift of both charts under an interface-preserving deformation -/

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

theorem shift_wall (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (X : E (n+1) → E ((n+1)+2))
    (η : E (n+1) → ℝ) (j : Fin (n+1)) (h : E n) :
    wallChart i (X ∘ shift η (coordinateFaceLinear j h)) j =
      wallChart i X j ∘ shift (η ∘ coordinateFaceLinear j) h := by
  funext x
  simp only [wallChart, comp_apply, shift, map_add, map_smul]

theorem face_cutoff (j : Fin (n+1)) (hc : HasCompactSupport η) :
    HasCompactSupport (η ∘ coordinateFaceLinear j) :=
  ((face_closedEmbedding j).isCompact_preimage hc).of_isClosed_subset (isClosed_tsupport _)
    (support_comp (coordinateFaceLinear j).continuous)

theorem shift_data (hX : Patch (equator (n+1)) U X)
    (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∀ᶠ h in 𝓝 (0 : E n), Patch (equator (n+1)) U (X ∘ shift η (coordinateFaceLinear j h)) ∧
      ∀ z ∈ U, (X ∘ shift η (coordinateFaceLinear j h)) z ∈ i '' M ↔ z j = 0 := by
  have ht : Tendsto (coordinateFaceLinear j) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (coordinateFaceLinear j).continuous.tendsto 0
  filter_upwards [ht.eventually (eventually_shift_regular hη hc),
    ht.eventually (eventually_shift_patch hX hη hc hs)] with h hr hp
  have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
  refine ⟨hp,fun z hz => ?_⟩
  rw [comp_apply,hplane _ (hm hz),normal_coordinate_shift]

variable [CompactSpace K] [CompactSpace D]

omit [CompactSpace K] in
theorem smooth_load {V : Set (E n)} {Y : E n → E (n+2)} {θ : E n → ℝ}
    (hY : Patch M V Y) (hD : D ⊆ V) (hb : ContDiff ℝ ∞ b)
    (hθ : ContDiff ℝ ∞ θ) (ht : HasCompactSupport θ) (hv : tsupport θ ⊆ V) :
    ContDiffAt ℝ ∞ (fun h => load K D (Y ∘ shift θ h) b) 0 := by
  have h₁ := smooth_wallMass hY hD hθ ht hv
  have h₂ := smooth_shift_jet hY hD hb hθ ht hv
  have h₃ := (jetValueL2 D).contDiff.contDiffAt.comp 0 h₂
  exact (h₁.clm_apply h₃).clm_comp contDiffAt_const

theorem Data.exists_shift_limits (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1))
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∃ p : E n → PairSpace K D, ∀ᶠ h in 𝓝 (0 : E n), Tendsto (fun k =>
      pairL2 K D (coordinateFaceLinear j) (w.localSeq i (X ∘ shift η (coordinateFaceLinear j h)) k))
        atTop (𝓝 (p h)) := by
  classical
  let T (h : E n) (v : PairSpace K D) := Tendsto (fun k =>
    pairL2 K D (coordinateFaceLinear j) (w.localSeq i (X ∘ shift η (coordinateFaceLinear j h)) k))
      atTop (𝓝 v)
  let p (h : E n) := if e : ∃ v, T h v then e.choose else 0
  refine ⟨p,?_⟩
  filter_upwards [shift_data hX hplane hη hc hs] with h he
  have hx : ∃ v, T h v := w.local_limit hi he.1 he.2 hK hD
  change T h (p h)
  simp only [p, dite_eq_left hx]
  exact hx.choose_spec

end YauGap.Robin
