module

public import YauGap.Robin.Shift
public import YauGap.Robin.Family

/-! # Tangential smooth dependence for the transmission problem -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Topology Metric
open scoped ContDiff

namespace YauGap.Robin

open Regularity Harmonic Geometry Extension Resolvent

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M : Set (E (n+2))} {K U : Set (E (n+1))} {X : E (n+1) → E ((n+1)+2)}
    {j : Fin (n+1)} {D : Set (E n)} {η : E (n+1) → ℝ}
    {hM : Hypersurface M} {u : ScalarL2 M}
    {s : ℝ} {b : E (n+2) → ℝ} [CompactSpace K] [CompactSpace D]

theorem Data.weak_variations (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1)) (hb : ContDiff ℝ ∞ b)
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K) {p : PairSpace K D}
    (hp : Tendsto (fun k => pairL2 K D (coordinateFaceLinear j) (w.localSeq i X k)) atTop (𝓝 p)) :
    ∀ v : pairVariations K D (coordinateFaceLinear j),
      form K D s X (wallChart i X j) p v.val = load K D (wallChart i X j) b v.val := by
  let F := form K D s X (wallChart i X j) p - load K D (wallChart i X j) b
  have h : testPairs K D (coordinateFaceLinear j) ≤ F.ker := by
    rintro _ ⟨φ,hφ,hk,rfl⟩
    exact sub_eq_zero.mpr (w.local_test hi hb hX hplane hK hD hp hφ hk)
  intro z
  exact sub_eq_zero.mp ((testPairs K D (coordinateFaceLinear j)).topologicalClosure_minimal
    h F.isClosed_ker z.property)

theorem Data.smooth_motion (w : Data hM s b u)
    (hi : i '' unitSphere n = equator (n+1)) (hb : ContDiff ℝ ∞ b) (hs : 0 < s)
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ht : tsupport η ⊆ interior K)
    (hB : IsCoercive (restrictedForm (variations K).subtypeL (helmholtz K X 0)))
    {p : E n → PairSpace K D} (hp : ∀ᶠ h in 𝓝 (0 : E n), Tendsto (fun k =>
      pairL2 K D (coordinateFaceLinear j) (w.localSeq i (X ∘ shift η (coordinateFaceLinear j h)) k))
        atTop (𝓝 (p h))) :
    ContDiffAt ℝ ∞ p 0 := by
  let A := coordinateFaceLinear j
  let V := A ⁻¹' U
  let Y := wallChart i X j
  let θ := η ∘ A
  have hY := patch_wallChart hi hM hX hplane
  have hU := ht.trans (interior_subset.trans hK)
  have hsub : D ⊆ V := by rw [hD]; exact preimage_mono hK
  have hθ : ContDiff ℝ ∞ θ := hη.comp A.contDiff
  have hθc := face_cutoff j hc
  have hθs : tsupport θ ⊆ V := (support_comp A.continuous).trans (preimage_mono hU)
  have hreg := shift_data hX hplane hη hc hU
  have hz := hp.self_of_nhds
  rw [map_zero, shift_zero, comp_id] at hz
  refine smooth_forcing (pairVariations K D A).subtypeL (p 0) p
    (smooth_form A s hX hY hK hsub hη hc hU hθ hθc hθs)
    (smooth_load (K := K) hY hsub hb hθ hθc hθs) ?_ ?_ ?_
  · simpa only [map_zero, shift_zero, comp_id] using form_coercive A hs hY hsub hB
  · filter_upwards [hp, hreg] with h hlim hh
    have ha : MapsTo A D K := by rw [hD]; exact mapsTo_preimage _ _
    have h₀ (k : ℕ) := smooth_comp_chart hX hK (smooth_roundLift i (w.smooth k))
    have h₁ (k : ℕ) := smooth_comp_chart hh.1 hK (smooth_roundLift i (w.smooth k))
    refine Robin.affine_of_smooth_approximation A ha hz hlim h₀ h₁ ?_ ?_
    · exact fun k => shift_sub_smooth (f := w.localSeq i X k) (h := A h) ht (h₀ k) (h₁ k)
    · exact fun k => (shift_sub_support (η := η) (w.localSeq i X k) (A h)).trans ht
  · filter_upwards [hp,hreg] with h hlim hh
    have hw := w.weak_variations hi hb hh.1 hh.2 hK hD hlim
    rw [shift_wall] at hw
    exact hw

end YauGap.Robin
