module

public import YauGap.Limit.SupportedHelmholtzBoundary
public import YauGap.Regularity.ShiftJet
public import YauGap.Regularity.AffineFamily
public import YauGap.Regularity.SmallerDomain

/-! # Tangential regularity by moving a domain within itself -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Limit.WeakHelmholtzDirichlet

open Regularity YauGap.Extension

variable {n m : ℕ} {M O : Set (E (n+2))} {U K L : Set (E n)} {X : E n → E (n+2)}
  {f : E (n+2) → ℝ} {hM : Hypersurface M} {η : E n → ℝ}
   {lam:ℝ} (w : WeakHelmholtzDirichlet lam hM O f) [CompactSpace K]

theorem exists_jet_family (hX : Patch M U X) (hk : K ⊆ U) (A : E m →L[ℝ] E n)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∃ p : E m → JetSpace K, ∀ᶠ h in 𝓝 (0 : E m),
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η (A h)))) atTop (𝓝 (p h)) := by
  classical
  have hh (h : E m) : ∃ z : JetSpace K, Patch M U (X ∘ shift η (A h)) →
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η (A h)))) atTop (𝓝 z) := by
    by_cases h' : Patch M U (X ∘ shift η (A h))
    · obtain ⟨z, hz⟩ := w.exists_local_limit h' hk
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun H => (h' H).elim⟩
  choose p hp using hh
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [map_zero] using A.continuous.tendsto 0
  exact ⟨p, (hA.eventually (eventually_shift_patch hX hη hc hs)).mono fun h hr => hp h hr⟩

set_option maxHeartbeats 600000 in
/-- Only preservation of the interior part of the smaller domain is
needed. No derivative of the solution is assumed on its boundary. -/
theorem smooth_jet_family (hX : Patch M U X) (hk : K ⊆ L) (hl : L ⊆ U)
    (hD : ParamSide K L X O) (A : E m →L[ℝ] E n) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ interior L)
    (ha : ∀ᶠ h in 𝓝 (0 : E m), ∀ x ∈ interior L, shift η (A h) x ∈ interior K ↔ x ∈ interior K)
    (hB : IsCoercive (restrictedForm (variations K).subtypeL (helmholtz K X lam)))
    {p : E m → JetSpace K} (hp : ∀ᶠ h in 𝓝 (0 : E m),
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η (A h)))) atTop (𝓝 (p h))) :
    ContDiffAt ℝ ∞ p 0 := by
  have hU := hs.trans (interior_subset.trans hl)
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [map_zero] using A.continuous.tendsto 0
  have hloc : ∀ᶠ h in 𝓝 (0 : E m), Patch M U (X ∘ shift η (A h)) ∧
      ParamSide K L (X ∘ shift η (A h)) O := by
    filter_upwards [ha, hA.eventually (eventually_shift_regular hη hc),
      hA.eventually (eventually_shift_patch hX hη hc hU)] with h hpres hr hy
    have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
    exact ⟨hy, hD.shifted hm hpres⟩
  have hzero := hp.self_of_nhds
  rw [map_zero, shift_zero, comp_id] at hzero
  let F (h : E m) := p 0 - jetL2 K (f ∘ X) + jetL2 K (f ∘ (X ∘ shift η (A h)))
  have hF : ContDiffAt ℝ ∞ F 0 := by
    have h := smooth_shift_jet hX (hk.trans hl) w.lift_smooth hη hc hU
    have h' : ContDiffAt ℝ ∞ (fun t => jetL2 K (f ∘ (X ∘ shift η t))) (A 0) := by
      rw [map_zero]; exact h
    exact contDiffAt_const.add (h'.comp (0 : E m) A.contDiff.contDiffAt)
  have hT : ContDiffAt ℝ ∞ (fun t => helmholtz K (X ∘ shift η t) lam) (A 0) := by
    rw [map_zero]
    exact smooth_shift_helmholtz hX (hk.trans hl) lam hη hc hU
  refine smooth_affine_family (variations K).subtypeL F p hF
    (hT.comp (0 : E m) A.contDiff.contDiffAt) ?_ ?_ ?_
  · simpa only [Function.comp_apply, map_zero, shift_zero, comp_id] using hB
  · filter_upwards [hloc, hp] with h hy hlim
    exact w.shifted_affine hX hy.1 hk hl hD hy.2 hs hzero hlim
  · filter_upwards [hloc, hp] with h hy hlim
    exact w.localized hy.1 (hk.trans hl) (hy.2.image_subset hk) hlim

end YauGap.Limit.WeakHelmholtzDirichlet
