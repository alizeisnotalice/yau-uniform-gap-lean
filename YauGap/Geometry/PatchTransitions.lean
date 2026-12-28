module

public import YauGap.Definitions
public import YauGap.Geometry.RegularCharts

@[expose] public section

open scoped ContDiff Topology
open Filter Function Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The regular parametrizations defining a hypersurface have smooth transitions at overlaps. -/
theorem exists_smoothPatchTransition {M : Set (E (n + 2))} {U V : Set (E n)}
    {X Y : E n → E (n + 2)} {x y : E n}
    (hX : Patch M U X) (hY : Patch M V Y) (hx : x ∈ U) (hy : y ∈ V) (hxy : X x = Y y) :
    ∃ t : E n → E n, ContDiffAt ℝ ∞ t x ∧ t x = y ∧
      ∀ᶠ z in 𝓝 x, t z ∈ V ∧ Y (t z) = X z := by
  classical
  rcases hX with ⟨hU, hXs, _, _, UX, _, hXimg⟩
  rcases hY with ⟨hV, hYs, hYimm, hYemb, VY, hVY, hYimg⟩
  have hXat := hXs.contDiffAt (hU.mem_nhds hx)
  have hYat := hYs.contDiffAt (hV.mem_nhds hy)
  have hxyV : X x ∈ VY := by
    have hw : Y y ∈ Y '' V := ⟨y, hy, rfl⟩
    rw [hYimg] at hw
    rw [hxy]
    exact hw.2
  have huEv : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hvEv : ∀ᶠ z in 𝓝 x, X z ∈ VY :=
    hXat.continuousAt.eventually_mem (hVY.mem_nhds hxyV)
  have hnear : ∀ᶠ z in 𝓝 x, ∃ w : V, Y w = X z := by
    filter_upwards [huEv, hvEv] with z hz hzV
    have hzX : X z ∈ X '' U := ⟨z, hz, rfl⟩
    rw [hXimg] at hzX
    have hzY : X z ∈ Y '' V := by
      rw [hYimg]
      exact ⟨hzX.1, hzV⟩
    obtain ⟨w, hw, he⟩ := hzY
    exact ⟨⟨w, hw⟩, he⟩
  let s (z : E n) : V := if hz : ∃ w : V, Y w = X z then Classical.choose hz else ⟨y, hy⟩
  let t : E n → E n := Subtype.val ∘ s
  have hs : (V.domRestrict Y ∘ s) =ᶠ[𝓝 x] X := by
    filter_upwards [hnear] with z hz
    change Y (s z) = X z
    simpa only [s, dite_eq_left hz] using Classical.choose_spec hz
  have hsx : s x = ⟨y, hy⟩ := hYemb.injective (hs.self_of_nhds.trans hxy)
  have hst : Tendsto s (𝓝 x) (𝓝 (⟨y, hy⟩ : V)) := hYemb.tendsto_nhds_iff.mpr (by
    change Tendsto (V.domRestrict Y ∘ s) (𝓝 x) (𝓝 (Y y))
    rw [← hxy]
    exact hXat.continuousAt.tendsto.congr' hs.symm)
  have htt : Tendsto t (𝓝 x) (𝓝 y) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hst
  have htx : t x = y := congrArg Subtype.val hsx
  have hcomp : ContDiffAt ℝ ∞ (Y ∘ t) x := hXat.congr_of_eventuallyEq hs
  refine ⟨t, contDiffAt_of_regular_comp hYat (hYimm y hy) htt htx hcomp, htx, ?_⟩
  exact hs.mono fun z hsz => ⟨(s z).property, hsz⟩

end

end YauGap.Geometry
