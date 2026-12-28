module

public import YauGap.Area.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Compactly supported pullbacks of tests on a chart -/

@[expose] public noncomputable section

namespace YauGap.Green

open Filter Function Set
open scoped ContDiff Topology

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}

/-- Pull back a scalar test and set it to zero outside the parameter domain. -/
def pullTest (U : Set (E n)) (X : E n → E (n+2)) (g : E (n+2) → ℝ) : E n → ℝ :=
  U.indicator (g ∘ X)

theorem pullTest_eventually (h : Patch M U X) {u : E n} (hu : u ∈ U) (g : E (n+2) → ℝ) :
    pullTest U X g =ᶠ[𝓝 u] g ∘ X := by
  filter_upwards [h.1.mem_nhds hu] with x hx
  exact Set.indicator_of_mem hx _

theorem pullTest_compact (h : Patch M U X) (hc : IsCompact M)
    {g : E (n+2) → ℝ} (hs : M ∩ tsupport g ⊆ X '' U) :
    HasCompactSupport (pullTest U X g) ∧ tsupport (pullTest U X g) ⊆ U := by
  let K := M ∩ tsupport g
  let L := (U.domRestrict X) ⁻¹' K
  have hK : IsCompact K := hc.inter_right (isClosed_tsupport g)
  have hr : K ⊆ range (U.domRestrict X) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hs hx
    exact ⟨⟨u, hu⟩, rfl⟩
  have hL : IsCompact L := h.2.2.2.1.isInducing.isCompact_preimage' hK hr
  have hI : IsCompact (Subtype.val '' L) := hL.image continuous_subtypeVal
  have ht : tsupport (pullTest U X g) ⊆ Subtype.val '' L := by
    refine closure_minimal ?_ hI.isClosed
    intro u hu
    change U.indicator (g ∘ X) u ≠ 0 at hu
    have hU : u ∈ U := by
      by_contra hn
      exact hu (indicator_of_notMem hn _)
    rw [indicator_of_mem hU] at hu
    have hxm : X u ∈ M := Area.patch_image_subset h (Subset.refl U) (mem_image_of_mem X hU)
    have hxt : X u ∈ tsupport g := subset_tsupport g hu
    exact ⟨⟨u, hU⟩, ⟨hxm, hxt⟩, rfl⟩
  exact ⟨hI.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans (Subtype.coe_image_subset U L)⟩

theorem pullTest_smooth (h : Patch M U X) {g : E (n+2) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport (pullTest U X g) ⊆ U) : ContDiff ℝ ∞ (pullTest U X g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (pullTest U X g)
  · have hX := h.2.1.contDiffAt (h.1.mem_nhds (hs hx))
    exact (hg.contDiffAt.comp x hX).congr_of_eventuallyEq (pullTest_eventually h (hs hx) g)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

end YauGap.Green
