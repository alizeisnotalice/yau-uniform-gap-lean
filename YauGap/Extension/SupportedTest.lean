module

public import YauGap.Regularity.ChartTest
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Testing a weak Dirichlet equation on a subdomain of a hypersurface -/

@[expose] public noncomputable section

namespace YauGap.Extension

open Regularity Function Set
open scoped ContDiff

variable {n : ℕ} {M O : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}

/-- A smooth multiplier equal to one on a prescribed compact set. -/
theorem smooth_cutoff {m : ℕ} {S T : Set (E m)} (hc : IsCompact S)
    (ho : IsOpen T) (hs : S ⊆ T) :
    ∃ χ : E m → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ S, χ x = 1) ∧ tsupport χ ⊆ T := by
  obtain ⟨V, hv, hv', hsub, _⟩ := exists_open_between_and_isCompact_closure hc ho hs
  obtain ⟨χ, hχ, _, hsup, he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hv hc.isClosed hv'
  exact ⟨χ, hχ, fun x hx => (he x).mp hx, by rwa [tsupport, hsup]⟩

theorem exists_supported_chart_test (hM : Hypersurface M) (h : Patch M U X)
    (hc : IsCompact K) (hk : K ⊆ U) (ho : IsOpen O) (himg : X '' interior K ⊆ O)
    (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ interior K) :
    ∃ g : E (n+2) → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ O ∧ EqOn (g ∘ X) φ U ∧
      ∀ x ∈ M, x ∉ X '' K → g x = 0 ∧ surfaceGradient M g x = 0 := by
  obtain ⟨g, hg, he, hz⟩ := exists_chart_test hM h hc hk φ hφ hφK
  have ht := hφK.trans interior_subset
  have hs := (hc.of_isClosed_subset (isClosed_tsupport φ) ht).image_of_continuousOn
    (h.2.1.continuousOn.mono (ht.trans hk))
  obtain ⟨χ, hχ, hχ₁, hχO⟩ := smooth_cutoff hs ho ((image_mono hφK).trans himg)
  let p (x : E (n+2)) := χ x * g x
  have hp : ContDiff ℝ ∞ p := hχ.mul hg
  have heq : EqOn p g M := by
    intro x hx
    by_cases hne : g x = 0
    · simp [p, hne]
    have hxK : x ∈ X '' K := Classical.byContradiction fun hno => hne (hz x hx hno).1
    obtain ⟨z, hz, rfl⟩ := hxK
    have htz : z ∈ tsupport φ :=
      subset_tsupport φ (show φ z ≠ 0 by rw [← he (hk hz)]; exact hne)
    exact (congrArg (· * g (X z)) (hχ₁ (X z) ⟨z, htz, rfl⟩)).trans (one_mul _)
  have hgrad := surfaceGradient_congr hM.2.2.2.1 (hp.differentiable (by simp))
    (hg.differentiable (by simp)) heq
  refine ⟨p, hp, (tsupport_mul_subset_left (f := χ) (g := g)).trans hχO, ?_, ?_⟩
  · intro z hz
    exact (heq (Area.patch_image_subset h Subset.rfl ⟨z, hz, rfl⟩)).trans (he hz)
  · exact fun x hx hxK =>
      ⟨(heq hx).trans (hz x hx hxK).1, (hgrad hx).trans (hz x hx hxK).2⟩

end YauGap.Extension
