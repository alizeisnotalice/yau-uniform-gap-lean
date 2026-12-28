module

public import YauGap.Extension.SupportedTest
public import YauGap.Regularity.PullbackLimit

/-! # Local Dirichlet tests against a global Sobolev extension -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Regularity

variable {n : ℕ} {M O : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
  {f : E (n+2) → ℝ} {hM : Hypersurface M}

/-- A function on the whole ambient hypersurface. Its difference with the
given boundary lift is approximated by smooth functions supported in the open
side. Only test functions supported in that side occur in the equation. -/
structure WeakDirichlet (hM : Hypersurface M) (O : Set (E (n+2))) (f : E (n+2) → ℝ) where
  isOpen : IsOpen O
  lift_smooth : ContDiff ℝ ∞ f
  seq : ℕ → E (n+2) → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (seq j)
  support : ∀ j, tsupport (fun x => seq j x - f x) ∩ M ⊆ O
  u : Lp ℝ 2 (surfaceMeasure M)
  v : Lp (E (n+2)) 2 (surfaceMeasure M)
  values : Tendsto (fun j => surfaceL2 hM (seq j) (smooth j).continuous) atTop (𝓝 u)
  grads : Tendsto (fun j => surfaceGradientL2 hM (seq j) ((smooth j).of_le (by simp))) atTop (𝓝 v)
  weak (g : E (n+2) → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ O) :
    ⟪v, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ = 0

namespace WeakDirichlet

variable (w : WeakDirichlet hM O f) [CompactSpace K]

theorem localized (hX : Patch M U X) (hk : K ⊆ U) (himg : X '' interior K ⊆ O)
    {p : JetSpace K} (hp : Tendsto (fun j => jetL2 K (w.seq j ∘ X)) atTop (𝓝 p)) :
    ∀ z : variations K, helmholtz K X 0 p z.val = 0 := by
  apply weak_on_variations
  intro φ hφ hs
  obtain ⟨g, hg, hgO, he, hz⟩ := exists_supported_chart_test hM hX
    (isCompact_iff_compactSpace.mpr inferInstance) hk w.isOpen himg φ hφ hs
  have ht := ((helmholtz K X 0).flip (jetL2 K φ)).continuous.continuousAt.tendsto.comp hp
  have hd := w.grads.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceGradientL2 hM g (hg.of_le (by simp))))
  rw [w.weak g hg hgO] at hd
  apply tendsto_nhds_unique ht
  apply hd.congr
  intro j
  have hpair := helmholtz_pullback_test hM hX hk 0 (w.smooth j) hg he hz
  rw [zero_mul, sub_zero] at hpair
  exact (inner_surfaceGradientL2 hM ((w.smooth j).of_le (by simp)) (hg.of_le (by simp))).trans
    hpair.symm

theorem exists_local_limit (hX : Patch M U X) (hk : K ⊆ U) :
    ∃ p : JetSpace K, Tendsto (fun j => jetL2 K (w.seq j ∘ X)) atTop (𝓝 p) :=
  exists_pullback_limit hM hX hk w.seq w.smooth w.values w.grads

end WeakDirichlet

end YauGap.Extension
