module

public import YauGap.Regularity.PullbackLimit
public import YauGap.Regularity.ChartTest

/-! # Localization of a weak eigenfunction in every parametrization -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Function Set
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {a : ℝ} {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n+2)) 2 (surfaceMeasure M)}
    {hM : Hypersurface M}

/-- The graph approximation and its weak spectral identity. -/
structure WeakSolution (hM : Hypersurface M) (a : ℝ)
    (u : Lp ℝ 2 (surfaceMeasure M)) (v : Lp (E (n+2)) 2 (surfaceMeasure M)) where
  seq : ℕ → E (n+2) → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (seq j)
  values : Tendsto (fun j => surfaceL2 hM (seq j) (smooth j).continuous) atTop (𝓝 u)
  grads : Tendsto (fun j => surfaceGradientL2 hM (seq j) ((smooth j).of_le (by simp))) atTop (𝓝 v)
  weak (g : E (n+2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    ⟪v, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ = a * ⟪u, surfaceL2 hM g hg.continuous⟫_ℝ

namespace WeakSolution

variable (w : WeakSolution hM a u v)

theorem pairing_tendsto_zero {g : E (n+2) → ℝ} (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun j => dirichletForm M (w.seq j) g - a * surfaceInner M (w.seq j) g)
      atTop (𝓝 0) := by
  have hd := w.grads.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceGradientL2 hM g (hg.of_le (by simp))))
  have hb := w.values.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := surfaceL2 hM g hg.continuous))
  have hh := hd.sub (hb.const_mul a)
  rw [w.weak g hg, sub_self] at hh
  exact hh.congr' (Eventually.of_forall fun j => by
    simp only [inner_surfaceGradientL2, inner_surfaceL2])

variable [CompactSpace K]

theorem localized (h : Patch M U X) (hk : K ⊆ U) {p : JetSpace K}
    (hp : Tendsto (fun j => jetL2 K (w.seq j ∘ X)) atTop (𝓝 p)) :
    ∀ z : variations K, helmholtz K X a p z.val = 0 := by
  apply weak_on_variations
  intro φ hφ hφK
  obtain ⟨g, hg, he, hs⟩ := exists_chart_test hM h
    (isCompact_iff_compactSpace.mpr inferInstance) hk φ hφ hφK
  have ht := ((helmholtz K X a).flip (jetL2 K φ)).continuous.continuousAt.tendsto.comp hp
  exact tendsto_nhds_unique ht ((w.pairing_tendsto_zero hg).congr'
    (Eventually.of_forall fun j => (helmholtz_pullback_test hM h hk a (w.smooth j) hg he hs).symm))

end WeakSolution

end YauGap.Regularity
