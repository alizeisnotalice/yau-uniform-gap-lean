module

public import YauGap.Spectral.BesselTraceMoving
public import YauGap.Spectral.BesselTraceSobolev

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal SchwartzMap Topology

namespace YauGap.Spectral

/-- The squared trace estimate extends to pointwise limits of measurable
representatives with convergent energy budgets, by Fatou's lemma. -/
theorem bessel_trace_limit_squared {S : Type*} [MeasurableSpace S] (η : Measure S)
    (f : ℕ → S → ℝ) (g : S → ℝ) (hf : ∀ i, Measurable (f i))
    (hPoint : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (e : ℕ → ℝ≥0∞) (e₀ C : ℝ≥0∞) (hC : C ≠ ∞) (he : Tendsto e atTop (𝓝 e₀))
    (hTrace : ∀ i, (∫⁻ x, ENNReal.ofReal (‖f i x‖^2) ∂η) ≤ C * e i) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖^2) ∂η) ≤ C * e₀ := by
  let q (i : ℕ) (x : S) := ENNReal.ofReal (‖f i x‖^2)
  have hQ (i : ℕ) : Measurable (q i) := ((hf i).norm.pow_const _).ennreal_ofReal
  have hQlim (x : S) : Filter.liminf (fun i => q i x) atTop = ENNReal.ofReal (‖g x‖^2) := by
    have h : Tendsto (fun i => q i x) atTop (𝓝 (ENNReal.ofReal (‖g x‖^2))) :=
      ENNReal.tendsto_ofReal ((hPoint x).norm.pow 2)
    exact h.liminf_eq
  have hE : Tendsto (fun i => C * e i) atTop (𝓝 (C * e₀)) :=
    ENNReal.Tendsto.const_mul he (Or.inr hC)
  calc
    _ = ∫⁻ x, Filter.liminf (fun i => q i x) atTop ∂η := by simp_rw [hQlim]
    _ ≤ Filter.liminf (fun i => ∫⁻ x, q i x ∂η) atTop := lintegral_liminf_le hQ
    _ ≤ Filter.liminf (fun i => C * e i) atTop := Filter.liminf_le_liminf (.of_forall hTrace)
    _ = _ := hE.liminf_eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The moving trace on the actual finite spherical graph atlas. The
input approximation data are pointwise limits of smooth coordinate
profiles with small first fractional Sobolev-energy budgets. -/
theorem bessel_trace_moving_from_atlas (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ E = (n+1)+1) {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ s : Finset (BesselTraceSphere E),
      (univ : Set (BesselTraceSphere E)) ⊆ (⋃ x ∈ s, ball x (1/4)) ∧
      ∀ (η ξ : ℕ → Measure (BesselTraceSphere E)),
        (∀ i, IsFiniteMeasure (η i)) → (∀ i, IsFiniteMeasure (ξ i)) →
        ∀ (M N : ℝ), 0 ≤ M → 0 ≤ N →
        (∀ i, η i univ ≤ ENNReal.ofReal M) → (∀ i, ξ i univ ≤ ENNReal.ofReal N) →
        (∀ i x, BesselTraceRadialDistribution (η i) (ξ i) n x) →
        ∀ (u : ℕ → BesselTraceSphere E → ℝ) (v : BesselTraceSphere E → ℝ),
          (∀ i, Measurable (u i)) → Measurable v →
          ∀ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) →
          (∀ i, ∃ (a : ℕ → BesselTraceSphere E → ℝ)
            (g : ℕ → ∀ j : s, 𝓢(((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E), ℂ)),
            (∀ k, Measurable (a k)) ∧
            (∀ x, Tendsto (fun k => a k x) atTop (𝓝 (u i x-v x))) ∧
            (∀ k (j : s) (z : BesselTraceDisk j.val),
              besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
                a k (besselTraceAtlasMap j.val z) = (g k j z).re) ∧
            Tendsto (fun k => ∑ j, besselTraceSchwartzEnergy β (g k j)) atTop (𝓝 (e i))) →
          MovingInMeasure η u v := by
  obtain ⟨s, T, hT, hs, hTrace⟩ := bessel_trace_sphere_from_schwartz (E := E) n hn hDim hβ₀ hβ₁
  refine ⟨s, hs, fun η ξ hηfin hξfin M N hM hN hη hξ D u v hu hv e he hApp => ?_⟩
  let : ∀ i, IsFiniteMeasure (η i) := hηfin
  let : ∀ i, IsFiniteMeasure (ξ i) := hξfin
  refine bessel_trace_moving_from_uniform η ξ n M N hM hN hη hξ D u v hu hv e he T hT
    (fun i μ K hK hBall => ?_)
  obtain ⟨a, g, ha, hPoint, hRep, hBudget⟩ := hApp i
  have hFinite : T * ENNReal.ofReal K ≠ ∞ := ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top
  have h := bessel_trace_limit_squared μ a (fun x => u i x-v x) ha hPoint
    (fun k => ∑ j, besselTraceSchwartzEnergy β (g k j)) (e i) (T * ENNReal.ofReal K) hFinite
    hBudget (fun k => hTrace μ K hK hBall (a k) (g k) (ha k) (hRep k))
  simpa only [Real.dist_eq, Real.norm_eq_abs] using h

end YauGap.Spectral
