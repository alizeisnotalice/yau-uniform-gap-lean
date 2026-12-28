module

public import YauGap.Spectral.BesselTraceLimit
public import YauGap.Spectral.BesselTraceSmoothAtlas

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinate interpolation with the actual Euclidean (L^2) norm
and order-one Bessel energy as endpoints. -/
theorem bessel_trace_schwartz_energy_interpolation (u : 𝓢(E, ℂ)) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    besselTraceSchwartzEnergy β u ≤
      (∫⁻ y, ENNReal.ofReal (‖u y‖^2))^(1-β) * (besselTraceSchwartzEnergy 1 u)^β := by
  let q (y : E) := ENNReal.ofReal (1 + ‖y‖^2)
  let f (y : E) := ENNReal.ofReal (‖𝓕 u y‖^2)
  have hq : AEMeasurable q (volume : Measure E) :=
    ((continuous_const.add (continuous_norm.pow (2 : ℕ))).measurable.ennreal_ofReal).aemeasurable
  have hf : AEMeasurable f (volume : Measure E) :=
    (((𝓕 u).continuous.norm.pow (2 : ℕ)).measurable.ennreal_ofReal).aemeasurable
  have hOf (g : 𝓢(E, ℂ)) : (∫⁻ y, ENNReal.ofReal (‖g y‖^2)) =
      ENNReal.ofReal (∫ y, ‖g y‖^2) := (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
      (g.memLp 2 (by simp))) (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hE : (∫⁻ y, f y) = ∫⁻ y, ENNReal.ofReal (‖u y‖^2) := by
    dsimp only [f]
    rw [hOf (𝓕 u), hOf u, SchwartzMap.integral_norm_sq_fourier]
  have h := normal_chain_spectral_interpolation (volume : Measure E) q f hq hf hβ₀ hβ₁
  rw [hE] at h
  simpa only [besselTraceSchwartzEnergy, q, f, ENNReal.rpow_one] using h

/-- End-to-end uniform trace for actual smooth ambient functions with
explicit Schwartz chart representatives. -/
theorem bessel_trace_uniform_smooth (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ E = (n+1)+1) {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ (s : Finset (BesselTraceSphere E)) (C : ℝ≥0∞), C ≠ ⊤ ∧
      (univ : Set (BesselTraceSphere E)) ⊆ (⋃ x ∈ s, ball x (1/4)) ∧
      ∀ (a : E → ℝ), ContDiff ℝ ∞ a →
        ∃ g : ∀ j : s, 𝓢(((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E), ℂ),
          (∀ (j : s) (z : BesselTraceDisk j.val),
            besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
              a (besselTraceAtlasMap j.val z : E) = (g j (↑z)).re) ∧
          ∀ (η : Measure (BesselTraceSphere E)) (K : ℝ), 0 ≤ K →
            (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
            (∫⁻ x, ENNReal.ofReal (‖a (x : E)‖^2) ∂η) ≤
              C * ENNReal.ofReal K * ∑ j, besselTraceSchwartzEnergy β (g j) := by
  obtain ⟨s, C, hC, hs, hTrace⟩ :=
    bessel_trace_sphere_from_schwartz (E := E) n hn hDim hβ₀ hβ₁
  refine ⟨s, C, hC, hs, fun a ha => ?_⟩
  obtain ⟨g, hg⟩ := bessel_trace_smooth_atlas_data s hs a ha
  exact ⟨g, hg, fun η K hK hη =>
    hTrace η K hK hη (fun x => a (x : E)) g
      (ha.continuous.comp continuous_subtypeVal).measurable hg⟩

private theorem bessel_trace_limit_squared_bounded {S : Type*} [MeasurableSpace S] (η : Measure S)
    (f : ℕ → S → ℝ) (g : S → ℝ) (hf : ∀ i, Measurable (f i))
    (hPoint : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) (C : ℝ≥0∞)
    (hTrace : ∀ i, (∫⁻ x, ENNReal.ofReal (‖f i x‖^2) ∂η) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖^2) ∂η) ≤ C := by
  let q (i : ℕ) (x : S) := ENNReal.ofReal (‖f i x‖^2)
  have hQ (i : ℕ) : Measurable (q i) := ((hf i).norm.pow_const _).ennreal_ofReal
  have hQlim (x : S) : Filter.liminf (fun i => q i x) atTop = ENNReal.ofReal (‖g x‖^2) :=
    (ENNReal.tendsto_ofReal ((hPoint x).norm.pow 2)).liminf_eq
  calc
    _ = ∫⁻ x, Filter.liminf (fun i => q i x) atTop ∂η := by simp_rw [hQlim]
    _ ≤ Filter.liminf (fun i => ∫⁻ x, q i x ∂η) atTop := lintegral_liminf_le hQ
    _ ≤ Filter.liminf (fun _ : ℕ => C) atTop := Filter.liminf_le_liminf (.of_forall hTrace)
    _ = _ := tendsto_const_nhds.liminf_eq

/-- Uniformly bounded smooth coordinate (H^1) approximations suffice
for the moving trace, with (L^2) smallness of their coordinate
values. The approximation index is exhausted within each fixed
surface and each fixed good-center measure. -/
theorem bessel_trace_moving_from_coordinate_H1 (n : ℕ) (hn : 0 < n)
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
          ∀ (B : ℝ≥0∞) (d : ℕ → ℝ≥0∞), B ≠ ⊤ → Tendsto d atTop (𝓝 0) →
          (∀ i, ∃ (a : ℕ → BesselTraceSphere E → ℝ)
            (g : ℕ → ∀ j : s, 𝓢(((ℝ ∙ (j.val : E))ᗮ : Submodule ℝ E), ℂ)),
            (∀ k, Measurable (a k)) ∧
            (∀ x, Tendsto (fun k => a k x) atTop (𝓝 (u i x-v x))) ∧
            (∀ k (j : s) (z : BesselTraceDisk j.val),
              besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
                a k (besselTraceAtlasMap j.val z) = (g k j (↑z)).re) ∧
            (∀ k (j : s), (∫⁻ y, ENNReal.ofReal (‖g k j y‖^2)) ≤ d i ∧
              besselTraceSchwartzEnergy 1 (g k j) ≤ B)) →
          MovingInMeasure η u v := by
  have hb : 0 ≤ β := by linarith
  obtain ⟨s, T, hT, hs, hTrace⟩ := bessel_trace_sphere_from_schwartz (E := E) n hn hDim hβ₀ hβ₁
  refine ⟨s, hs, fun η ξ hηfin hξfin M N hM hN hη hξ D u v hu hv B d hB hd hApp => ?_⟩
  let : ∀ i, IsFiniteMeasure (η i) := hηfin
  let : ∀ i, IsFiniteMeasure (ξ i) := hξfin
  let e (i : ℕ) := (Fintype.card s : ℝ≥0∞) * ((d i)^(1-β) * B^β)
  have hPow := hd.ennrpow_const (1-β)
  have hMid : Tendsto (fun i => (d i)^(1-β) * B^β) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (sub_pos.mpr hβ₁), zero_mul] using
      ENNReal.Tendsto.mul_const (b := B^β) hPow
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb hB))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using ENNReal.Tendsto.const_mul hMid
      (Or.inr (ENNReal.natCast_ne_top (Fintype.card s)))
  refine bessel_trace_moving_from_uniform η ξ n M N hM hN hη hξ D u v hu hv e he T hT
    (fun i μ K hK hBall => ?_)
  obtain ⟨a, g, ha, hPoint, hRep, hBudget⟩ := hApp i
  have hLocal (k : ℕ) : (∫⁻ x, ENNReal.ofReal (‖a k x‖^2) ∂μ) ≤
      T * ENNReal.ofReal K * e i := by
    refine (hTrace μ K hK hBall (a k) (g k) (ha k) (hRep k)).trans ?_
    apply mul_le_mul_right _ (T * ENNReal.ofReal K)
    calc
      _ ≤ ∑ _ : s, (d i)^(1-β) * B^β :=
        Finset.sum_le_sum fun j _ =>
          (bessel_trace_schwartz_energy_interpolation (g k j) hb hβ₁.le).trans
            (mul_le_mul' (ENNReal.rpow_le_rpow (hBudget k j).1 (sub_nonneg.mpr hβ₁.le))
              (ENNReal.rpow_le_rpow (hBudget k j).2 hb))
      _ = e i := by simp [e, nsmul_eq_mul]
  have h := bessel_trace_limit_squared_bounded μ a (fun x => u i x-v x) ha hPoint
    (T * ENNReal.ofReal K * e i) hLocal
  simpa only [Real.dist_eq, Real.norm_eq_abs] using h

end YauGap.Spectral
