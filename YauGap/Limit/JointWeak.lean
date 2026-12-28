module

public import YauGap.Limit.LocalWeak
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Weak subsequences and varying bounded continuous tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A bounded sequence of finite positive measures on a nonempty compact
metrizable space has a weakly convergent subsequence. Normalize the
measures and select the mass and the probability measure together. -/
theorem finiteMeasure_weak_subsequence [Nonempty X]
    (η : ℕ → FiniteMeasure X) (C : ℝ≥0) (hC : ∀ i, (η i).mass ≤ C) :
    ∃ (τ : FiniteMeasure X) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (η ∘ s) atTop (𝓝 τ) := by
  let f (n : ℕ) := ((η n).mass, (η n).normalize)
  have hcomp : IsCompact (Icc 0 C ×ˢ (univ : Set (ProbabilityMeasure X))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨q, _, s, hs, hq⟩ := hcomp.tendsto_subseq (x := f)
    (fun n => ⟨⟨by positivity, hC n⟩, mem_univ _⟩)
  have hfst : Tendsto (fun n => (η (s n)).mass) atTop (𝓝 q.1) := by
    exact ((continuous_fst.tendsto q).comp hq).congr (fun _ => rfl)
  have hsnd : Tendsto (fun n => (η (s n)).normalize.toFiniteMeasure) atTop
      (𝓝 q.2.toFiniteMeasure) :=
    by
      exact (((ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd).tendsto q).comp hq).congr
        (fun _ => rfl)
  refine ⟨q.1 • q.2.toFiniteMeasure, s, hs, ?_⟩
  have h := hfst.smul hsnd
  exact h.congr (fun n => ((η (s n)).self_eq_mass_smul_normalize).symm)

omit [CompactSpace X] in
/-- Weak convergence against a fixed test extends to a uniformly converging
sequence of bounded continuous tests under a common mass bound. -/
theorem finiteMeasure_integral_tendsto_of_uniformly
    {η : ℕ → FiniteMeasure X} {τ : FiniteMeasure X} (hη : Tendsto η atTop (𝓝 τ))
    (C : ℝ≥0) (hC : ∀ i, (η i).mass ≤ C)
    {g : ℕ → X →ᵇ ℝ} {f : X →ᵇ ℝ}
    (hg : TendstoUniformly (fun i x => g i x) f atTop) :
    Tendsto (fun i => ∫ x, g i x ∂(η i : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(τ : Measure X))) := by
  let u (i : ℕ) := ∫ x, g i x ∂(η i : Measure X)
  let v (i : ℕ) := ∫ x, f x ∂(η i : Measure X)
  have hv := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη f
  have hg' : Tendsto g atTop (𝓝 f) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr hg
  have hδ : Tendsto (fun i => ‖g i - f‖ * (C : ℝ)) atTop (𝓝 0) := by
    simpa using (hg'.sub (tendsto_const_nhds (x := f))).norm.mul_const (C : ℝ)
  have hdiff : Tendsto (fun i => u i - v i) atTop (𝓝 0) := by
    apply squeeze_zero_norm ?_ hδ
    intro i
    dsimp only [u, v]
    rw [← integral_sub ((g i).integrable _) (f.integrable _)]
    refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun x => (g i - f).norm_coe_le_norm x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hr : ((η i : Measure X).real univ) = (η i).mass := by
      simp only [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [hr]
    exact_mod_cast hC i
  simpa only [sub_add_cancel, zero_add, u, v] using hdiff.add hv

/-- A continuous pushforward of weakly convergent finite measures induces
local weak convergence on any open coordinate region. -/
theorem finiteMeasure_map_localWeak {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (D : Set Y)
    {η : ℕ → FiniteMeasure X} {τ : FiniteMeasure X} (hη : Tendsto η atTop (𝓝 τ))
    {p : X → Y} (hp : Continuous p) :
    LocalWeak D (fun i => (η i : Measure X).map p) ((τ : Measure X).map p) := by
  intro f _ _ hf
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f (p x), f.continuous.comp hp⟩
  have hg := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη g
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
  have he (ν : FiniteMeasure X) :
      (∫⁻ y, ENNReal.ofReal (f y) ∂(ν : Measure X).map p) =
        ENNReal.ofReal (∫ x, g x ∂(ν : Measure X)) := by
    rw [lintegral_map f.continuous.measurable.ennreal_ofReal hp.measurable]
    exact (ofReal_integral_eq_lintegral_ofReal (g.integrable _)
      (Eventually.of_forall fun x => (hf (p x)).1)).symm
  simp_rw [he]
  exact ht.congr (fun _ => rfl)

end YauGap.Limit
