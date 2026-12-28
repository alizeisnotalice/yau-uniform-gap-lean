module

public import YauGap.Limit.BoxTrace
public import YauGap.Limit.LocalWeak
public import YauGap.Limit.SamplingLimit
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity

/-! # The local contradiction in Section 6.5

The input trace identity only tests smooth functions. The proof treats the
area limit as an arbitrary regular measure, including measures singular to
volume. No pointwise or almost-everywhere differentiability is assumed. -/

@[expose] public section
namespace YauGap.Limit

open MeasureTheory Filter Set Function Metric
open scoped ENNReal Topology MeasureTheory ContDiff

/-- On one box, a measure given distributionally as the negative Laplacian
cannot charge a measurable set of flat points. -/
theorem box_mass_flat_null {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [Fintype ι]
    {D W A : Set E} (hW : IsOpen W) (hA : MeasurableSet A) (hAW : A ⊆ W)
    (ν : Measure E) (hfin : ν W ≠ ⊤)
    {w : E → ℝ} (hc : ConcaveOn ℝ D w) (hm : Measurable w)
    (B : ι → LineBox P W D) (τ : ι → Measure P) [∀ i, SFinite (τ i)]
    (htrace : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W → (∀ x, φ x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂ν) = ∑ i, (B i).action (τ i) w φ)
    (hflat : ∀ x ∈ A, HasFDerivAt w (0 : E →L[ℝ] ℝ) x) : ν A = 0 := by
  let T (i : ι) := (B i).variation hc hm (τ i)
  have htest (φ : E → ℝ) (hd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
      (hs : tsupport φ ⊆ W) (hr : ∀ x, φ x ∈ Icc 0 1) :
      (∫⁻ x, ENNReal.ofReal (φ x) ∂ν) = ∫⁻ x, ENNReal.ofReal (φ x) ∂Measure.sum T := by
    rw [htrace φ hd hcs hs hr, lintegral_sum_measure, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ =>
      ((B i).lintegral_variation hc hm (τ i) hd hs (fun x => (hr x).1)).symm
  have hz : Measure.sum T A = 0 := by
    rw [Measure.sum_apply _ hA, tsum_fintype]
    exact Finset.sum_eq_zero fun i _ => (B i).variation_flat_null hc hm (τ i) hA hflat
  exact le_antisymm ((measure_le_local_of_smooth_eq hW hfin htest hA hAW).trans hz.le) bot_le

/-- Section 6.5. A nonzero local weak limit, the diagonal sampling estimate
and the smooth-test trace formula in interior boxes cannot coexist. The
functions and measures have already been rescaled at the same centers. -/
theorem no_local_blowup.{u_2,u_3,u_4} {E : Type u_2} {P : Type u_3} {ι : Type u_4} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [Fintype ι]
    {U D K : Set E} (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (μ : Measure E) [Measure.Regular μ] (μi : ℕ → Measure E)
    (hweak : LocalWeak D μi μ) (m : ℝ≥0∞) (hm : 0 < m)
    (hmass : ∀ᶠ i in atTop, m ≤ μi i K)
    (w : E → ℝ) (hc : ConcaveOn ℝ D w) (hwm : Measurable w)
    (wi : ℕ → E → ℝ) (hw : TendstoUniformlyOn wi w atTop D)
    (r e : ℕ → ℝ) (hr : ∀ k, 0 < r k) (he : ∀ k, 0 < e k)
    (hr0 : Tendsto r atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (A : ℕ → ℕ → Set E)
    (hbad : ∀ k, ∀ᶠ i in atTop, Exc U D (wi i) (r k) (e k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C : ℝ≥0∞) (hCfin : C ≠ ⊤)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C)
    (V : E → ℝ≥0∞) (hV : ∀ x ∈ U, 1 / 2 ≤ V x)
    (W : ℕ → Set E) (ho : ∀ j, IsOpen (W j)) (_hi : ∀ j, W j ⊆ U)
    (hcover : U ⊆ ⋃ j, W j) (hfin : ∀ j, μ.withDensity V (W j) ≠ ⊤)
    (B : ∀ j, ι → LineBox P (W j) D) (τ : ℕ → ι → Measure P) [∀ j i, SFinite (τ j i)]
    (htrace : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W j → (∀ x, φ x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ.withDensity V) =
        ∑ i, (B j i).action (τ j i) w φ) : False := by
  have hpos : 0 < μ U := hm.trans_le (hweak.mass_lower hK hU hKU hUD hmass)
  have hflat := flat_of_moving_sampling (μ := μ) (μi := μi) hU hU.measurableSet hD hUD
    (fun _ _ hG hGL _ hLD => hweak.open_lower hG (hGL.trans hLD))
    hc wi hw r e hr he hr0 he0 A hbad N hN C hCfin hC
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hflat)
  rw [Measure.restrict_apply hZm, inter_comm] at hZ0
  have hfull : μ (U \ Z) = μ U := measure_sdiff_null' hZ0
  have hz (j : ℕ) : μ.withDensity V (W j \ Z) = 0 := by
    apply box_mass_flat_null (ho j) ((ho j).measurableSet.diff hZm) sdiff_subset
      _ (hfin j) hc hwm (B j) (τ j) (htrace j)
    intro x hx
    by_contra hn
    exact hx.2 (hZ hn)
  have hnull : μ.withDensity V (U \ Z) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hz)
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx.1)
    exact mem_iUnion.mpr ⟨j, hj, hx.2⟩
  have hmeas := hU.measurableSet.diff hZm
  rw [withDensity_apply _ hmeas] at hnull
  have hle : (1 / 2 : ℝ≥0∞) * μ (U \ Z) ≤ ∫⁻ x in U \ Z, V x ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hmeas fun x hx => hV x hx.1
  rw [hnull, hfull] at hle
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  exact (mul_ne_zero hhalf hpos.ne') (le_bot_iff.mp hle)

end YauGap.Limit
