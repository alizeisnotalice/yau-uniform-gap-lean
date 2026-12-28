module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Exceptional mass under blow-up (Section 6.5)

A moving set need not be open. It suffices that for each fixed index, the
moving exceptional set eventually captures every compact subset of the open
limit exception, up to a set of measure zero. Fatou is applied to counting
measure only after extending each finite row by zero. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Limit

/-- Fatou for a triangular array with an arbitrary divergent row length. -/
theorem triangular_fatou (a : ℕ → ℕ → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ha : ∀ k, b k ≤ liminf (fun i => a i k) atTop)
    (C : ℝ≥0∞) (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), a i k) ≤ C) :
    (∑' k, b k) ≤ C := by
  let row (i k : ℕ) := if k < N i then a i k else 0
  have hrow (k : ℕ) : b k ≤ liminf (fun i => row i k) atTop := by
    refine (ha k).trans (liminf_le_liminf ?_)
    filter_upwards [hN.eventually (eventually_gt_atTop k)] with i hi
    simp [row, hi]
  have hf := lintegral_liminf_le (μ := Measure.count) (f := row) (u := atTop)
    (fun i => measurable_of_countable _)
  rw [← lintegral_count b]
  refine (lintegral_mono hrow).trans (hf.trans (liminf_le_of_frequently_le' ?_))
  apply Eventually.frequently
  filter_upwards [hC] with i hi
  rw [lintegral_count, tsum_eq_sum (s := Finset.range (N i))]
  · refine le_trans (Finset.sum_le_sum fun k hk => ?_) hi
    simp [row, Finset.mem_range.mp hk]
  · intro k hk
    simp [row, show ¬ k < N i from fun h => hk (Finset.mem_range.mpr h)]

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [LocallyCompactSpace X]
  {μ : Measure X} [Measure.Regular μ] {μi : ℕ → Measure X}

/-- Portmanteau on relatively compact open sets suffices for the local limit.
The tested open sets need only lie inside the specified ambient domain. -/
theorem moving_open_lower (D G : Set X) (hG : IsOpen G) (hGD : G ⊆ D)
    (hweak : ∀ U K : Set X, IsOpen U → U ⊆ K → IsCompact K → K ⊆ D →
      μ U ≤ liminf (fun i => μi i U) atTop)
    (A : ℕ → Set X)
    (hcap : ∀ K : Set X, K ⊆ G → IsCompact K → ∀ᶠ i in atTop, μi i K ≤ μi i (A i)) :
    μ G ≤ liminf (fun i => μi i (A i)) atTop := by
  rw [hG.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKG => iSup_le fun hK => ?_
  obtain ⟨L, hL, hKL, hLG⟩ := exists_compact_between hK hG hKG
  refine (measure_mono hKL).trans
    ((hweak _ _ isOpen_interior interior_subset hL (hLG.trans hGD)).trans
      (liminf_le_liminf ?_))
  exact (hcap L hLG hL).mono fun i hi => (measure_mono interior_subset).trans hi

/-- Limit exceptional mass is bounded by the row bound, including the constant. -/
theorem moving_tsum_le (D : Set X) (G : ℕ → Set X)
    (hG : ∀ k, IsOpen (G k)) (hGD : ∀ k, G k ⊆ D)
    (hweak : ∀ U K : Set X, IsOpen U → U ⊆ K → IsCompact K → K ⊆ D →
      μ U ≤ liminf (fun i => μi i U) atTop)
    (A : ℕ → ℕ → Set X)
    (hcap : ∀ k, ∀ K : Set X, K ⊆ G k → IsCompact K →
      ∀ᶠ i in atTop, μi i K ≤ μi i (A i k))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (C : ℝ≥0∞)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C) :
    (∑' k, μ (G k)) ≤ C :=
  triangular_fatou (fun i k => μi i (A i k)) (fun k => μ (G k)) N hN
    (fun k => moving_open_lower D _ (hG k) (hGD k) hweak (fun i => A i k) (hcap k)) C hC

/-- Exceptional sets are eventually avoided at almost every point of the
limit measure. The measure can be singular with respect to ambient volume. -/
theorem moving_ae_eventually_notMem (D : Set X) (G : ℕ → Set X)
    (hG : ∀ k, IsOpen (G k)) (hGD : ∀ k, G k ⊆ D)
    (hweak : ∀ U K : Set X, IsOpen U → U ⊆ K → IsCompact K → K ⊆ D →
      μ U ≤ liminf (fun i => μi i U) atTop)
    (A : ℕ → ℕ → Set X)
    (hcap : ∀ k, ∀ K : Set X, K ⊆ G k → IsCompact K →
      ∀ᶠ i in atTop, μi i K ≤ μi i (A i k))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (C : ℝ≥0∞) (hfin : C ≠ ∞)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C) :
    ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∉ G k := by
  have hsum := moving_tsum_le D G hG hGD hweak A hcap N hN C hC
  exact ae_eventually_notMem (ne_top_of_le_ne_top hfin hsum)

end YauGap.Limit
