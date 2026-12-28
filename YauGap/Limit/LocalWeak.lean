module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Local weak convergence and positive mass in the blow-up

Compactly supported tests are taken inside the coordinate neighborhood.
The estimates only use tests with values in the unit interval. -/

@[expose] public section

namespace YauGap.Limit

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {D : Set X} {μ : Measure X} {μi : ℕ → Measure X}

/-- Nonnegative test formulation on D, for use before global finite mass is known. -/
def LocalWeak (D : Set X) (μi : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : C(X, ℝ), HasCompactSupport f → tsupport f ⊆ D →
    (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂μi i) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ))

/-- A single compact cutoff works for every measure, independently of its support. -/
theorem compact_cutoff {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : C(X, ℝ), HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      ∀ ν : Measure X, ν K ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ∧
        (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ ν U := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hfK, hfZ, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
  have hs : support (⇑f) ⊆ L := by
    intro x hx
    by_contra h
    exact hx (hfZ (fun hi => h (interior_subset hi)))
  refine ⟨f, hfc, (closure_minimal hs hL.isClosed).trans hLU, hf, fun ν => ⟨?_, ?_⟩⟩
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx, hfK hx]
    · simp [hx]
  · refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le U)
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using ENNReal.ofReal_le_ofReal (hf x).2
    · have he : f x = 0 := notMem_support.mp fun hy => hx (hLU (hs hy))
      simp [he, hx]

/-- Local Portmanteau lower bound with the same (non-normalized) masses. -/
theorem LocalWeak.open_lower [Measure.Regular μ] (hw : LocalWeak D μi μ)
    {U : Set X} (hU : IsOpen U) (hUD : U ⊆ D) :
    μ U ≤ liminf (fun i => μi i U) atTop := by
  rw [hU.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hfc, hfU, hf, hb⟩ := compact_cutoff hK hU hKU
  have ht := hw f hfc (hfU.trans hUD) hf
  exact (hb μ).1.trans (ht.liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall fun i => (hb (μi i)).2)))

/-- A fixed closed subball with late mass at least c forces mass at least c
in the larger open ball. -/
theorem LocalWeak.mass_lower (hw : LocalWeak D μi μ)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUD : U ⊆ D)
    {c : ℝ≥0∞} (hc : ∀ᶠ i in atTop, c ≤ μi i K) : c ≤ μ U := by
  obtain ⟨f, hfc, hfU, hf, hb⟩ := compact_cutoff hK hU hKU
  have ht := hw f hfc (hfU.trans hUD) hf
  exact (ge_of_tendsto ht (hc.mono fun i hi => hi.trans (hb (μi i)).1)).trans (hb μ).2

end YauGap.Limit
