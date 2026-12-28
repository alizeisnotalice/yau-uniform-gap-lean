module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Identifying a local trace measure by smooth tests

If two locally regular measures agree on nonnegative smooth tests of compact
support in U, they agree on every Borel subset of U. The proof constructs a
smooth cutoff between a compact subset and an open superset. -/

@[expose] public section

namespace YauGap.Limit

open Set MeasureTheory Function
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {μ ν : Measure E}

theorem smooth_cutoff {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      ∀ η : Measure E, η K ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂η) ∧
        (∫⁻ x, ENNReal.ofReal (f x) ∂η) ≤ η W := by
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨f, hfd, hf, hfs, hfk⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  have hs : tsupport f ⊆ L := closure_minimal (hfs.subset.trans interior_subset) hL.isClosed
  refine ⟨f, hfd, hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLW,
    fun x => hf (mem_range_self _), fun η => ⟨?_, ?_⟩⟩
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx, (hfk x).mp hx]
    · simp [hx]
  · refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le W)
    intro x
    by_cases hx : x ∈ W
    · simpa [hx] using ENNReal.ofReal_le_ofReal (hf (mem_range_self x)).2
    · have he : f x = 0 := notMem_support.mp fun hy => hx (hLW (hs (subset_closure hy)))
      simp [he, hx]

/-- A local comparison on smooth tests extends to Borel sets with no smoothness
assumption on their boundary and without absolute continuity to volume. -/
theorem measure_le_of_smooth_tests [Measure.InnerRegular μ] [Measure.OuterRegular ν]
    (hU : IsOpen U)
    (ht : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, f x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν)
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) : μ A ≤ ν A := by
  rw [hA.measure_eq_iSup_isCompact μ, A.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  refine le_iInf fun W => le_iInf fun hAW => le_iInf fun hW => ?_
  obtain ⟨f, hd, hc, hs, hf, hb⟩ :=
    smooth_cutoff hK (hU.inter hW) (hKA.trans (subset_inter hAU hAW))
  exact (hb μ).1.trans ((ht f hd hc (hs.trans inter_subset_left) hf).trans
    ((hb ν).2.trans (measure_mono inter_subset_right)))

theorem measure_eq_of_smooth_tests [Measure.InnerRegular μ] [Measure.OuterRegular μ]
    [Measure.InnerRegular ν] [Measure.OuterRegular ν] (hU : IsOpen U)
    (ht : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, f x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν)
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) : μ A = ν A :=
  le_antisymm
    (measure_le_of_smooth_tests hU (fun f d c s r => (ht f d c s r).le) hA hAU)
    (measure_le_of_smooth_tests hU (fun f d c s r => (ht f d c s r).ge) hA hAU)

end YauGap.Limit

namespace YauGap.Limit

open Set MeasureTheory Function
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {μ ν : Measure E}

/-- No global regularity of the assembled slice measure is needed. Smooth
testing gives local finiteness on a compact neighborhood of each tested K. -/
theorem measure_le_local_of_smooth_eq (hU : IsOpen U) (hfin : μ U ≠ ⊤)
    (ht : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, f x ∈ Icc 0 1) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν)
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) : μ A ≤ ν A := by
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hfin
  have hmass : μ.restrict U A = μ A := by
    rw [Measure.restrict_apply hA, inter_eq_left.mpr hAU]
  rw [← hmass, hA.measure_eq_iSup_isCompact (μ.restrict U)]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  have hKU := hKA.trans hAU
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hd, hc, hs, hf, hb⟩ := smooth_cutoff hL hU hLU
  have hνL : ν L ≤ μ U := (hb ν).1.trans
    ((ht f hd hc hs hf).symm.le.trans (hb μ).2)
  let : IsFiniteMeasure (ν.restrict L) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hfin hνL)
  have hu : ν.restrict L K ≤ ν A :=
    (Measure.restrict_le_self K).trans (measure_mono hKA)
  refine (Measure.restrict_le_self K).trans (le_trans ?_ hu)
  rw [K.measure_eq_iInf_isOpen (ν.restrict L)]
  refine le_iInf fun W => le_iInf fun hKW => le_iInf fun hW => ?_
  obtain ⟨g, gd, gc, gs, gf, gb⟩ :=
    smooth_cutoff hK (hW.inter isOpen_interior) (subset_inter hKW hKL)
  have hsub : W ∩ interior L ⊆ U := inter_subset_right.trans (interior_subset.trans hLU)
  rw [Measure.restrict_apply hW.measurableSet]
  exact (gb μ).1.trans ((ht g gd gc (gs.trans hsub) gf).le.trans
    ((gb ν).2.trans (measure_mono (inter_subset_inter_right W interior_subset))))

end YauGap.Limit
