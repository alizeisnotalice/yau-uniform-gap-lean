module

public import YauGap.Extension.Classical
public import YauGap.Geometry.ReillyChoiWang

/-! # Strict pointwise Choi–Wang inequality and the remaining uniformity problem -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace YauGap

variable {n : ℕ} {M : Set (E (n+2))}

theorem positiveSpectrum_gt_half (hM : Hypersurface M) (hn : 0 < n)
    {l : ℝ} (hl : l ∈ positiveSpectrum M) : (n : ℝ) / 2 < l := by
  obtain ⟨c,hc⟩ := Separation.exists_global_sides hM hn
  exact Geometry.positiveSpectrum_gt_half_of_side_regularities hn hM hc
    (fun b _ ha => Extension.smooth_harmonicSideJet hM hc ha b) hl

theorem firstRayleighValue_gt_half (hM : Hypersurface M) (hn : 0 < n) :
    (n : ℝ) / 2 < firstRayleighValue M :=
  positiveSpectrum_gt_half hM hn (firstRayleighValue_isLeast hM hn).1

theorem centered_defect_nonneg (hM : Hypersurface M) (hn : 0 < n)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hmean : (∫ x, a x ∂surfaceMeasure M) = 0) :
    0 ≤ dirichletEnergy M a - (n : ℝ) / 2 * surfaceMass M a := by
  have hmass : 0 ≤ surfaceMass M a := integral_nonneg fun _ => sq_nonneg _
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
    (firstRayleighValue_gt_half hM hn).le hmass).trans
      (firstRayleighValue_mul_surfaceMass_le ha hmean))

theorem gap_iff_no_approach (hn : 0 < n) : Gap n ↔ ¬ ApproachesThreshold n := by
  rw [gap_iff_no_threshold_sequence]
  exact and_iff_right (fun M hM => ⟨firstRayleighValue M, firstRayleighValue_isLeast hM hn,
    (firstRayleighValue_gt_half hM hn).le⟩)

end YauGap
