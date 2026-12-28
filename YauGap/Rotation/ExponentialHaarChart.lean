module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped NNReal ENNReal MeasureTheory

namespace YauGap.Rotation

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]

/-- Haar and coordinate volumes are comparable in a bi-Lipschitz neighbourhood of the
identity in a compact group with a left-isometric metric. -/
theorem haar_coordinate_comparison {μ : Measure G} [Measure.IsHaarMeasure μ]
    {μE : Measure E} [Measure.IsAddHaarMeasure μE]
    {u : Set E} (hu : IsOpen u) (huK : IsCompact (closure u))
    {f : E → G} {g : G → E} (hf : IsOpen (f '' u)) (hOne : 1 ∈ f '' u)
    {K L : ℝ≥0} (hK : 0 < K) (hL : 0 < L)
    (hfLip : LipschitzOnWith K f u) (hgLip : LipschitzOnWith L g (f '' u))
    (hinv : LeftInvOn g f u) :
    ∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₁ ≠ ⊤ ∧ 0 < c₂ ∧ c₂ ≠ ⊤ ∧
      ∀ s ⊆ u, μE s ≤ c₁ * μ (f '' s) ∧ μ (f '' s) ≤ c₂ * μE s := by
  let d := Module.finrank ℝ E
  let νE : Measure E := μH[d]
  let νG : Measure G := μH[d]
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hKtop : (K : ℝ≥0∞) ^ (d : ℝ) ≠ ⊤ := by rw [ENNReal.rpow_natCast]; finiteness
  have hLtop : (L : ℝ≥0∞) ^ (d : ℝ) ≠ ⊤ := by rw [ENNReal.rpow_natCast]; finiteness
  have hKpos : 0 < (K : ℝ≥0∞) ^ (d : ℝ) := by exact ENNReal.rpow_pos (by exact_mod_cast hK) ENNReal.coe_ne_top
  have hLpos : 0 < (L : ℝ≥0∞) ^ (d : ℝ) := by exact ENNReal.rpow_pos (by exact_mod_cast hL) ENNReal.coe_ne_top
  have hfComp (s : Set E) (hs : s ⊆ u) : νG (f '' s) ≤ (K : ℝ≥0∞) ^ (d : ℝ) * νE s :=
    (hfLip.mono hs).hausdorffMeasure_image_le hd
  have hgComp (s : Set E) (hs : s ⊆ u) : νE s ≤ (L : ℝ≥0∞) ^ (d : ℝ) * νG (f '' s) := by
    have h := (hgLip.mono (image_mono hs)).hausdorffMeasure_image_le hd
    rw [hinv.image_image' hs] at h
    exact h
  have htop : νG (f '' u) < ⊤ :=
    (hfComp u (subset_refl _)).trans_lt <|
      ENNReal.mul_lt_top hKtop.lt_top ((measure_mono (subset_closure : u ⊆ closure u)).trans_lt
        (show νE (closure u) < ⊤ from huK.measure_lt_top))
  have hnonempty : u.Nonempty := by simpa only [image_nonempty] using
    (show (f '' u).Nonempty from ⟨1, hOne⟩)
  have hupos : 0 < νE u := hu.measure_pos νE hnonempty
  have hVpos : 0 < νG (f '' u) := by
    by_contra! h
    have h' := hgComp u (subset_refl _)
    rw [nonpos_iff_eq_zero.mp h, mul_zero] at h'
    exact (not_le_of_gt hupos) h'
  let W (a : G) := (fun x : G ↦ a * x) '' (f '' u)
  have hWopen (a : G) : IsOpen (W a) := isOpenMap_mul_left a _ hf
  have hWW : (univ : Set G) ⊆ ⋃ a, W a := by
    intro a _
    exact mem_iUnion.mpr ⟨a, ⟨1, hOne, mul_one a⟩⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hWopen hWW
  have hWmeas (a : G) : νG (W a) = νG (f '' u) :=
    (IsometryEquiv.constSMul a).hausdorffMeasure_image _ _
  have hUniv : νG univ < ⊤ := by
    refine ((measure_mono hT).trans (measure_biUnion_finset_le T W)).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun a _ ↦ (hWmeas a).trans_lt htop
  let : IsFiniteMeasure νG := ⟨hUniv⟩
  let a := haarScalarFactor νG μ
  let b := addHaarScalarFactor νE μE
  have hG : νG = a • μ := isMulInvariant_eq_smul_of_compactSpace _ _
  have hE : νE = b • μE := isAddLeftInvariant_eq_smul _ _
  have ha : 0 < (a : ℝ≥0∞) := by
    by_contra! h
    have ha₀ : (a : ℝ≥0∞) = 0 := nonpos_iff_eq_zero.mp h
    have h' := hVpos
    rw [hG, smul_apply] at h'
    change 0 < (a : ℝ≥0∞) * μ (f '' u) at h'
    rw [ha₀, zero_mul] at h'
    exact (lt_irrefl 0) h'
  have hb : 0 < (b : ℝ≥0∞) := by
    exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure νE μE
  have hainv : 0 < (a : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  have hbinv : 0 < (b : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  refine ⟨(b : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞) ^ (d : ℝ) * a,
    (a : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞) ^ (d : ℝ) * b,
    ENNReal.mul_pos (ENNReal.mul_pos hbinv.ne' hLpos.ne').ne' ha.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simpa [ENNReal.inv_eq_top] using hb.ne') hLtop)
      ENNReal.coe_ne_top,
    ENNReal.mul_pos (ENNReal.mul_pos hainv.ne' hKpos.ne').ne' hb.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simpa [ENNReal.inv_eq_top] using ha.ne') hKtop)
      ENNReal.coe_ne_top, ?_⟩
  intro s hs
  have hg' := hgComp s hs
  have hf' := hfComp s hs
  simp only [hG, hE, smul_apply] at hg' hf'
  change (b : ℝ≥0∞) * μE s ≤ (L : ℝ≥0∞) ^ (d : ℝ) * (a * μ (f '' s)) at hg'
  change (a : ℝ≥0∞) * μ (f '' s) ≤ (K : ℝ≥0∞) ^ (d : ℝ) * (b * μE s) at hf'
  constructor
  · have h := mul_le_mul' (le_refl (b : ℝ≥0∞)⁻¹) hg'
    rw [← mul_assoc, ENNReal.inv_mul_cancel hb.ne' ENNReal.coe_ne_top, one_mul,
      ← mul_assoc, ← mul_assoc] at h
    exact h
  · have h := mul_le_mul' (le_refl (a : ℝ≥0∞)⁻¹) hf'
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha.ne' ENNReal.coe_ne_top, one_mul,
      ← mul_assoc, ← mul_assoc] at h
    exact h

end

end YauGap.Rotation
