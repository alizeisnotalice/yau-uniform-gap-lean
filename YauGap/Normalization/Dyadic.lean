module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-! # Dyadic amplitude bands and their squared-mass weights -/

@[expose] public noncomputable section

open scoped MeasureTheory
open Function MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

def amplitude (j : ℤ) : ℝ := 2^j

theorem amplitude_pos (j : ℤ) : 0 < amplitude j := zpow_pos (by norm_num) _

theorem amplitude_succ (j : ℤ) : amplitude (j+1) = 2 * amplitude j := by
  rw [amplitude, zpow_add_one₀ (by norm_num)]
  exact mul_comm _ _

theorem amplitude_strictMono : StrictMono amplitude := fun _ _ h =>
  (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr h

/-- The half-open absolute value bin with lower endpoint `2^j`. -/
def amplitudeBand (u : X → ℝ) (j : ℤ) : Set X :=
  {x | amplitude j ≤ |u x| ∧ |u x| < 2 * amplitude j}

theorem measurableSet_amplitudeBand {u : X → ℝ} (hu : Measurable u) (j : ℤ) :
    MeasurableSet (amplitudeBand u j) :=
  (measurableSet_Ico.preimage (by simpa only [Real.norm_eq_abs] using hu.norm))

theorem amplitudeBand_pairwiseDisjoint (u : X → ℝ) :
    Pairwise (Disjoint on (amplitudeBand u)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hm : amplitude (i+1) ≤ amplitude j :=
      amplitude_strictMono.monotone (Int.add_one_le_iff.mpr h)
    rw [amplitude_succ] at hm
    exact (hi.2.trans_le hm).not_ge hj.1
  · have hm : amplitude (j+1) ≤ amplitude i :=
      amplitude_strictMono.monotone (Int.add_one_le_iff.mpr h)
    rw [amplitude_succ] at hm
    exact (hj.2.trans_le hm).not_ge hi.1

theorem iUnion_amplitudeBand (u : X → ℝ) :
    (⋃ j, amplitudeBand u j) = {x | u x ≠ 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact abs_pos.mp ((amplitude_pos j).trans_le hj.1)
  · intro hx
    obtain ⟨j,hj⟩ := exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num : (1:ℝ)<2)
    have h : |u x| < amplitude (j+1) := hj.2
    rw [amplitude_succ] at h
    exact mem_iUnion.mpr ⟨j,hj.1,h⟩

/-- Squared-mass weight of one dyadic bin. -/
def amplitudeWeight (τ : Measure X) (u : X → ℝ) (j : ℤ) : ℝ :=
  ∫ x in amplitudeBand u j, (u x)^2 ∂τ

theorem amplitudeWeight_nonneg (τ : Measure X) (u : X → ℝ) (j : ℤ) :
    0 ≤ amplitudeWeight τ u j :=
  integral_nonneg fun _ => sq_nonneg _

theorem hasSum_amplitudeWeight {τ : Measure X} {u : X → ℝ} (hu : Measurable u)
    (hu2 : Integrable (fun x => (u x)^2) τ) :
    HasSum (amplitudeWeight τ u) (∫ x, (u x)^2 ∂τ) := by
  have h := hasSum_integral_iUnion (fun j => measurableSet_amplitudeBand hu j)
    (amplitudeBand_pairwiseDisjoint u) hu2.integrableOn
  rw [iUnion_amplitudeBand, setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · exact h
  · intro x hx
    simp only [mem_setOf_eq, not_ne_iff] at hx
    simp [hx]

theorem amplitudeWeight_le_area {τ : Measure X} [IsFiniteMeasure τ] {u : X → ℝ}
    (hu : Measurable u) (hu2 : Integrable (fun x => (u x)^2) τ) (j : ℤ) :
    amplitudeWeight τ u j ≤ 4 * (amplitude j)^2 * τ.real (amplitudeBand u j) := by
  rw [amplitudeWeight, mul_comm _ (τ.real (amplitudeBand u j)), ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on hu2.integrableOn (integrableOn_const (measure_ne_top _ _))
    (measurableSet_amplitudeBand hu j)
  intro x hx
  change (u x)^2 ≤ 4*(amplitude j)^2
  have h := pow_le_pow_left₀ (abs_nonneg (u x)) hx.2.le 2
  rw [sq_abs] at h
  nlinarith only [h]

end YauGap.Normalization
