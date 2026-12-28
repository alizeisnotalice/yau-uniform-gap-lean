module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace Classical

namespace YauGap.Rotation

noncomputable section

variable {X W ι : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Integrability of an actual surface pairing with a bounded scalar multiplier. -/
theorem projector_bounded_pairing_integrable {μ : Measure X} {V Y : X → W} {b : X → ℝ}
    {B : ℝ} (hV : MemLp V 2 μ) (hY : MemLp Y 2 μ) (hb : AEStronglyMeasurable b μ)
    (hBound : ∀ᵐ x ∂μ, |b x| ≤ B) :
    Integrable (fun x ↦ b x * ⟪V x, Y x⟫_ℝ) μ := by
  have hnorm : Integrable (fun x ↦ B * (‖V x‖ * ‖Y x‖)) μ :=
    (hV.norm.integrable_mul hY.norm).const_mul B
  refine hnorm.mono' (hb.mul (hV.aestronglyMeasurable.inner hY.aestronglyMeasurable)) ?_
  filter_upwards [hBound] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (V x) (Y x)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Cauchy–Schwarz on the actual surface tests, squared in the form used for
the discarded part of a smoothed test and for the discarded union. -/
theorem projector_bounded_pairing_sq {μ : Measure X} {V Y : X → W} {b : X → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hV : MemLp V 2 μ) (hY : MemLp Y 2 μ)
    (hBound : ∀ᵐ x ∂μ, |b x| ≤ B) :
    (∫ x, b x * ⟪V x, Y x⟫_ℝ ∂μ) ^ 2 ≤
      B ^ 2 * (∫ x, ‖V x‖ ^ 2 ∂μ) * ∫ x, ‖Y x‖ ^ 2 ∂μ := by
  have hN := hV.norm.integrable_mul hY.norm
  have hp : |∫ x, b x * ⟪V x, Y x⟫_ℝ ∂μ| ≤ B * (∫ x, ‖V x‖ * ‖Y x‖ ∂μ) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hN.const_mul _)
    filter_upwards [hBound] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (V x) (Y x)) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq (f := V) (g := Y) h₂
    (by simpa only [ENNReal.ofReal_ofNat] using hV)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  simp only [Real.rpow_two] at hCS
  have h := hp.trans (mul_le_mul_of_nonneg_left hCS hB)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← mul_assoc] at hs
  exact hs

omit [InnerProductSpace ℝ W] in
/-- Bounded overlap transfers the true L² energy of a field on a bad union
to the sum of its local energies on that union. -/
theorem projector_surface_overlap_energy (I : Finset ι) (S : ι → Set X) (D : Set X)
    (N : ℕ) {μ : Measure X} {V : X → W} (hV : MemLp V 2 μ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hD : MeasurableSet D)
    (hN : ∀ x, (I.filter fun i ↦ x ∈ S i).card ≤ N) :
    (∑ i ∈ I, ∫ x in S i ∩ D, ‖V x‖ ^ 2 ∂μ) ≤
      (N : ℝ) * ∫ x in D, ‖V x‖ ^ 2 ∂μ := by
  classical
  let e : X → ℝ := fun x ↦ ‖V x‖ ^ 2
  have hE : Integrable e μ := hV.integrable_norm_pow (by decide)
  have hrect (x : X) :
      ∑ i ∈ I, (S i ∩ D).indicator e x ≤ (N : ℝ) * D.indicator e x := by
    by_cases hx : x ∈ D
    · have hS' : (∑ i ∈ I, (S i ∩ D).indicator e x) =
          ∑ i ∈ I.filter (fun i ↦ x ∈ S i), e x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x ∈ S i
        · simp [hi, hx]
        · simp [hi]
      rw [hS', indicator_of_mem hx, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN x) (sq_nonneg _)
    · simp [hx]
  have heI : ∀ i ∈ I, Integrable ((S i ∩ D).indicator e) μ :=
    fun i hi ↦ hE.indicator ((hS i hi).inter hD)
  have hEq :
      (∑ i ∈ I, ∫ x in S i ∩ D, e x ∂μ) =
        ∑ i ∈ I, ∫ x, (S i ∩ D).indicator e x ∂μ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator ((hS i hi).inter hD)]
  change (∑ i ∈ I, ∫ x in S i ∩ D, e x ∂μ) ≤ _
  rw [hEq, ← integral_finsetSum I heI, ← integral_indicator hD, ← integral_const_mul]
  exact integral_mono (integrable_finsetSum I heI) ((hE.indicator hD).const_mul _) hrect

end

end YauGap.Rotation
