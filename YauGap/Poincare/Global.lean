module

public import YauGap.Poincare.Variance
public import YauGap.Poincare.Propagation
import Mathlib.Tactic.Positivity

/-! # From local pair inequalities to a global Poincaré inequality -/

@[expose] public noncomputable section

namespace YauGap.Poincare

open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

/-- The energy and the test class may depend on the underlying surface. Positivity
of the mass of open sets is relative to the support, including in the propagation step. -/
theorem global_of_local_pair
    (hc : IsCompact K) (hk : IsConnected K)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K)
    (hpos : ∀ O, IsOpen O → (K ∩ O).Nonempty → 0 < μ.real O)
    (F : (X → ℝ) → Prop) (energy : (X → ℝ) → ℝ)
    (hi : ∀ f, F f → Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ)
    (he : ∀ f, F f → 0 ≤ energy f)
    (hloc : ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f, F f → (∫ y in O, ∫ z in O, (f y - f z)^2 ∂μ ∂μ) ≤ C * energy f) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, F f → (∫ x, f x ∂μ) = 0 →
      (∫ x, f x ^ 2 ∂μ) ≤ C * energy f := by
  let pair (S : Set X) := ∃ C : ℝ, 0 < C ∧ ∀ f, F f →
    (∫ y in S, ∫ z in S, (f y - f z)^2 ∂μ ∂μ) ≤ C * energy f
  obtain ⟨x₀, hx₀⟩ := hk.nonempty
  obtain ⟨A, hoA, hxA, C₀, hC₀, hpair₀⟩ := hloc x₀ hx₀
  have hmA := hpos A hoA ⟨x₀, hx₀, hxA⟩
  let a := center μ A
  let good (S : Set X) := ∃ C : ℝ, 0 < C ∧ ∀ f, F f → errorSq μ S f (a f) ≤ C * energy f
  have hbase : good A := by
    refine ⟨C₀ / μ.real A, div_pos hC₀ hmA, fun f hf => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hmA, mul_comm _ (μ.real A)]
    exact (mass_mul_variance_le (hi f hf).1 (hi f hf).2 hmA).trans (hpair₀ f hf)
  have hempty : good ∅ := by
    refine ⟨1, one_pos, fun f hf => ?_⟩
    simpa only [errorSq, setIntegral_empty, one_mul] using he f hf
  have hunion : ∀ S T, IsOpen S → IsOpen T → good S → good T → good (S ∪ T) := by
    rintro S T _ hoT ⟨C, hC, hS⟩ ⟨B, hB, hT⟩
    refine ⟨C+B, add_pos hC hB, fun f hf => ?_⟩
    rw [add_mul]
    exact (errorSq_union_le (hi f hf).1 (hi f hf).2 S hoT.measurableSet _).trans
      (add_le_add (hS f hf) (hT f hf))
  have hstep : ∀ S T, IsOpen S → IsOpen T → pair S → good T →
      (K ∩ (S ∩ T)).Nonempty → good S := by
    rintro S T hoS hoT ⟨C, hC, hS⟩ ⟨B, hB, hT⟩ hD
    have hmass := hpos (S ∩ T) (hoS.inter hoT) hD
    have hmS : 0 ≤ μ.real S := measureReal_nonneg
    refine ⟨(2 * C + 2 * μ.real S * B) / μ.real (S ∩ T), by positivity, fun f hf => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hmass, mul_comm _ (μ.real (S ∩ T))]
    refine (overlap_error_le (hi f hf).1 (hi f hf).2 inter_subset_left inter_subset_right (a f)).trans ?_
    rw [add_mul, mul_assoc 2 C, mul_assoc (2 * μ.real S) B]
    exact add_le_add (mul_le_mul_of_nonneg_left (hS f hf) (by norm_num))
      (mul_le_mul_of_nonneg_left (hT f hf) (by positivity))
  obtain ⟨U, _, hKU, C, hC, hU⟩ := propagate_on_compact hc hk good pair hempty hunion
    ⟨A, hoA, ⟨x₀, hx₀, hxA⟩, hbase⟩ hloc hstep
  refine ⟨C, hC, fun f hf hmean => ?_⟩
  have ha : ∀ᵐ x ∂μ, x ∈ U := hsupp.mono (fun _ h => hKU h)
  refine le_trans ?_ (hU f hf)
  have heq : errorSq μ U f (a f) = errorSq μ univ f (a f) := by
    unfold errorSq
    rw [setIntegral_univ, ← integral_eq_setIntegral ha]
  rw [heq, errorSq_eq (hi f hf).1 (hi f hf).2, setIntegral_univ, setIntegral_univ, hmean,
    mul_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

end YauGap.Poincare
