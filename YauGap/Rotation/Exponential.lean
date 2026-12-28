module

public import YauGap.Rotation.Angular
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped InnerProductSpace
open NormedSpace

namespace YauGap.Rotation

noncomputable section

/-- A second-order exponential remainder bounded uniformly in a real Banach algebra. -/
theorem norm_exp_sub_one_sub_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (A : B) (hA : ‖A‖ ≤ 1 / 2) :
    ‖exp A - 1 - A‖ ≤ 2 * ‖A‖ ^ 2 := by
  let term (n : ℕ) : B := (((n.factorial : ℝ))⁻¹) • A ^ n
  have hs : Summable term := expSeries_summable' (𝕂 := ℝ) A
  have htail : exp A - 1 - A = ∑' n : ℕ, term (n + 2) := by
    rw [exp_eq_tsum ℝ]
    change (∑' n, term n) - 1 - A = _
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one]
    abel
  have hmaj (n : ℕ) : ‖term (n + 2)‖ ≤ (1 / 2 : ℝ) ^ n * ‖A‖ ^ 2 := by
    have hfact : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (n + 2))
    have hcoeff : ((n + 2).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfact
    calc
      _ = ((n + 2).factorial : ℝ)⁻¹ * ‖A ^ (n + 2)‖ := by
        change ‖(((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖A ^ (n + 2)‖ := mul_le_of_le_one_left (norm_nonneg _) hcoeff
      _ ≤ ‖A‖ ^ (n + 2) := norm_pow_le' _ (by omega)
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA n) (sq_nonneg _)
  have hsNorm : Summable fun n : ℕ ↦ ‖term (n + 2)‖ :=
    (summable_nat_add_iff 2).2 (norm_expSeries_summable' (𝕂 := ℝ) A)
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖A‖ ^ 2 :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right _
  calc
    ‖exp A - 1 - A‖ ≤ ∑' n : ℕ, ‖term (n + 2)‖ := by
      rw [htail]
      exact norm_tsum_le_tsum_norm hsNorm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖A‖ ^ 2 := hsNorm.tsum_le_tsum hmaj hgeom
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exponentiating a skew-adjoint endomorphism preserves the real inner product. -/
theorem inner_exp_skew {A : F →L[ℝ] F} (hA : star A = -A) (x y : F) :
    ⟪exp A x, exp A y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hu : exp A ∈ unitary (F →L[ℝ] F) :=
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hA)
  have hu' : star (exp A) * exp A = 1 := (Unitary.mem_iff.mp hu).1
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, (star (exp A) * exp A) y⟫_ℝ = _
  rw [hu']
  rfl

/-- Exponentiating an infinitesimal stabilizer fixes the base point. -/
theorem exp_apply_of_apply_eq_zero {A : F →L[ℝ] F} {y : F} (hA : A y = 0) :
    exp A y = y := by
  let term (n : ℕ) : F →L[ℝ] F := (((n.factorial : ℝ))⁻¹) • A ^ n
  let ev : (F →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F y
  have hterm (n : ℕ) : ev (term (n + 1)) = 0 := by
    change (((n + 1).factorial : ℝ)⁻¹) • (A ^ (n + 1)) y = 0
    rw [pow_succ]
    change (((n + 1).factorial : ℝ)⁻¹) • (A ^ n) (A y) = 0
    rw [hA, map_zero, smul_zero]
  rw [exp_eq_tsum ℝ]
  change ev (∑' n, term n) = y
  have hs : Summable term := expSeries_summable' (𝕂 := ℝ) A
  have he : Summable (fun n ↦ ev (term n)) := hs.map ev ev.continuous
  rw [ev.map_tsum hs, ← he.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, hterm, tsum_zero, add_zero]
  simp [ev, term]

/-- Projection of the exponential remainder onto a fixed normal complement. -/
def projectedExpRemainder (u z : F) (A : F →L[ℝ] F) : F :=
  perpComponent u ((exp A - 1 - A) z)

omit [CompleteSpace F] in
theorem perpComponent_exp (u z : F) (A : F →L[ℝ] F) :
    perpComponent u (exp A z) =
      perpComponent u z + perpComponent u (A z) + projectedExpRemainder u z A := by
  change perpComponent u (exp A z) =
    perpComponent u z + perpComponent u (A z) + perpComponent u (exp A z - z - A z)
  simp only [perpComponent, inner_sub_left, sub_smul]
  abel

theorem continuous_projectedExpRemainder (u z : F) :
    Continuous (projectedExpRemainder u z) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have h : Continuous fun A : F →L[ℝ] F ↦ (exp A - 1 - A) z :=
    ((exp_continuous.sub continuous_const).sub continuous_id).clm_apply continuous_const
  exact h.sub ((h.inner continuous_const).smul continuous_const)

theorem norm_projectedExpRemainder_le {u z : F} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (A : F →L[ℝ] F) (hA : ‖A‖ ≤ 1 / 2) :
    ‖projectedExpRemainder u z A‖ ≤ 2 * ‖A‖ ^ 2 := by
  calc
    _ ≤ ‖(exp A - 1 - A) z‖ := norm_perpComponent_le hu _
    _ ≤ ‖exp A - 1 - A‖ * ‖z‖ := (exp A - 1 - A).le_opNorm z
    _ ≤ _ := by rw [hz, mul_one]; exact norm_exp_sub_one_sub_le A hA

end

end YauGap.Rotation
