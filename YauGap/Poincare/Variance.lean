module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Oscillation and variance over sets of finite measure

No topological regularity of the measure is needed for the oscillation
estimates. In particular the overlap estimate uses its actual mass. -/

@[expose] public noncomputable section

namespace YauGap.Poincare

open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : X → ℝ} {S T D : Set X}

/-- Unnormalized square error for fitting a constant on a set. -/
def errorSq (μ : Measure X) (S : Set X) (f : X → ℝ) (c : ℝ) : ℝ :=
  ∫ x in S, (f x - c)^2 ∂μ

/-- Average on a set. It will only be used as a center on sets of positive mass. -/
def center (μ : Measure X) (S : Set X) (f : X → ℝ) : ℝ :=
  (∫ x in S, f x ∂μ) / μ.real S

theorem integrable_error (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (c : ℝ) : Integrable (fun x => (f x - c)^2) μ := by
  have h := (hf₂.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))
  apply h.congr
  exact Eventually.of_forall fun x => by
    change (f x)^2 - 2 * c * f x + c ^ 2 = (f x - c)^2
    ring

theorem errorSq_eq (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (S : Set X) (c : ℝ) :
    errorSq μ S f c =
      (∫ x in S, (f x)^2 ∂μ) - 2 * c * (∫ x in S, f x ∂μ) + μ.real S * c^2 := by
  have hi : IntegrableOn f S μ := hf.integrableOn
  have hi₂ : IntegrableOn (fun x => f x ^ 2) S μ := hf₂.integrableOn
  unfold errorSq
  simp_rw [show ∀ x, (f x - c)^2 = (f x)^2 - 2 * c * f x + c^2 from fun x => by ring]
  have hsub : IntegrableOn (fun x => (f x)^2 - 2 * c * f x) S μ := hi₂.sub (hi.const_mul (2*c))
  rw [integral_add hsub (integrable_const _),
    integral_sub hi₂ (hi.const_mul (2*c)), integral_const_mul, setIntegral_const, smul_eq_mul]

omit [IsFiniteMeasure μ] in
theorem center_mul (hS : 0 < μ.real S) (f : X → ℝ) :
    center μ S f * μ.real S = (∫ x in S, f x ∂μ) :=
  div_mul_cancel₀ _ hS.ne'

theorem errorSq_center_add (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hS : 0 < μ.real S) (c : ℝ) :
    errorSq μ S f (center μ S f) + μ.real S * (center μ S f - c)^2 = errorSq μ S f c := by
  rw [errorSq_eq hf hf₂, errorSq_eq hf hf₂, ← center_mul hS f]
  ring

theorem errorSq_center_le (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hS : 0 < μ.real S) (c : ℝ) :
    errorSq μ S f (center μ S f) ≤ errorSq μ S f c :=
  (le_add_of_nonneg_right (mul_nonneg hS.le (sq_nonneg _))).trans_eq
    (errorSq_center_add hf hf₂ hS c)

theorem integrable_moving_error (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (S : Set X) :
    Integrable (fun y => errorSq μ S f (f y)) μ := by
  simp_rw [errorSq_eq hf hf₂]
  exact ((integrable_const _).sub ((hf.const_mul _).mul_const _)).add (hf₂.const_mul _)

theorem moving_error_eq (μ : Measure X) (S : Set X) (f : X → ℝ) (y : X) :
    errorSq μ S f (f y) = ∫ z in S, (f y - f z)^2 ∂μ := by
  unfold errorSq
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The pairwise integral controls the variance with the correct factor of the mass. -/
theorem mass_mul_variance_le (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hS : 0 < μ.real S) :
    μ.real S * errorSq μ S f (center μ S f) ≤
      (∫ y in S, ∫ z in S, (f y - f z)^2 ∂μ ∂μ) := by
  simp_rw [← moving_error_eq]
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_mono (integrable_const _) (integrable_moving_error hf hf₂ S).integrableOn
    (fun _ => errorSq_center_le hf hf₂ hS _)

theorem errorSq_mono (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hST : S ⊆ T) (c : ℝ) : errorSq μ S f c ≤ errorSq μ T f c :=
  setIntegral_mono_set (integrable_error hf hf₂ c).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hST)

theorem errorSq_union_le (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (S : Set X) (hT : MeasurableSet T) (c : ℝ) :
    errorSq μ (S ∪ T) f c ≤ errorSq μ S f c + errorSq μ T f c := by
  have hi := integrable_error hf hf₂ c
  have hu : S ∪ T = (S \ T) ∪ T := by ext; simp
  rw [hu]
  unfold errorSq
  rw [setIntegral_union disjoint_sdiff_left hT hi.integrableOn hi.integrableOn]
  exact add_le_add_left (errorSq_mono hf hf₂ sdiff_subset c) _

/-- An error estimate on the neighboring set is transferred through an overlap.
The same center can be kept while moving across a connected cover. -/
theorem overlap_error_le (hf : Integrable f μ) (hf₂ : Integrable (fun x => f x ^ 2) μ)
    (hDS : D ⊆ S) (hDT : D ⊆ T) (c : ℝ) :
    μ.real D * errorSq μ S f c ≤
      2 * (∫ y in S, ∫ z in S, (f y - f z)^2 ∂μ ∂μ) +
        2 * μ.real S * errorSq μ T f c := by
  have hstep (y : X) :
      errorSq μ S f c ≤ 2 * errorSq μ S f (f y) + 2 * μ.real S * (f y - c)^2 := by
    have h1 := (integrable_error hf hf₂ c).integrableOn (s := S)
    have h2 := (integrable_error hf hf₂ (f y)).integrableOn (s := S)
    calc
      _ ≤ ∫ z in S, 2 * (f z - f y)^2 + 2 * (f y - c)^2 ∂μ := by
        apply integral_mono h1 ((h2.const_mul 2).add (integrable_const _))
        intro z
        change (f z - c)^2 ≤ 2 * (f z - f y)^2 + 2 * (f y - c)^2
        nlinarith [sq_nonneg (f z - 2 * f y + c)]
      _ = _ := by
        rw [integral_add (h2.const_mul 2) (integrable_const _),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        unfold errorSq
        ring
  have hi := integrable_moving_error hf hf₂ S
  have hiD : IntegrableOn (fun y => errorSq μ S f (f y)) D μ := hi.integrableOn
  have hcD : IntegrableOn (fun y => (f y-c)^2) D μ := (integrable_error hf hf₂ c).integrableOn
  have hm : (∫ y in D, errorSq μ S f (f y) ∂μ) ≤ (∫ y in S, errorSq μ S f (f y) ∂μ) :=
    setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (Eventually.of_forall hDS)
  simp_rw [← moving_error_eq]
  calc
    _ = ∫ _ in D, errorSq μ S f c ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in D, 2 * errorSq μ S f (f y) + 2 * μ.real S * (f y - c)^2 ∂μ :=
      integral_mono (integrable_const _)
        ((hiD.const_mul 2).add (hcD.const_mul (2 * μ.real S))) hstep
    _ = 2 * (∫ y in D, errorSq μ S f (f y) ∂μ) + 2 * μ.real S * errorSq μ D f c := by
      rw [integral_add (hiD.const_mul 2) (hcD.const_mul (2 * μ.real S)),
        integral_const_mul, integral_const_mul]
      rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
      (mul_le_mul_of_nonneg_left (errorSq_mono hf hf₂ hDT c)
        (mul_nonneg (by norm_num) measureReal_nonneg))

end YauGap.Poincare
