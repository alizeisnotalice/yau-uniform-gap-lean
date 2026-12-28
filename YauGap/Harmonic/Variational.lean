module

public import YauGap.Regularity.Perturbation

@[expose] public noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap InnerProductSpace

namespace YauGap.Harmonic

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- The Dirichlet pairing associated with a bounded gradient operator. -/
def energyForm (A : H →L[ℝ] L) : H →L[ℝ] H →L[ℝ] ℝ :=
  Regularity.restrictedForm A (innerSL ℝ)

@[simp] theorem energyForm_apply (A : H →L[ℝ] L) (p q : H) :
    energyForm A p q = ⟪A p, A q⟫_ℝ := rfl

def variationForm (A : H →L[ℝ] L) (V : Submodule ℝ H) : V →L[ℝ] V →L[ℝ] ℝ :=
  Regularity.restrictedForm V.subtypeL (energyForm A)

@[simp] theorem variationForm_apply (A : H →L[ℝ] L) (V : Submodule ℝ H) (p q : V) :
    variationForm A V p q = ⟪A p.val, A q.val⟫_ℝ := rfl

theorem coercive_variationForm (A : H →L[ℝ] L) (V : Submodule ℝ H) {c : ℝ} (hc : 0 < c)
    (h : ∀ w : V, c * ‖w‖ ^ 2 ≤ ‖A w.val‖ ^ 2) : IsCoercive (variationForm A V) := by
  refine ⟨c, hc, fun w => ?_⟩
  rw [variationForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two]
  exact h w

def variationFunctional (A : H →L[ℝ] L) (V : Submodule ℝ H) : H →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ V H ℝ).flip V.subtypeL).comp (energyForm A)

/-- Subtract the Lax–Milgram correction in the zero-boundary subspace. -/
def variationalLift (A : H →L[ℝ] L) (V : Submodule ℝ H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - V.subtypeL.comp ((variationForm A V).inverse.comp
    (variationFunctional A V))

theorem variationalLift_sub_mem (A : H →L[ℝ] L) (V : Submodule ℝ H) (a : H) :
    variationalLift A V a - a ∈ V := by
  let w := (variationForm A V).inverse (variationFunctional A V a)
  change a - w.val - a ∈ V
  rw [show a - w.val - a = -w.val by abel]
  exact V.neg_mem w.property

theorem variationalLift_weak (A : H →L[ℝ] L) (V : Submodule ℝ H) [CompleteSpace V]
    (hc : IsCoercive (variationForm A V)) (a : H) (w : V) :
    ⟪A (variationalLift A V a), A w.val⟫_ℝ = 0 := by
  let q := (variationForm A V).inverse (variationFunctional A V a)
  have hEq : variationFunctional A V a = variationForm A V q :=
    (Regularity.invertible_of_coercive hc).inverse_apply_eq.mp rfl
  have hpair : ⟪A a, A w.val⟫_ℝ = ⟪A q.val, A w.val⟫_ℝ :=
    DFunLike.congr_fun hEq w
  change ⟪A (a - q.val), A w.val⟫_ℝ = 0
  rw [map_sub, inner_sub_left, hpair, sub_self]

/-- The squared Dirichlet energy splits into minimum energy and the energy of the
displacement from the minimizer, for any competitor with the same affine trace. -/
theorem variationalLift_energy_identity (A : H →L[ℝ] L) (V : Submodule ℝ H) [CompleteSpace V]
    (hc : IsCoercive (variationForm A V)) (a q : H) (hq : q - a ∈ V) :
    ‖A q‖ ^ 2 = ‖A (variationalLift A V a)‖ ^ 2 + ‖A (q - variationalLift A V a)‖ ^ 2 := by
  let p := variationalLift A V a
  have hw : q - p ∈ V := by
    rw [show q - p = (q - a) - (p - a) by abel]
    exact V.sub_mem hq (variationalLift_sub_mem A V a)
  have horth : ⟪A p, A (q - p)⟫_ℝ = 0 := variationalLift_weak A V hc a ⟨q - p, hw⟩
  calc
    ‖A q‖ ^ 2 = ‖A p + A (q - p)‖ ^ 2 := by rw [← map_add, add_sub_cancel]
    _ = _ := by rw [norm_add_sq_real, horth, mul_zero, add_zero]

theorem variationalLift_minimal (A : H →L[ℝ] L) (V : Submodule ℝ H) [CompleteSpace V]
    (hc : IsCoercive (variationForm A V)) (a q : H) (hq : q - a ∈ V) :
    ‖A (variationalLift A V a)‖ ^ 2 ≤ ‖A q‖ ^ 2 := by
  rw [variationalLift_energy_identity A V hc a q hq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem variationalLift_unique (A : H →L[ℝ] L) (V : Submodule ℝ H) [CompleteSpace V]
    (hc : IsCoercive (variationForm A V)) (a q : H) (hq : q - a ∈ V)
    (he : ‖A q‖ ^ 2 ≤ ‖A (variationalLift A V a)‖ ^ 2) : q = variationalLift A V a := by
  let p := variationalLift A V a
  have hw : q - p ∈ V := by
    rw [show q - p = (q - a) - (p - a) by abel]
    exact V.sub_mem hq (variationalLift_sub_mem A V a)
  have hzero : ‖A (q - p)‖ ^ 2 ≤ 0 := by
    have hidentity := variationalLift_energy_identity A V hc a q hq
    linarith
  obtain ⟨c, hc', hbound⟩ := hc
  have h := hbound ⟨q - p, hw⟩
  change c * ‖q - p‖ * ‖q - p‖ ≤ ⟪A (q - p), A (q - p)⟫_ℝ at h
  rw [mul_assoc, ← pow_two, real_inner_self_eq_norm_sq] at h
  have hz : ‖q - p‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (h.trans hzero) hc'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))

end YauGap.Harmonic
