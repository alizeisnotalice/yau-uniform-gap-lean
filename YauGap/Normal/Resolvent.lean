module

public import YauGap.Normal.CompactBasis
public import YauGap.Regularity.Perturbation

/-! # Resolvents of the positive normal frequencies

On the orthogonal complement of the constants write T for the inverse
of the normal operator. The regularized flux q solves (T + s I) q = x.
Its potential T q and its scaled flux s q are the two filters.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Set InnerProductSpace ContinuousLinearMap

namespace YauGap.Normal.PositiveCompact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem nonnegative (T : PositiveCompact H) (u : H) : 0 ≤ ⟪u,T.op u⟫_ℝ := by
  by_cases hu : u = 0
  · simp [hu]
  exact (T.positive u hu).le

def shifted (T : PositiveCompact H) (s : ℝ) : H →L[ℝ] H :=
  T.op + s • ContinuousLinearMap.id ℝ H

@[simp] theorem shifted_apply (T : PositiveCompact H) (s : ℝ) (u : H) :
    T.shifted s u = T.op u + s • u := rfl

theorem invertible_shifted (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    (T.shifted s).IsInvertible := by
  let B := (innerSL ℝ).comp (T.shifted s)
  have hc : IsCoercive B := by
    refine ⟨s, hs, fun u => ?_⟩
    change s * ‖u‖ * ‖u‖ ≤ ⟪T.shifted s u,u⟫_ℝ
    rw [shifted_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_assoc, ← pow_two, real_inner_comm]
    exact le_add_of_nonneg_left (T.nonnegative u)
  refine ⟨hc.continuousLinearEquivOfBilin, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  exact hc.continuousLinearEquivOfBilin_apply x y

def flux (T : PositiveCompact H) (s : ℝ) : H →L[ℝ] H := (T.shifted s).inverse

def P (T : PositiveCompact H) (s : ℝ) : H →L[ℝ] H := T.op.comp (T.flux s)

def R (T : PositiveCompact H) (s : ℝ) : H →L[ℝ] H := s • T.flux s

theorem flux_iff (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (x y : H) :
    T.flux s x = y ↔ x = T.op y + s • y :=
  (T.invertible_shifted hs).inverse_apply_eq

theorem split (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (x : H) :
    T.P s x + T.R s x = x := ((T.flux_iff hs x _).mp rfl).symm

theorem cross (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (x : H) :
    0 ≤ ⟪T.P s x,T.R s x⟫_ℝ := by
  change 0 ≤ ⟪T.op (T.flux s x),s • T.flux s x⟫_ℝ
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_nonneg hs.le (T.nonnegative _)

theorem norm_split (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (x : H) :
    ‖T.P s x‖ ^ 2 + ‖T.R s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  conv_rhs => rw [← T.split hs x, norm_add_sq_real]
  linarith only [T.cross hs x]

theorem reflection_contract (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (x : H) :
    ‖T.P s x - T.R s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real]
  linarith only [T.norm_split hs x, T.cross hs x]

theorem smooth_flux (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ T.flux s := by
  have h : ContDiffAt ℝ ∞ T.shifted s :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact (T.invertible_shifted hs).contDiffAt_map_inverse.comp s h

theorem smooth_P (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ T.P s := contDiffAt_const.clm_comp (T.smooth_flux hs)

theorem smooth_R (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ T.R s := contDiffAt_id.smul (T.smooth_flux hs)

theorem flux_basis (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (i : T.SpectralIndex) :
    T.flux s (T.spectralBasis i) = (i.1 + s)⁻¹ • T.spectralBasis i := by
  rw [T.flux_iff hs, map_smul, op_spectralBasis, smul_comm s _,
    ← smul_add, ← add_smul, inv_smul_smul₀ (add_pos (T.spectralValue_pos i) hs).ne']

theorem P_basis (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (i : T.SpectralIndex) :
    T.P s (T.spectralBasis i) = (i.1 / (i.1 + s)) • T.spectralBasis i := by
  rw [P, comp_apply, T.flux_basis hs, map_smul, op_spectralBasis, smul_smul,
    mul_comm, ← div_eq_mul_inv]

theorem R_basis (T : PositiveCompact H) {s : ℝ} (hs : 0 < s) (i : T.SpectralIndex) :
    T.R s (T.spectralBasis i) = (s / (i.1 + s)) • T.spectralBasis i := by
  rw [R, smul_apply, T.flux_basis hs, smul_smul, ← div_eq_mul_inv]

end YauGap.Normal.PositiveCompact
