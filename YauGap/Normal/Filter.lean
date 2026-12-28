module

public import YauGap.Normal.SmoothGraph
public import YauGap.Robin.Smooth
public import YauGap.Spectral.Quadratic

/-! # Normal resolvents on the centered smooth graph -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} {s : ℝ}

theorem lift_P (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    ∃ y : testSpace hM, embed hM y = (inverseNormal hM).P s (embed hM x) := by
  obtain ⟨a,ha,hx⟩ := represent hM x
  have he : surfaceL2 hM a ha.continuous = (embed hM x).val := by
    change _ = x.val.fst
    rw [hx, smoothPair_fst]
  obtain ⟨f,hf,hf'⟩ := smooth_P_of_smooth hM hn hs ha (embed hM x) he
  exact realize hM _ hf hf'

def liftVal (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :=
  (lift_P hM hn hs x).choose

theorem liftVal_spec (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    embed hM (liftVal hM hn hs x) = (inverseNormal hM).P s (embed hM x) :=
  (lift_P hM hn hs x).choose_spec

def liftPositive (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) :
    testSpace hM →ₗ[ℝ] testSpace hM where
  toFun := liftVal hM hn hs
  map_add' x y := by
    apply embed_injective hM
    simp only [map_add, liftVal_spec]
  map_smul' c x := by
    apply embed_injective hM
    simp only [RingHom.id_apply, map_smul, liftVal_spec]

def P (hM : Hypersurface M) (hn : 0 < n) (s : ℝ) : testSpace hM →ₗ[ℝ] testSpace hM :=
  if hs : 0 < s then liftPositive hM hn hs else 0

def R (hM : Hypersurface M) (hn : 0 < n) (s : ℝ) : testSpace hM →ₗ[ℝ] testSpace hM :=
  LinearMap.id - P hM hn s

theorem embed_P (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    embed hM (P hM hn s x) = (inverseNormal hM).P s (embed hM x) := by
  rw [P, dite_eq_left hs]
  exact (lift_P hM hn hs x).choose_spec

theorem P_add_R (hM : Hypersurface M) (hn : 0 < n) (s : ℝ) (x : testSpace hM) :
    P hM hn s x + R hM hn s x = x :=
  add_sub_cancel _ _

theorem embed_R (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    embed hM (R hM hn s x) = (inverseNormal hM).R s (embed hM x) := by
  apply add_left_cancel (a := embed hM (P hM hn s x))
  rw [← map_add, P_add_R, embed_P hM hn hs, (inverseNormal hM).split hs]

theorem B_cross (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    0 ≤ B hM (P hM hn s x) (R hM hn s x) := by
  let y := s⁻¹ • R hM hn s x
  have he : embed hM y = (inverseNormal hM).flux s (embed hM x) := by
    unfold y
    rw [map_smul, embed_R hM hn hs]
    change s⁻¹ • s • (inverseNormal hM).flux s (embed hM x) = _
    rw [inv_smul_smul₀ hs.ne']
  have hp : IsNormalPair hM (embed hM (P hM hn s x)).val (embed hM y).val := by
    rw [he, embed_P hM hn hs]
    exact N_resolvent hM s (embed hM x)
  have h := mul_nonneg hs.le (B_normal_nonneg hM hn _ _ hp)
  rw [← smul_eq_mul, ← map_smul, show s • y = R hM hn s x from smul_inv_smul₀ hs.ne' _] at h
  exact h

theorem B_contract (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    B hM (P hM hn s x) (P hM hn s x) ≤ B hM x x ∧
      B hM (R hM hn s x) (R hM hn s x) ≤ B hM x x :=
  Spectral.resolvent_defect_contract (B hM).toBilinForm (B_symm hM) (B_nonneg hM hn)
    (P hM hn s) (R hM hn s) (P_add_R hM hn s) (B_cross hM hn hs) x

theorem H1_contract (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s) (x : testSpace hM) :
    ‖P hM hn s x‖ ≤ ‖x‖ ∧ ‖R hM hn s x‖ ≤ ‖x‖ := by
  have hbn := B_contract hM hn hs x
  have hnrm := (inverseNormal hM).norm_split hs (embed hM x)
  rw [← embed_P hM hn hs, ← embed_R hM hn hs] at hnrm
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [B_norm hM, B_norm hM x]
    exact add_le_add hbn.1 (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hnrm) (by positivity))
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [B_norm hM, B_norm hM x]
    exact add_le_add hbn.2 (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hnrm) (by positivity))

end YauGap.Normal
