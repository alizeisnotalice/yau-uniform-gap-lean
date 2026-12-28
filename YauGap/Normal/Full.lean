module

public import YauGap.Normal.Operator

/-! # Normal resolvent and reflection, including the constant mode -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) {s : ℝ}

def fullFlux (s : ℝ) : ScalarL2 M →L[ℝ] ScalarL2 M :=
  (centered hM).subtypeL.comp (((inverseNormal hM).flux s).comp
    (centered hM).orthogonalProjectionOnto)

def fullR (s : ℝ) := s • fullFlux hM s

def fullP (s : ℝ) := ContinuousLinearMap.id ℝ (ScalarL2 M) - fullR hM s

def reflection (s : ℝ) := (2 : ℝ) • fullP hM s - ContinuousLinearMap.id ℝ (ScalarL2 M)

theorem full_split (s : ℝ) (x : ScalarL2 M) : fullP hM s x + fullR hM s x = x :=
  sub_add_cancel x _

theorem fullP_graph (hs : 0 < s) (x : ScalarL2 M) :
    IsNormalPair hM (fullP hM s x) (fullFlux hM s x) := by
  let T := inverseNormal hM
  let π := (centered hM).orthogonalProjectionOnto
  let q := T.flux s (π x)
  refine ⟨q,rfl,?_⟩
  change T.P s (π x) = π (x - (T.R s (π x)).val)
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact eq_sub_of_add_eq (T.split hs _)

theorem fullP_centered (hs : 0 < s) (x : centered hM) :
    fullP hM s x.val = ((inverseNormal hM).P s x).val := by
  change x.val - ((inverseNormal hM).R s
    ((centered hM).orthogonalProjectionOnto x.val)).val = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact congrArg Subtype.val (eq_sub_of_add_eq ((inverseNormal hM).split hs x)).symm

theorem reflection_centered (hs : 0 < s) (x : centered hM) :
    reflection hM s x.val = ((2 : ℝ) • (inverseNormal hM).P s x - x).val := by
  change (2 : ℝ) • fullP hM s x.val - x.val = _
  rw [fullP_centered hM hs]
  rfl

theorem fullP_constant (s c : ℝ) : fullP hM s (c • surfaceOneL2 hM) = c • surfaceOneL2 hM := by
  have he := (projection_zero hM (c • surfaceOneL2 hM)).mpr ⟨c,rfl⟩
  change c • surfaceOneL2 hM - s • (centered hM).subtypeL
    ((inverseNormal hM).flux s ((centered hM).orthogonalProjectionOnto (c • surfaceOneL2 hM))) = _
  rw [he, map_zero, map_zero, smul_zero, sub_zero]


theorem full_cross (hs : 0 < s) (x : ScalarL2 M) :
    0 ≤ ⟪fullP hM s x,fullR hM s x⟫_ℝ := by
  change 0 ≤ ⟪fullP hM s x,s • fullFlux hM s x⟫_ℝ
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_nonneg hs.le (Reciprocal.nonnegative _ _ (fullP_graph hM hs x))

theorem full_norm_split (hs : 0 < s) (x : ScalarL2 M) :
    ‖fullP hM s x‖ ^ 2 + ‖fullR hM s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  conv_rhs => rw [← full_split hM s x, norm_add_sq_real]
  linarith only [full_cross hM hs x]

theorem fullP_contract (hs : 0 < s) (x : ScalarL2 M) : ‖fullP hM s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (full_norm_split hM hs x)

theorem reflection_contract (hs : 0 < s) (x : ScalarL2 M) : ‖reflection hM s x‖ ≤ ‖x‖ := by
  have he : reflection hM s x = fullP hM s x - fullR hM s x := by
    change (2 : ℝ) • fullP hM s x - x = _
    rw [two_smul]
    conv_lhs => rhs; rw [← full_split hM s x]
    abel
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,norm_sub_sq_real]
  linarith only [full_norm_split hM hs x,full_cross hM hs x]

theorem fullP_symmetric (hs : 0 < s) (x y : ScalarL2 M) :
    ⟪fullP hM s x,y⟫_ℝ = ⟪x,fullP hM s y⟫_ℝ := by
  have he := (Reciprocal.duality _ _ _ _).mp (fullP_graph hM hs x)
    _ _ (fullP_graph hM hs y)
  conv_lhs => rhs; rw [← full_split hM s y]
  conv_rhs => lhs; rw [← full_split hM s x]
  change ⟪_,_ + s • fullFlux hM s y⟫_ℝ = ⟪_ + s • fullFlux hM s x,_⟫_ℝ
  rw [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, he]

end YauGap.Normal
