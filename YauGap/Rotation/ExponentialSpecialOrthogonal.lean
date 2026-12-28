module

public import YauGap.Rotation.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

open NormedSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- The matrix in an orthonormal frame of a real inner-product preserving operator. -/
theorem toMatrix_mem_orthogonal_of_inner_preserving (b : OrthonormalBasis ι ℝ F)
    (U : F →L[ℝ] F) (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ) :
    U.toLinearMap.toMatrix b.toBasis b.toBasis ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  calc
    _ = ∑ k, ⟪U (b i), b k⟫_ℝ * ⟪b k, U (b j)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun a : ℝ ↦ a * ⟪b k, U (b j)⟫_ℝ) (real_inner_comm _ _)
    _ = ⟪U (b i), U (b j)⟫_ℝ := b.sum_inner_mul_inner _ _
    _ = _ := by
      rw [hU, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]

private theorem det_exp_skew_eq_one_or_neg_one {A : F →L[ℝ] F} (hA : star A = -A) :
    LinearMap.det (exp A).toLinearMap = 1 ∨ LinearMap.det (exp A).toLinearMap = -1 := by
  let b := stdOrthonormalBasis ℝ F
  rw [← LinearMap.det_toMatrix b.toBasis]
  exact Unitary.mem_iff_eq_one_or_eq_neg_one.mp
    (Matrix.det_of_mem_unitary (toMatrix_mem_orthogonal_of_inner_preserving b _ (inner_exp_skew hA)))

/-- Exponentials of real skew endomorphisms have determinant one. -/
theorem det_exp_skew_eq_one {A : F →L[ℝ] F} (hA : star A = -A) :
    LinearMap.det (exp A).toLinearMap = 1 := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  let B := (1 / 2 : ℝ) • A
  have hB : star B = -B := by
    change star ((1 / 2 : ℝ) • A) = -((1 / 2 : ℝ) • A)
    rw [star_smul, star_trivial, hA, smul_neg]
  have hsum : B + B = A := by
    change (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A
    rw [← add_smul]
    norm_num
  have he : exp A = exp B * exp B := by rw [← hsum, exp_add_of_commute (Commute.refl B)]
  rw [he]
  change LinearMap.det ((exp B).toLinearMap * (exp B).toLinearMap) = _
  rw [map_mul]
  rcases det_exp_skew_eq_one_or_neg_one hB with h | h <;> simp [h]

/-- The operator exponential used in the angular estimates is an element of `SO`. -/
theorem exp_toMatrix_mem_specialOrthogonal (b : OrthonormalBasis ι ℝ F)
    {A : F →L[ℝ] F} (hA : star A = -A) :
    (exp A).toLinearMap.toMatrix b.toBasis b.toBasis ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨toMatrix_mem_orthogonal_of_inner_preserving b _ (inner_exp_skew hA), ?_⟩
  rw [LinearMap.det_toMatrix, det_exp_skew_eq_one hA]

end

end YauGap.Rotation
