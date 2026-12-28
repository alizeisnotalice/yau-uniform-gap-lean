module

public import YauGap.Geometry.LocalImmersion
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open scoped Matrix
open Function

namespace YauGap.Geometry

noncomputable section

variable {m n p : ℕ}

/-- Coordinate matrix of a linear map between Euclidean chart spaces. -/
def euclideanCoordinateMatrix (A : LocalModel m →L[ℝ] LocalModel n) :
    Matrix (Fin n) (Fin m) ℝ :=
  A.toLinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem euclideanCoordinateMatrix_comp (A : LocalModel n →L[ℝ] LocalModel p)
    (B : LocalModel m →L[ℝ] LocalModel n) :
    euclideanCoordinateMatrix (A.comp B) = euclideanCoordinateMatrix A * euclideanCoordinateMatrix B := by
  unfold euclideanCoordinateMatrix
  exact LinearMap.toMatrix_comp _ _ _ A.toLinearMap B.toLinearMap

theorem localGram_eq_coordinateMatrix {X : LocalModel n → LocalAmbient n} (x : LocalModel n) :
    localGram X x = (euclideanCoordinateMatrix (fderiv ℝ X x))ᴴ *
      euclideanCoordinateMatrix (fderiv ℝ X x) := by
  have h := Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)
    (fun j => fderiv ℝ X x (coordinateVector j))
  have hm : Matrix.of (fun i j =>
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).repr (fderiv ℝ X x (coordinateVector j)) i) =
        euclideanCoordinateMatrix (fderiv ℝ X x) := by
    ext i j
    simp [euclideanCoordinateMatrix, LinearMap.toMatrix_apply]
  change localGram X x = _ at h
  dsimp only at h
  rw [hm] at h
  exact h

/-- Pullback of the induced Gram matrix by a change of parameters. -/
theorem localGram_comp {X : LocalModel n → LocalAmbient n} {Y : LocalModel n → LocalModel n}
    {x : LocalModel n} (hX : DifferentiableAt ℝ X (Y x)) (hY : DifferentiableAt ℝ Y x) :
    localGram (X ∘ Y) x =
      (euclideanCoordinateMatrix (fderiv ℝ Y x))ᴴ * localGram X (Y x) *
        euclideanCoordinateMatrix (fderiv ℝ Y x) := by
  rw [localGram_eq_coordinateMatrix x, localGram_eq_coordinateMatrix (Y x), fderiv_comp x hX hY,
    euclideanCoordinateMatrix_comp, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The area density in a regular parametrization with respect to parameter Lebesgue measure. -/
def chartAreaDensity (X : LocalModel n → LocalAmbient n) (x : LocalModel n) : ℝ :=
  Real.sqrt (localGram X x).det

theorem chartAreaDensity_pos {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (himm : Injective (fderiv ℝ X x)) : 0 < chartAreaDensity X x :=
  Real.sqrt_pos.2 (localGram_posDef himm).det_pos

/-- The induced density transforms by the absolute value of the coordinate Jacobian,
including orientation-reversing transitions. -/
theorem chartAreaDensity_comp {X : LocalModel n → LocalAmbient n} {Y : LocalModel n → LocalModel n}
    {x : LocalModel n} (hX : DifferentiableAt ℝ X (Y x)) (hY : DifferentiableAt ℝ Y x) :
    chartAreaDensity (X ∘ Y) x =
      |(euclideanCoordinateMatrix (fderiv ℝ Y x)).det| * chartAreaDensity X (Y x) := by
  let A := euclideanCoordinateMatrix (fderiv ℝ Y x)
  let g := localGram X (Y x)
  have hg : 0 ≤ g.det := (Matrix.posSemidef_gram ℝ _).det_nonneg
  have hdet : (Aᴴ * g * A).det = A.det ^ 2 * g.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    ring
  unfold chartAreaDensity
  rw [localGram_comp hX hY]
  change Real.sqrt (Aᴴ * g * A).det = |A.det| * Real.sqrt g.det
  rw [hdet, Real.sqrt_mul' _ hg, Real.sqrt_sq_eq_abs]

end

end YauGap.Geometry
