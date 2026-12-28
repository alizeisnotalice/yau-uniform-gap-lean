module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped BigOperators Matrix

namespace YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Entrywise directional derivative of a real square matrix-valued family. -/
def matrixDirectionalDerivative (A : F → Matrix (Fin n) (Fin n) ℝ) (x u : F) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => fderiv ℝ (fun y => A y i j) x u)

/-- Differentiate the determinant by differentiating one column at a time.
This identity covers singular matrices as well. -/
theorem fderiv_det_apply_eq_sum_updateCol
    {A : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (u : F) :
    fderiv ℝ (fun y => (A y).det) x u =
      ∑ j, ((A x).updateCol j (fun i => matrixDirectionalDerivative A x u i j)).det := by
  let ε (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let p (σ : Equiv.Perm (Fin n)) (y : F) := ∏ j, A y (σ j) j
  let c (σ : Equiv.Perm (Fin n)) (j : Fin n) := ∏ i ∈ Finset.univ.erase j, A x (σ i) i
  let D (σ : Equiv.Perm (Fin n)) (j : Fin n) := fderiv ℝ (fun y => A y (σ j) j) x
  have hp (σ : Equiv.Perm (Fin n)) :
      HasFDerivAt (p σ) (∑ j, c σ j • D σ j) x :=
    HasFDerivAt.finsetProd (fun j _ => (hA (σ j) j).hasFDerivAt)
  have hD : HasFDerivAt (fun y => (A y).det) (∑ σ, ε σ • ∑ j, c σ j • D σ j) x := by
    simp_rw [Matrix.det_apply']
    exact HasFDerivAt.fun_sum (fun σ _ => (hp σ).const_mul (ε σ))
  have heval (σ : Equiv.Perm (Fin n)) :
      (ε σ • ∑ j, c σ j • D σ j) u = ε σ * ∑ j, c σ j * D σ j u := by
    change ε σ * (∑ j, c σ j • D σ j) u = _
    rw [sum_apply]
    rfl
  calc
    fderiv ℝ (fun y => (A y).det) x u = ∑ σ, ε σ * ∑ j, c σ j * D σ j u := by
      rw [hD.fderiv, sum_apply]
      simp only [heval]
    _ = ∑ j, ∑ σ, ε σ * (c σ j * D σ j u) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      let z (i : Fin n) :=
        (A x).updateCol j (fun k => matrixDirectionalDerivative A x u k j) (σ i) i
      change c σ j * D σ j u = ∏ i, z i
      rw [← Finset.prod_erase_mul Finset.univ z (Finset.mem_univ j)]
      have hzj : z j = D σ j u := by
        simp [z, matrixDirectionalDerivative, D]
      rw [hzj]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm

theorem fderiv_det_apply_eq_trace_adjugate
    {A : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (u : F) :
    fderiv ℝ (fun y => (A y).det) x u =
      ((A x).adjugate * matrixDirectionalDerivative A x u).trace := by
  rw [fderiv_det_apply_eq_sum_updateCol hA, Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- Jacobi's formula for an invertible real matrix of differentiable functions. -/
theorem fderiv_det_apply_eq_det_mul_trace_inv
    {A : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hdet : (A x).det ≠ 0) (u : F) :
    fderiv ℝ (fun y => (A y).det) x u =
      (A x).det * ((A x)⁻¹ * matrixDirectionalDerivative A x u).trace := by
  have hAdj : (A x).det • (A x)⁻¹ = (A x).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [fderiv_det_apply_eq_trace_adjugate hA, ← hAdj, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

end

end YauGap.Geometry
