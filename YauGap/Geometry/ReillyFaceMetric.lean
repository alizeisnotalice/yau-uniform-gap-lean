module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- Metric on a coordinate face, formed by dropping its fixed coordinate. -/
def coordinateFaceMetric (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  g.submatrix i.succAbove i.succAbove

theorem inv_diag_eq_coordinateFace_det_div
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    g⁻¹ i i = (coordinateFaceMetric g i).det / g.det := by
  have hs : (-1 : ℝ) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix, hs, one_mul, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem coordinateFace_det_pos {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hg : g.PosDef) (i : Fin (n + 1)) : 0 < (coordinateFaceMetric g i).det :=
  (hg.submatrix Fin.succAbove_right_injective).det_pos

theorem inv_diag_pos_of_posDef {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hg : g.PosDef) (i : Fin (n + 1)) : 0 < g⁻¹ i i := by
  rw [inv_diag_eq_coordinateFace_det_div]
  exact div_pos (coordinateFace_det_pos hg i) hg.det_pos

/-- The induced density on a coordinate face is the volume density times the norm
of the conormal covector. -/
theorem coordinateFace_density_eq {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hg : g.PosDef) (i : Fin (n + 1)) :
    Real.sqrt (coordinateFaceMetric g i).det = Real.sqrt g.det * Real.sqrt (g⁻¹ i i) := by
  rw [← Real.sqrt_mul hg.det_pos.le, inv_diag_eq_coordinateFace_det_div]
  congr 1
  field_simp [hg.det_pos.ne']

/-- The geometric unit-normal component, multiplied by face area density,
matches the coordinate component multiplied by the volume density. The sign of the
outward face can be incorporated into the coordinate component `c`. -/
theorem coordinateFace_normalFlux_weight {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hg : g.PosDef) (i : Fin (n + 1)) (c : ℝ) :
    (c / Real.sqrt (g⁻¹ i i)) * Real.sqrt (coordinateFaceMetric g i).det =
      c * Real.sqrt g.det := by
  rw [coordinateFace_density_eq hg i]
  field_simp [Real.sqrt_ne_zero'.mpr (inv_diag_pos_of_posDef hg i)]

end

end YauGap.Geometry
