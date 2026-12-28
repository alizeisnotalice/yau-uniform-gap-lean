module
public import YauGap.Rotation.RootWedgeTransport
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual linear representation of wedge with v, with the same squared
norm as the exterior product. The zero-gradient case is totalized at zero. -/
def rootWedgeLinear (v:F) : F →L[ℝ] F :=
  ‖v‖ • ContinuousLinearMap.id ℝ F - (1/‖v‖:ℝ) • (innerSL ℝ v).smulRight v

theorem root_wedge_linear_apply (v u:F) : rootWedgeLinear v u =
    ‖v‖ • u - (⟪v,u⟫_ℝ/‖v‖) • v := by
  simp [rootWedgeLinear,ContinuousLinearMap.smulRight_apply,smul_smul,div_eq_mul_inv,mul_comm]

theorem root_wedge_linear_norm_sq (v u:F) : ‖rootWedgeLinear v u‖^2 = rootWedgeSquared u v := by
  rw [root_wedge_linear_apply,rootWedgeSquared]
  by_cases hv:v=0
  · simp [hv]
  · have hvn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
    rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm u v]
    field_simp [hvn] <;> ring

/-- Cauchy in the genuine wedge linear image of the Bochner integral,
not a formal scalar model for the vector integral. -/
theorem root_wedge_integral_norm_le {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
    (v:F) (g:Y→F) (hG:Integrable g μ) :
    ‖rootWedgeLinear v (∫ y,g y∂μ)‖ ≤ ∫ y, ‖rootWedgeLinear v (g y)‖∂μ := by
  rw [←(rootWedgeLinear v).integral_comp_comm hG]
  exact norm_integral_le_integral_norm _

/-- The true square of the exterior-product norm is nonnegative, so its
ENNReal conversion equals the actual squared projected norm. -/
theorem root_wedge_squared_ofReal (v u:F) : ENNReal.ofReal (rootWedgeSquared u v) =
    (ENNReal.ofReal ‖rootWedgeLinear v u‖)^2 := by
  rw [←root_wedge_linear_norm_sq v u, ENNReal.ofReal_pow (norm_nonneg _) ]

end YauGap.Rotation
