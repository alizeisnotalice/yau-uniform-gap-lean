module

public import YauGap.Rotation.ProjectorVariableActualVectorCoords

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Finite coordinate summation with genuine nonnegative integrals, valid
for any finite measure (including restricted physical surface measures). -/
theorem projectorVariable_vector_sum_measure (z:Fin (n+2) → V → ℝ)
    (hz:∀a,ContDiff ℝ ∞ (z a)) (μ:Measure V):
    (∫⁻ q,ENNReal.ofReal (‖projectorVariableCoordinateVector z q‖^2)∂μ)=
      ∑ a,∫⁻ q,ENNReal.ofReal (‖z a q‖^2)∂μ := by
  simp_rw [projectorVariable_coordinateVector_norm_sq]
  have hEq (q:V):ENNReal.ofReal (∑ a,(z a q)^2)=∑ a,ENNReal.ofReal (‖z a q‖^2):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    simp only [Real.norm_eq_abs,sq_abs]
  simp_rw [hEq]
  exact lintegral_finsetSum _ (fun a _=>(hz a).continuous.norm.pow 2 |>.measurable.ennreal_ofReal)

theorem projectorVariable_vector_derivative_measure (z:Fin (n+2) → V → ℝ)
    (hz:∀a,ContDiff ℝ ∞ (z a)) (μ:Measure V):
    (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ (projectorVariableCoordinateVector z) q‖^2)∂μ)≤
      ENNReal.ofReal (n+2:ℝ)*∑ a,∫⁻ q,ENNReal.ofReal (‖fderiv ℝ (z a) q‖^2)∂μ := by
  calc
    _≤∫⁻ q,ENNReal.ofReal ((n+2:ℝ)*∑ a,‖fderiv ℝ (z a) q‖^2)∂μ:=
      lintegral_mono fun q=>ENNReal.ofReal_le_ofReal (projectorVariable_coordinateVector_fderiv_sq hz q)
    _=_:=by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤(n+2:ℝ)),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum]
      exact fun a _=>((hz a).continuous_fderiv (by simp)).norm.pow 2 |>.measurable.ennreal_ofReal

theorem projectorVariable_vector_error_measure (z:Fin (n+2) → V → ℝ)
    (hz:∀a,ContDiff ℝ ∞ (z a)) {Y:V→V} (hY:ContDiff ℝ ∞ Y) (μ:Measure V)
    (hμ:∀ᵐ q∂μ,‖q‖=1):
    (∫⁻ q,ENNReal.ofReal (‖projectorVariableCoordinateVector z q-radialTangentField Y q‖^2)∂μ)=
      ∑ a,∫⁻ q,ENNReal.ofReal (‖z a q-tangentComponent Y a q‖^2)∂μ := by
  calc
    _=∫⁻ q,∑ a,ENNReal.ofReal (‖z a q-tangentComponent Y a q‖^2)∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [hμ] with q hq
      rw [projectorVariable_coordinateVector_error hq z,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
      simp only [Real.norm_eq_abs,sq_abs]
    _=_:=lintegral_finsetSum _ (fun a _=>((hz a).continuous.sub (contDiff_tangentComponent hY a).continuous).norm.pow 2 |>.measurable.ennreal_ofReal)

end YauGap.Rotation
