module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace YauGap.Rotation
variable {E W:Type*} [MeasurableSpace E] [NormedAddCommGroup W]

theorem projectorVariable_lintegral_norm_sq_le {μ:Measure E} {F Z:E → W}
    (hF:MemLp F 2 μ) (hZ:MemLp Z 2 μ)
    (h: (∫ x,‖Z x‖^2∂μ)≤∫ x,‖F x‖^2∂μ) :
    (∫⁻ x,ENNReal.ofReal (‖Z x‖^2)∂μ)≤∫⁻ x,ENNReal.ofReal (‖F x‖^2)∂μ := by
  have hZI:Integrable (fun x=>‖Z x‖^2) μ:=hZ.integrable_norm_pow (by decide)
  have hFI:Integrable (fun x=>‖F x‖^2) μ:=hF.integrable_norm_pow (by decide)
  rw [←ofReal_integral_eq_lintegral_ofReal hZI (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall fun _=>sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

end YauGap.Rotation
