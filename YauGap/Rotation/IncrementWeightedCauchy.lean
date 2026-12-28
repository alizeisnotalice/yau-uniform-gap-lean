module
public import YauGap.Rotation.IncrementTestPointwise
public import YauGap.Rotation.IncrementTensorFixedDual
public import YauGap.Rotation.IncrementWeakPoissonLoad

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1400000

theorem increment_majorized_pair {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f g h:X→ℝ}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)
    {C:ℝ}(hC:0≤C)(hBound:∀ᵐ x∂μ,|h x|≤C* |f x| * |g x|):
    |∫x,h x∂μ|≤C*Real.sqrt (∫x,(f x)^2∂μ)*Real.sqrt (∫x,(g x)^2∂μ):=by
  have hi:Integrable (fun x=>C*(|f x| * |g x|)) μ:=(hf.norm.integrable_mul hg.norm).const_mul C
  have hB:∀ᵐ x∂μ,‖h x‖≤C*(|f x| * |g x|):=hBound.mono fun x hx=>by rw [Real.norm_eq_abs,←mul_assoc];exact hx
  have h:=norm_integral_le_of_norm_le hi hB
  rw [Real.norm_eq_abs,integral_const_mul] at h
  have hc:=increment_integral_mul_Cauchy hf.norm hg.norm
  simp only [Real.norm_eq_abs,sq_abs] at hc
  have hp:0≤∫x,|f x| * |g x|∂μ:=integral_nonneg fun _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hp] at hc
  exact h.trans ((mul_le_mul_of_nonneg_left hc hC).trans_eq (by ring))

theorem increment_majorized_inner {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E]
    [InnerProductSpace ℝ E]{μ:Measure X}{p q:X→E}{f g:X→ℝ}
    (hf:MemLp f 2 μ)(hg:MemLp g 2 μ){C:ℝ}(hC:0≤C)
    (hB:∀ᵐ x∂μ,‖p x‖*‖q x‖≤C* |f x| * |g x|):
    |∫x,⟪p x,q x⟫_ℝ∂μ|≤C*Real.sqrt (∫x,(f x)^2∂μ)*Real.sqrt (∫x,(g x)^2∂μ):=
  increment_majorized_pair hf hg hC (hB.mono fun x hx=>(abs_real_inner_le_norm _ _).trans hx)

end YauGap.Rotation
