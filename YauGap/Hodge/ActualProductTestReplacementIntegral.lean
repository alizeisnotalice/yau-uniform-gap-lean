module
public import YauGap.Hodge.ActualProductTestReplacementChain
public import YauGap.Sampling.ActualSpatialCutoffErrorTrace

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {X:Type*}[MeasurableSpace X]

theorem actualProduct_replacement_CS {μ:Measure X}{a b:X→ℝ}
    (ha:MemLp a 2 μ)(hb:MemLp b 2 μ)
    (ha0:∀ᵐ x∂μ,0≤a x)(hb0:∀ᵐ x∂μ,0≤b x):
    (∫x,a x*b x∂μ)≤Real.sqrt (∫x,a x^2∂μ)*Real.sqrt (∫x,b x^2∂μ):=by
  have hc:(2:ℝ).HolderConjugate 2:=by apply Real.holderConjugate_iff.mpr;norm_num
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hc ha0 hb0
    (by simpa using ha) (by simpa using hb)
  rw[←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  simpa only[Real.rpow_two] using h

/-- Integration of the literal profile substitution pointwise bound,
using three genuine Cauchy–Schwarz products and the real gradient
mismatch term. No uniform global gradient control is required. -/
theorem actualProduct_replacement_integral {μ:Measure X}
    (u F A B J D Y:X→ℝ){C N:ℝ}(hC:0≤C)(hN:0≤N)
    (hu:Integrable u μ)(hF:MemLp F 2 μ)(hA:MemLp A 2 μ)(hB:MemLp B 2 μ)
    (hJ:MemLp J 2 μ)(hD:MemLp D 2 μ)(hY:MemLp Y 2 μ)
    (hF0:∀ᵐ x∂μ,0≤F x)(hA0:∀ᵐ x∂μ,0≤A x)(hB0:∀ᵐ x∂μ,0≤B x)
    (hJ0:∀ᵐ x∂μ,0≤J x)(hD0:∀ᵐ x∂μ,0≤D x)(hY0:∀ᵐ x∂μ,0≤Y x)
    (h:∀ᵐ x∂μ,|u x|≤C*(A x*B x+N*(A x*F x)+N*(F x*J x))+D x*Y x):
    |∫x,u x∂μ|≤
      C*(Real.sqrt (∫x,A x^2∂μ)*Real.sqrt (∫x,B x^2∂μ)+
        N*(Real.sqrt (∫x,A x^2∂μ)*Real.sqrt (∫x,F x^2∂μ))+
        N*(Real.sqrt (∫x,F x^2∂μ)*Real.sqrt (∫x,J x^2∂μ)))+
      Real.sqrt (∫x,D x^2∂μ)*Real.sqrt (∫x,Y x^2∂μ):=by
  have hAB:Integrable (fun x=>A x*B x) μ:=hA.integrable_mul hB
  have hAF:Integrable (fun x=>A x*F x) μ:=hA.integrable_mul hF
  have hFJ:Integrable (fun x=>F x*J x) μ:=hF.integrable_mul hJ
  have hDY:Integrable (fun x=>D x*Y x) μ:=hD.integrable_mul hY
  have h₁:Integrable (fun x=>A x*B x+N*(A x*F x)) μ:=hAB.add (hAF.const_mul N)
  have h₂:Integrable (fun x=>A x*B x+N*(A x*F x)+N*(F x*J x)) μ:=h₁.add (hFJ.const_mul N)
  have h₃:Integrable (fun x=>C*(A x*B x+N*(A x*F x)+N*(F x*J x))+D x*Y x) μ:=(h₂.const_mul C).add hDY
  refine (abs_integral_le_integral_abs (f:=u)).trans ((integral_mono_ae hu.abs h₃ h).trans ?_)
  rw[integral_add (h₂.const_mul C) hDY,integral_const_mul,integral_add h₁ (hFJ.const_mul N),
    integral_add hAB (hAF.const_mul N),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (actualProduct_replacement_CS hA hB hA0 hB0)
      (mul_le_mul_of_nonneg_left (actualProduct_replacement_CS hA hF hA0 hF0) hN))
    (mul_le_mul_of_nonneg_left (actualProduct_replacement_CS hF hJ hF0 hJ0) hN)) hC)
    (actualProduct_replacement_CS hD hY hD0 hY0)

theorem actualProduct_replacement_value_integral {μ:Measure X}
    (u D B:X→ℝ){C:ℝ}(hC:0≤C)(hu:Integrable u μ)
    (hD:MemLp D 2 μ)(hB:MemLp B 2 μ)
    (hD0:∀ᵐ x∂μ,0≤D x)(hB0:∀ᵐ x∂μ,0≤B x)
    (h:∀ᵐ x∂μ,|u x|≤C*(D x*B x)):
    |∫x,u x∂μ|≤C*(Real.sqrt (∫x,D x^2∂μ)*Real.sqrt (∫x,B x^2∂μ)):=by
  refine (abs_integral_le_integral_abs (f:=u)).trans
    ((integral_mono_ae hu.abs ((hD.integrable_mul hB).const_mul C) h).trans ?_)
  rw[integral_const_mul]
  exact mul_le_mul_of_nonneg_left (actualProduct_replacement_CS hD hB hD0 hB0) hC

end YauGap.Hodge
