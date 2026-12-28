module

public import YauGap.Sampling.LocalKernelYoung
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace YauGap.Sampling

open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Actual positive-source Tonelli receiver for the three-kernel
inequality. It handles both Green and boundary Poisson sources with
their literal measure and kernel. -/
theorem localPositive_three_kernel_integral (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (G : X→X→ℝ≥0∞) (P K' : X→Y→ℝ≥0∞) (K : X→X→ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) (hP : Measurable (Function.uncurry P))
    (hK : Measurable (Function.uncurry K)) (hK' : Measurable (Function.uncurry K'))
    (f : Y→ℝ≥0∞) (hf : Measurable f) (C B : ℝ≥0∞)
    (hThree : ∀ z y w,G z y*P y w≤C*(K z y+K' y w)*P z w)
    (hRow : ∀ z,(∫⁻ y,K z y ∂μ)≤B)
    (hCol : ∀ w,(∫⁻ y,K' y w ∂μ)≤B) (z : X) :
    (∫⁻ y,G z y*(∫⁻ w,P y w*f w ∂ν) ∂μ)≤
      (C*(B+B))*(∫⁻ w,P z w*f w ∂ν) := by
  have hGz : Measurable (G z) := hG.comp (measurable_const.prodMk measurable_id)
  have hKz : Measurable (K z) := hK.comp (measurable_const.prodMk measurable_id)
  have hPz : Measurable (P z) := hP.comp (measurable_const.prodMk measurable_id)
  have hKw (w : Y) : Measurable (fun y=>K' y w) := hK'.comp (measurable_id.prodMk measurable_const)
  have hPw (w : Y) : Measurable (fun y=>P y w) := hP.comp (measurable_id.prodMk measurable_const)
  have hMeas : Measurable (fun q : X×Y=>G z q.1*(P q.1 q.2*f q.2)) :=
    (hGz.comp measurable_fst).mul (hP.mul (hf.comp measurable_snd))
  have hSwap : (∫⁻ y,G z y*(∫⁻ w,P y w*f w ∂ν) ∂μ)=
      ∫⁻ w,∫⁻ y,G z y*(P y w*f w) ∂μ ∂ν := by
    calc
      _=∫⁻ y,∫⁻ w,G z y*(P y w*f w) ∂ν ∂μ := by
        congr 1
        funext y
        have hP' : Measurable (P y) := hP.comp (measurable_const.prodMk measurable_id)
        have hf' : Measurable (fun w=>P y w*f w) := hP'.mul hf
        exact (lintegral_const_mul _ hf').symm
      _=_ := lintegral_lintegral_swap hMeas.aemeasurable
  have hOne (w : Y) : (∫⁻ y,G z y*(P y w*f w) ∂μ)≤
      (C*(B+B))*(P z w*f w) := by
    calc
      _≤∫⁻ y,C*(K z y+K' y w)*(P z w*f w) ∂μ := by
        apply lintegral_mono
        intro y
        change G z y*(P y w*f w)≤C*(K z y+K' y w)*(P z w*f w)
        rw [←mul_assoc,←mul_assoc]
        exact mul_le_mul_left (hThree z y w) _
      _=C*((∫⁻ y,K z y ∂μ)+(∫⁻ y,K' y w ∂μ))*(P z w*f w) := by
        have hSum : Measurable (fun y=>K z y+K' y w) := hKz.add (hKw w)
        have hProd : Measurable (fun y=>C*(K z y+K' y w)) := measurable_const.mul hSum
        rw [lintegral_mul_const _ hProd,lintegral_const_mul _ hSum,lintegral_add_left hKz]
      _≤_ := mul_le_mul_left (mul_le_mul_right (add_le_add (hRow z) (hCol w)) C) _
  rw [hSwap]
  exact (lintegral_mono hOne).trans_eq (lintegral_const_mul _ (hPz.mul hf))

/-- Concrete resolvent correction contraction in the positive range.
All quantities are the actual kernel actions. The final step requires
only the smallness proved using the growth and three-kernel bound. -/
theorem localPositive_resolvent_half {u U C : ℝ≥0∞}
    (hU : U≠⊤) (hu : u+C=U) (hC : C≤(1/2:ℝ≥0∞)*U) :
    (1/2:ℝ≥0∞)*U≤u ∧ u≤U := by
  have h := congrArg ENNReal.toReal hu
  have huf : u≠⊤ := ne_top_of_le_ne_top hU (show u≤U by rw [←hu];exact le_self_add)
  have hCf : C≠⊤ := ne_top_of_le_ne_top hU (show C≤U by rw [←hu];exact le_add_self)
  have hC' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hU) hC
  rw [ENNReal.toReal_add huf hCf] at h
  rw [ENNReal.toReal_mul,show ((1/2:ℝ≥0∞).toReal)=1/2 by norm_num] at hC'
  have hLo : (1/2:ℝ)*U.toReal≤u.toReal := by linarith
  constructor
  · apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num) hU) huf).mp
    rw [ENNReal.toReal_mul,show ((1/2:ℝ≥0∞).toReal)=1/2 by norm_num]
    exact hLo
  · rw [←hu]
    exact le_self_add

end YauGap.Sampling
