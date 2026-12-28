module
public import YauGap.Sampling.LocalPositivePotentialCompare

@[expose] public section
namespace YauGap.Sampling
open MeasureTheory Set
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Actual Tonelli with the inevitable pole diagonals excluded by
the genuine atomless source measures. -/
theorem localPositive_three_kernel_integral_ae (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (G : X→X→ℝ≥0∞) (P K' : X→Y→ℝ≥0∞) (K : X→X→ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) (hP : Measurable (Function.uncurry P))
    (hK : Measurable (Function.uncurry K)) (hK' : Measurable (Function.uncurry K'))
    (f : Y→ℝ≥0∞) (hf : Measurable f) (C B : ℝ≥0∞)
    (hThree : ∀ z,∀ᵐ w ∂ν,∀ᵐ y ∂μ,G z y*P y w≤C*(K z y+K' y w)*P z w)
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
  have hOne : ∀ᵐ w ∂ν,(∫⁻ y,G z y*(P y w*f w) ∂μ)≤
      (C*(B+B))*(P z w*f w) := by
    filter_upwards [hThree z] with w hw
    calc
      _≤∫⁻ y,C*(K z y+K' y w)*(P z w*f w) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hw] with y hy
        change G z y*(P y w*f w)≤C*(K z y+K' y w)*(P z w*f w)
        rw [←mul_assoc,←mul_assoc]
        exact mul_le_mul_left hy _
      _=C*((∫⁻ y,K z y ∂μ)+(∫⁻ y,K' y w ∂μ))*(P z w*f w) := by
        have hSum : Measurable (fun y=>K z y+K' y w) := hKz.add (hKw w)
        have hProd : Measurable (fun y=>C*(K z y+K' y w)) := measurable_const.mul hSum
        rw [lintegral_mul_const _ hProd,lintegral_const_mul _ hSum,lintegral_add_left hKz]
      _≤_ := mul_le_mul_left (mul_le_mul_right (add_le_add (hRow z) (hCol w)) C) _
  rw [hSwap]
  exact (lintegral_mono_ae hOne).trans_eq (lintegral_const_mul _ (hPz.mul hf))

end YauGap.Sampling
