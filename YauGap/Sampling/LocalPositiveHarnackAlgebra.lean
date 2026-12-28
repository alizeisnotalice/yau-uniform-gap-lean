module
public import YauGap.Sampling.LocalPositivePotentialCompareAE

@[expose] public section
namespace YauGap.Sampling

open Set MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Two positive source integrals and the actual nonnegative boundary
term, with one common physical Green kernel. -/
noncomputable def localPositiveHarnackMajorant (μ ν κ : Measure X)
    (G P : X→X→ℝ≥0∞) (c : ℝ≥0∞) (u w : X→ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  localKernelAction μ G w x+c*localKernelAction ν G u x+localKernelAction κ P u x

theorem localPositiveHarnackMajorant_measurable (μ ν κ : Measure X)
    [SFinite μ] [SFinite ν] [SFinite κ] (G P : X→X→ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) (hP : Measurable (Function.uncurry P))
    (c : ℝ≥0∞) (u w : X→ℝ≥0∞) (hu : Measurable u) (hw : Measurable w) :
    Measurable (localPositiveHarnackMajorant μ ν κ G P c u w) :=
  ((measurable_localKernelAction μ G hG w hw).add
    (measurable_const.mul (measurable_localKernelAction ν G hG u hu))).add
    (measurable_localKernelAction κ P hP u hu)

/-- Actual positive kernel correction is absorbed by the true
three-Green and Green-Poisson integral bounds, with the same kernel
in both sides. The normalized point-mass factors can vary between
fixed positive constants. -/
theorem localPositiveHarnack_absorb (μ ν κ : Measure X)
    [SFinite μ] [SFinite ν] [SFinite κ] (G P : X→X→ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) (hP : Measurable (Function.uncurry P))
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (c C B : ℝ≥0∞) (u w S : X→ℝ≥0∞) (hu : Measurable u) (hw : Measurable w)
    (l : ℝ≥0∞) (hl : l≠0) (hlt : l≠⊤)
    (D : Set X) (hμ : ∀ᵐ y ∂μ,y∈D) (hLow : ∀x∈D,l≤S x)
    (hEq : ∀x∈D,S x*u x+localKernelAction μ G u x=localPositiveHarnackMajorant μ ν κ G P c u w x)
    (hFinite : ∀x∈D,localPositiveHarnackMajorant μ ν κ G P c u w x≠⊤)
    (hThreeμ : ∀z,∀ᵐ w ∂μ,∀ᵐ y ∂μ,G z y*G y w≤C*(K z y+K y w)*G z w)
    (hThreeν : ∀z,∀ᵐ w ∂ν,∀ᵐ y ∂μ,G z y*G y w≤C*(K z y+K y w)*G z w)
    (hThreeκ : ∀z,∀ᵐ w ∂κ,∀ᵐ y ∂μ,G z y*P y w≤C*(K z y+K y w)*P z w)
    (hRow : ∀ z,(∫⁻ y,K z y ∂μ)≤B)
    (hCol : ∀ w,(∫⁻ y,K y w ∂μ)≤B)
    (hSmall : l⁻¹*(C*(B+B))≤1/2) :
    ∀x∈D,(1/2:ℝ≥0∞)*localPositiveHarnackMajorant μ ν κ G P c u w x≤S x*u x ∧
      u x≤l⁻¹*localPositiveHarnackMajorant μ ν κ G P c u w x := by
  let U:=localPositiveHarnackMajorant μ ν κ G P c u w
  have hU : Measurable U:=localPositiveHarnackMajorant_measurable μ ν κ G P hG hP c u w hu hw
  have hLU (x:X) (hx:x∈D) : u x≤l⁻¹*U x := by
    have h : l*u x≤U x := (mul_le_mul_left (hLow x hx) _).trans
      (show S x*u x≤U x by
        change S x*u x≤localPositiveHarnackMajorant μ ν κ G P c u w x
        rw [←hEq x hx];exact le_self_add)
    have h' := mul_le_mul_right h l⁻¹
    rw [←mul_assoc,ENNReal.inv_mul_cancel hl hlt,one_mul] at h'
    exact h'
  intro x hx
  refine ⟨?_,hLU x hx⟩
  have hComp : localKernelAction μ G u x≤l⁻¹*(∫⁻ y,G x y*U y ∂μ) := by
    unfold localKernelAction
    calc
      _≤∫⁻ y,G x y*(l⁻¹*U y) ∂μ  := lintegral_mono_ae (hμ.mono (fun y hy=>mul_le_mul_right (hLU y hy) _))
      _=_ := by
        simp_rw [show ∀y,G x y*(l⁻¹*U y)=l⁻¹*(G x y*U y) by intro;ac_rfl]
        have hMx : Measurable (G x):=hG.comp (measurable_const.prodMk measurable_id)
        have hMU : Measurable (fun y=>G x y*U y):=hMx.mul hU
        exact lintegral_const_mul _ hMU
  have h₁ := localPositive_three_kernel_integral_ae μ μ G G K K hG hG hK hK w hw C B hThreeμ hRow hCol x
  have h₂ := localPositive_three_kernel_integral_ae μ ν G G K K hG hG hK hK u hu C B hThreeν hRow hCol x
  have h₃ := localPositive_three_kernel_integral_ae μ κ G P K K hG hP hK hK u hu C B hThreeκ hRow hCol x
  let H₁:=fun y=>G x y*localKernelAction μ G w y
  let H₂:=fun y=>G x y*localKernelAction ν G u y
  let H₃:=fun y=>G x y*localKernelAction κ P u y
  have hMx : Measurable (G x):=hG.comp (measurable_const.prodMk measurable_id)
  have hm₁ : Measurable H₁:=hMx.mul (measurable_localKernelAction μ G hG w hw)
  have hm₂ : Measurable H₂:=hMx.mul (measurable_localKernelAction ν G hG u hu)
  have hm₃ : Measurable H₃:=hMx.mul (measurable_localKernelAction κ P hP u hu)
  have hSum : (∫⁻ y,G x y*U y ∂μ)=
      (∫⁻ y,H₁ y ∂μ)+c*(∫⁻ y,H₂ y ∂μ)+(∫⁻ y,H₃ y ∂μ) := by
    have hE : (fun y=>G x y*U y)=(fun y=>H₁ y+c*H₂ y+H₃ y) := by
      funext y
      dsimp [U,localPositiveHarnackMajorant,H₁,H₂,H₃]
      ring
    rw [hE]
    have hm₁₂ : Measurable (fun y=>H₁ y+c*H₂ y) := hm₁.add (measurable_const.mul hm₂)
    rw [lintegral_add_left hm₁₂,lintegral_add_left hm₁,lintegral_const_mul _ hm₂]
  have hBudget : (∫⁻ y,G x y*U y ∂μ)≤(C*(B+B))*U x := by
    rw [hSum]
    have h₁' : (∫⁻ y,H₁ y ∂μ)≤(C*(B+B))*localKernelAction μ G w x := h₁
    have h₂' : (∫⁻ y,H₂ y ∂μ)≤(C*(B+B))*localKernelAction ν G u x := h₂
    have h₃' : (∫⁻ y,H₃ y ∂μ)≤(C*(B+B))*localKernelAction κ P u x := h₃
    exact (add_le_add (add_le_add h₁' (mul_le_mul_right h₂' c)) h₃').trans_eq (by
      unfold U localPositiveHarnackMajorant;ring)
  have hCorrection : localKernelAction μ G u x≤(1/2:ℝ≥0∞)*U x :=
    (hComp.trans (mul_le_mul_right hBudget _)).trans
      (by rw [←mul_assoc];exact mul_le_mul_left hSmall _)
  exact (localPositive_resolvent_half (hFinite x hx) (hEq x hx) hCorrection).1

end YauGap.Sampling
