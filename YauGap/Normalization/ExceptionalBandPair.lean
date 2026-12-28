module

public import YauGap.Normalization.ExceptionalBandCutoff
public import YauGap.Hodge.StressNorm

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Intrinsic YauGap.Resolvent YauGap.Hodge YauGap.Frequency

namespace YauGap.Normalization

variable {n : ℕ} {M : Set (E (n+2))}

abbrev exceptionalArea (M:Set (E (n+2))) (κ:ℝ) := ENNReal.ofReal κ•surfaceMeasure M

theorem exceptional_integrable (hM:Hypersurface M) {f:E (n+2)→ℝ}
    (hf:ContinuousOn f M) (κ:ℝ) : Integrable f (exceptionalArea M κ) :=
  (surface_integrable_of_continuousOn hM hf).smul_measure ENNReal.ofReal_ne_top

theorem exceptional_gradient_memLp (hM:Hypersurface M) {f:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) (κ:ℝ) : MemLp (surfaceGradient M f) 2 (exceptionalArea M κ) :=
  (memLp_surfaceGradient hM (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top

theorem exceptional_area_eq_selected (hM:Hypersurface M) {κ:ℝ} (hκ:0<κ) :
    selectedMeasure (areaProbability M) (Real.sqrt (κ*area M)) 1=exceptionalArea M κ := by
  rw [selectedMeasure_eq_scaled_area hM (q:=1) (by norm_num),selectedAreaFactor,div_one,
    Real.sq_sqrt (mul_nonneg hκ.le (area_pos hM).le),mul_div_cancel_right₀ _ (area_pos hM).ne']

theorem exceptional_surfaceGradient_mul {f g:E (n+2)→ℝ}
    {x:E (n+2)} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    surfaceGradient M (fun z=>f z*g z) x=f x•surfaceGradient M g x+g x•surfaceGradient M f x := by
  have h : fderiv ℝ (fun z=>f z*g z) x= f x•fderiv ℝ g x+g x•fderiv ℝ f x := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold surfaceGradient gradient
  rw [h,map_add,map_smul,map_smul,map_add,map_smul,map_smul]

/-- Actual scaled semidefinite residual with centered first argument.
No L² bound on that argument is required. -/
theorem exceptional_residual_sq_le (hM:Hypersurface M) (hn:0<n)
    {κ:ℝ} (hκ:0<κ) {f g:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (hmean:(∫ x,f x ∂areaProbability M)=0) :
    ((∫ x,⟪surfaceGradient M f x,surfaceGradient M g x⟫_ℝ ∂exceptionalArea M κ)-
      ((n:ℝ)/2)*(∫ x,f x*g x ∂exceptionalArea M κ))^2≤
      centeredIntrinsicDefect M (exceptionalArea M κ) ((n:ℝ)/2) f*
        (∫ x,‖surfaceGradient M g x‖^2 ∂exceptionalArea M κ) := by
  let t := κ*area M
  have ht:0<t:=mul_pos hκ (area_pos hM)
  have hEq (v:E (n+2)→ℝ) : centeredIntrinsicDefect M (exceptionalArea M κ) ((n:ℝ)/2) v
      =t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) v := by
    rw [←exceptional_area_eq_selected hM hκ,centeredIntrinsicDefect_selectedMeasure hM
      (Real.sqrt_pos.mpr ht) (by norm_num),Real.sq_sqrt ht.le,div_one]
  have hP : t*centeredSurfacePair M f g=
      (∫ x,⟪surfaceGradient M f x,surfaceGradient M g x⟫_ℝ ∂exceptionalArea M κ)-
        ((n:ℝ)/2)*(∫ x,f x*g x ∂exceptionalArea M κ) := by
    unfold centeredSurfacePair exceptionalArea dirichletForm surfaceInner
    rw [hmean, mul_zero,zero_mul,add_zero,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal hκ.le,smul_eq_mul,smul_eq_mul]
    dsimp [t]
    field_simp [(area_pos hM).ne']
  have hG : t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) g≤
      ∫ x,‖surfaceGradient M g x‖^2 ∂exceptionalArea M κ := by
    apply (mul_le_mul_of_nonneg_left (centeredIntrinsicDefect_le_energy hM hg) ht.le).trans_eq
    unfold exceptionalArea dirichletEnergy
    rw [integral_smul_measure,ENNReal.toReal_ofReal hκ.le,smul_eq_mul]
    dsimp [t]
    field_simp [(area_pos hM).ne']
  rw [←hP,hEq,mul_pow]
  have hS := mul_le_mul_of_nonneg_left (centeredSurfacePair_sq_le hM hn hf hg) (sq_nonneg t)
  calc
    _≤t^2*(centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f*
      centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) g) := hS
    _=(t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f)*
      (t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) g) := by ring
    _≤_ := mul_le_mul_of_nonneg_left hG (mul_nonneg ht.le (centeredIntrinsicDefect_areaProbability_nonneg hM hn hf))

theorem exceptional_test_gradient {f d:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) (hd:ContDiff ℝ ∞ d)
    {F ζ:ℝ→ℝ} (hF:ContDiff ℝ ∞ F) (hζ:ContDiff ℝ ∞ ζ)
    (x:E (n+2)) :
    surfaceGradient M (fun y=>ζ (d y)*F (f y)) x=
      (ζ (d x)*deriv F (f x))•surfaceGradient M f x+
      (F (f x)*deriv ζ (d x))•surfaceGradient M d x := by
  change surfaceGradient M (fun y=>(ζ ∘ d) y*(F ∘ f) y) x=_
  rw [exceptional_surfaceGradient_mul ((hζ.comp hd).differentiable (by simp) x)
    ((hF.comp hf).differentiable (by simp) x)]
  change ζ (d x) • surfaceGradient M (F ∘ f) x + F (f x) • surfaceGradient M (ζ ∘ d) x=_
  rw [surfaceGradient_scalar_comp (hf.differentiable (by simp) x) ((hF.differentiable (by simp) _).hasDerivAt),
    surfaceGradient_scalar_comp (hd.differentiable (by simp) x) ((hζ.differentiable (by simp) _).hasDerivAt),
    smul_smul,smul_smul]

end YauGap.Normalization
