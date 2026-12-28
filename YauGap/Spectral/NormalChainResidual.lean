module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import YauGap.RayleighHilbert
public import YauGap.Spectral.NormalChainEnergy

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace YauGap.Spectral

/-- The actual intrinsic gradient of a fixed scalar test times a moving
trace has uniformly bounded quadratic energy under the product rule. -/
theorem normal_chain_product_gradient_energy
    {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (a φ : X → ℝ) (da dφ : X → G) (C : ℝ)
    (hφ : ∀ᵐ x ∂μ, |φ x| ≤ C) (hdφ : ∀ᵐ x ∂μ, ‖dφ x‖ ≤ C)
    (ha : Integrable (fun x => (a x)^2) μ)
    (hda : Integrable (fun x => ‖da x‖ ^ 2) μ)
    (hMeas : AEStronglyMeasurable (fun x => φ x • da x + a x • dφ x) μ) :
    (∫ x, ‖φ x • da x + a x • dφ x‖ ^ 2 ∂μ) ≤
      2 * C^2 * ((∫ x, ‖da x‖^2 ∂μ) + ∫ x, (a x)^2 ∂μ) := by
  have hPt : ∀ᵐ x ∂μ, ‖φ x • da x + a x • dφ x‖ ^ 2 ≤
      2 * C^2 * (‖da x‖^2 + (a x)^2) := by
    filter_upwards [hφ, hdφ] with x hx hdx
    have hL : ‖φ x • da x + a x • dφ x‖ ≤ C * ‖da x‖ + C * |a x| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C (|a x|)]
      exact add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hdx (abs_nonneg _))
    calc
      _ ≤ (C * ‖da x‖ + C * |a x|)^2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
      _ ≤ _ := by
        rw [← sq_abs (a x)]
        nlinarith only [sq_nonneg (C * ‖da x‖ - C * |a x|)]
  have hBound : Integrable (fun x => 2 * C^2 * (‖da x‖^2 + (a x)^2)) μ :=
    (hda.add ha).const_mul _
  have hInt : Integrable (fun x => ‖φ x • da x + a x • dφ x‖ ^ 2) μ := by
    refine hBound.mono' ((continuous_pow 2).comp_aestronglyMeasurable hMeas.norm) ?_
    refine hPt.mono fun x h => ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖φ x • da x + a x • dφ x‖)] using h
  have hMon := integral_mono_ae hInt hBound hPt
  rwa [integral_const_mul, integral_add hda ha] at hMon

/-- The centered product test has the claimed energy bound for the
project's actual hypersurface gradient and area measure. -/
theorem normal_chain_surface_product_energy {n : ℕ} {M : Set (E (n + 2))}
    (hM : Hypersurface M) (a φ : E (n + 2) → ℝ)
    (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 1 φ) (C c : ℝ)
    (hφB : ∀ᵐ x ∂surfaceMeasure M, |φ x| ≤ C)
    (hdφB : ∀ᵐ x ∂surfaceMeasure M, ‖surfaceGradient M φ x‖ ≤ C) :
    dirichletEnergy M (fun x => φ x * a x - c) ≤
      2 * C^2 * (dirichletEnergy M a + ∫ x, (a x)^2 ∂surfaceMeasure M) := by
  have hProd : surfaceGradient M (fun x => φ x * a x) =
      fun x => φ x • surfaceGradient M a x + a x • surfaceGradient M φ x := by
    funext x
    unfold surfaceGradient gradient
    rw [fderiv_fun_mul (hφ.differentiable_one x) (ha.differentiable_one x)]
    simp
  have hGradMeas : AEStronglyMeasurable
      (fun x => φ x • surfaceGradient M a x + a x • surfaceGradient M φ x)
      (surfaceMeasure M) := by
    rw [← hProd]
    exact (memLp_surfaceGradient hM (hφ.mul ha)).aestronglyMeasurable
  unfold dirichletEnergy
  simp_rw [surfaceGradient_sub_const, hProd]
  exact normal_chain_product_gradient_energy (surfaceMeasure M) a φ
    (surfaceGradient M a) (surfaceGradient M φ) C hφB hdφB
    (integrable_surface_of_continuous hM (ha.continuous.pow 2))
    (integrable_surfaceGradient_sq hM ha) hGradMeas

/-- A defect tends to zero against centered tested traces when the
centered form is nonnegative and the tested gradient energies stay
bounded. The trace data spaces may vary along the sequence. -/
theorem normal_chain_intrinsic_residual_vanishes
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (B : ∀ i, V i →ₗ[ℝ] V i →ₗ[ℝ] ℝ) (a b : ∀ i, V i)
    (hSym : ∀ i u v, B i u v = B i v u) (hB : ∀ i v, 0 ≤ B i v v)
    (hSmall : Tendsto (fun i => B i (a i) (a i)) atTop (𝓝 0))
    (C : ℝ) (hBound : ∀ i, B i (b i) (b i) ≤ C) :
    Tendsto (fun i => B i (a i) (b i)) atTop (𝓝 0) := by
  have hSqrt : Tendsto (fun i => Real.sqrt (B i (a i) (a i)) * Real.sqrt C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSmall).mul tendsto_const_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hSqrt
  rw [Real.norm_eq_abs]
  refine (normal_chain_defect_cauchy (B i) (hSym i) (hB i) (a i) (b i)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hBound i)) (Real.sqrt_nonneg _)

/-- Centering a product test does not change its mixed (L²) pairing
with the already centered trace. -/
theorem normal_chain_centered_test_pairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a φ : X → ℝ) (c : ℝ) (ha : Integrable a μ)
    (hφa : Integrable (fun x => φ x * (a x)^2) μ) (hMean : (∫ x, a x ∂μ) = 0) :
    (∫ x, a x * (φ x * a x - c) ∂μ) = ∫ x, φ x * (a x)^2 ∂μ := by
  have hPt (x : X) : a x * (φ x * a x - c) = φ x * (a x)^2 - a x * c := by ring
  simp_rw [hPt]
  rw [integral_sub hφa (ha.mul_const c), integral_mul_const, hMean, zero_mul, sub_zero]

end YauGap.Spectral
