module

public import YauGap.Regularity.FourierEvaluation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public noncomputable section

open scoped ContDiff FourierTransform MeasureTheory RealInnerProductSpace SchwartzMap Topology
open Filter MeasureTheory Set

namespace YauGap.Regularity

variable {n : ℕ}

private theorem integral_fourier_mul_flip {f g : E n → ℂ} (hf : Integrable f)
    (hg : Integrable g) :
    (∫ x, (𝓕 f x) * g x) = ∫ x, f x * (𝓕 g x) := by
  have hflip : (innerₗ (E n)).flip = innerₗ (E n) := by
    ext1 x
    intro y
    exact real_inner_comm x y
  change (∫ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (E n)) f x * g x) =
    ∫ x, f x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (E n)) g x
  simpa only [smul_eq_mul, hflip] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E n))
      Real.continuous_fourierChar continuous_inner hf hg)

private theorem integral_fourierInv_mul_flip {f g : E n → ℂ} (hf : Integrable f)
    (hg : Integrable g) :
    (∫ x, (𝓕⁻ f x) * g x) = ∫ x, f x * (𝓕⁻ g x) := by
  have hflip : (-innerₗ (E n)).flip = -innerₗ (E n) := by
    ext1 x
    intro y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hL : Continuous (fun p : E n × E n => (-innerₗ (E n)) p.1 p.2) := continuous_inner.neg
  change (∫ x, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (E n)) f x * g x) =
    ∫ x, f x * VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (E n)) g x
  simpa only [smul_eq_mul, hflip] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (E n))
      Real.continuous_fourierChar hL hf hg)

/-- Almost-everywhere inversion, obtained by testing against smooth compactly supported
functions. The inverse Fourier integral is continuous by integrability of the Fourier transform. -/
theorem ae_eq_fourierInv_fourier {f : E n → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) : f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  have hL : Continuous (fun p : E n × E n => (-innerₗ (E n)) p.1 p.2) := continuous_inner.neg
  have hcont : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hF
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hcont.locallyIntegrable
  intro g hg hgK
  have hgC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := (hgK.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap hgC
  have hInv : Integrable (𝓕⁻ (φ : E n → ℂ)) := by
    rw [SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ φ).integrable
  have hφ : 𝓕 (𝓕⁻ (φ : E n → ℂ)) = (φ : E n → ℂ) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  change (∫ x, (φ x) * f x) = ∫ x, (φ x) * (𝓕⁻ (𝓕 f) x)
  calc
    (∫ x, φ x * f x) = ∫ x, f x * (𝓕 (𝓕⁻ (φ : E n → ℂ))) x := by
      simp only [hφ, mul_comm]
    _ = ∫ x, (𝓕 f x) * (𝓕⁻ (φ : E n → ℂ) x) := (integral_fourier_mul_flip hf hInv).symm
    _ = ∫ x, (𝓕⁻ (𝓕 f) x) * φ x := (integral_fourierInv_mul_flip hF φ.integrable).symm
    _ = ∫ x, φ x * (𝓕⁻ (𝓕 f) x) := by simp only [mul_comm]

/-- A compactly supported real `L²` function with a smooth translation orbit near zero has a
smooth representative on all of Euclidean space. -/
theorem exists_smooth_ae_of_contDiffAt_l2Translation
    {u : Lp ℝ 2 (volume : Measure (E n))}
    (hK : ∃ K : Set (E n), IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hs : ContDiffAt ℝ ∞ (fun h => l2Translation h u) 0) :
    ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ (u : E n → ℝ) =ᵐ[volume] f := by
  obtain ⟨K, hK, huK⟩ := hK
  let f : E n → ℂ := fun x => (u x : ℂ)
  have huL1 : Integrable (u : E n → ℝ) :=
    (integrableOn_Lp_of_measure_ne_top u (by norm_num) hK.measure_lt_top.ne).integrable_of_ae_notMem_eq_zero huK
  have hf : Integrable f := Complex.ofRealCLM.integrable_comp huL1
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ (E n)) continuous_inner hf
  have hb := exists_fourier_pow_norm_bound_of_contDiffAt_l2Translation hK huK hs
  have hmom (m : ℕ) : Integrable (fun x => ‖x‖ ^ m * ‖𝓕 f x‖) := by
    obtain ⟨C₀, h₀⟩ := hb 0
    obtain ⟨C₁, h₁⟩ := hb (m + (volume : Measure (E n)).integrablePower)
    exact integrable_of_le_of_pow_mul_le (by simpa [f] using h₀) h₁ hfc.aestronglyMeasurable
  have hF : Integrable (𝓕 f) := (integrable_norm_iff hfc.aestronglyMeasurable).1
    (by simpa using hmom 0)
  have hv : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    have h := Real.contDiff_fourier (f := 𝓕 f) (N := ⊤) fun m _ => hmom m
    have h' := h.comp (contDiff_id.neg : ContDiff ℝ ∞ (fun x : E n => -x))
    simpa only [Function.comp_def, id_eq, ← Real.fourierInv_eq_fourier_neg] using h'
  refine ⟨fun x => (𝓕⁻ (𝓕 f) x).re, Complex.reCLM.contDiff.comp hv, ?_⟩
  filter_upwards [ae_eq_fourierInv_fourier hf hF] with x hx
  exact congrArg Complex.re hx

end YauGap.Regularity
