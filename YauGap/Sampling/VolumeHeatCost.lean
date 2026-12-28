module

public import YauGap.Sampling.VolumeHeatAverage
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- The heat defect on a stationary finite measure is exactly twice the
quadratic form of the difference between the identity and the heat
operator. This follows from the two marginals of the actual joint law. -/
theorem lintegral_volumeHeatFluctuation_eq_of_stationary
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X X) [IsMarkovKernel κ]
    (h_stat : κ ∘ₘ μ = μ) (z : X → ℝ) (hz : Measurable z) {L : ℝ} (hL : 0 ≤ L)
    (h_bound : ∀ x, |z x| ≤ L) :
    (∫⁻ x, volumeHeatFluctuation κ z x ∂μ) = ENNReal.ofReal
      (2 * ((∫ x, z x ^ 2 ∂μ) - ∫ x, z x * (∫ y, z y ∂κ x) ∂μ)) := by
  let ζ := μ ⊗ₘ κ
  let U (p : X × X) := z p.1 ^ 2
  let V (p : X × X) := z p.2 ^ 2
  let W (p : X × X) := z p.1 * z p.2
  let F (p : X × X) := (z p.2 - z p.1) ^ 2
  have hUm : Measurable U := (hz.comp measurable_fst).pow_const _
  have hVm : Measurable V := (hz.comp measurable_snd).pow_const _
  have hWm : Measurable W := (hz.comp measurable_fst).mul (hz.comp measurable_snd)
  have hFm : Measurable F := ((hz.comp measurable_snd).sub (hz.comp measurable_fst)).pow_const _
  have hU : Integrable U ζ := Integrable.of_bound hUm.aestronglyMeasurable (L ^ 2) (Eventually.of_forall (fun p => by
    change ‖z p.1 ^ 2‖ ≤ L ^ 2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h_bound p.1) _))
  have hV : Integrable V ζ := Integrable.of_bound hVm.aestronglyMeasurable (L ^ 2) (Eventually.of_forall (fun p => by
    change ‖z p.2 ^ 2‖ ≤ L ^ 2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h_bound p.2) _))
  have hW : Integrable W ζ := Integrable.of_bound hWm.aestronglyMeasurable (L ^ 2) (Eventually.of_forall (fun p => by
    change ‖z p.1 * z p.2‖ ≤ L ^ 2
    rw [Real.norm_eq_abs, abs_mul, pow_two]
    exact mul_le_mul (h_bound p.1) (h_bound p.2) (abs_nonneg _) hL))
  have h_alg : F = fun p => U p + V p - 2 * W p := by
    funext p
    dsimp only [F, U, V, W]
    ring
  have hF : Integrable F ζ := by
    rw [h_alg]
    exact (hU.add hV).sub (hW.const_mul 2)
  have h_fst : (∫ p, U p ∂ζ) = ∫ x, z x ^ 2 ∂μ := by
    rw [← Measure.fst_compProd μ κ, Measure.fst, integral_map measurable_fst.aemeasurable
      (hz.pow_const 2).aestronglyMeasurable]
  have h_snd : (∫ p, V p ∂ζ) = ∫ x, z x ^ 2 ∂μ := by
    rw [← h_stat, ← Measure.snd_compProd μ κ, Measure.snd, integral_map measurable_snd.aemeasurable
      (hz.pow_const 2).aestronglyMeasurable]
  have h_cross : (∫ p, W p ∂ζ) = ∫ x, z x * (∫ y, z y ∂κ x) ∂μ := by
    rw [Measure.integral_compProd hW]
    simp_rw [W, integral_const_mul]
  have h_sq : (∫ p, F p ∂ζ) = 2 * ((∫ x, z x ^ 2 ∂μ) - ∫ x, z x * (∫ y, z y ∂κ x) ∂μ) := by
    have h_sub : (∫ p, U p + V p - 2 * W p ∂ζ) =
        (∫ p, U p + V p ∂ζ) - ∫ p, 2 * W p ∂ζ := integral_sub (hU.add hV) (hW.const_mul 2)
    have h_add : (∫ p, U p + V p ∂ζ) = (∫ p, U p ∂ζ) + ∫ p, V p ∂ζ := integral_add hU hV
    rw [h_alg, h_sub, h_add, integral_const_mul, h_fst, h_snd, h_cross]
    ring
  rw [← h_sq, ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall (fun _ => sq_nonneg _)),
    Measure.lintegral_compProd hFm.ennreal_ofReal]
  rfl

/-- Parseval and the diagonal action of heat identify the joint-law
quadratic defect with the spectral defect, so the Dirichlet budget
follows from the spectral bound. -/
theorem lintegral_volumeHeatFluctuation_le_dirichlet_of_expansion
    {ι : Type*} (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X X) [IsMarkovKernel κ]
    (h_stat : κ ∘ₘ μ = μ) (z : X → ℝ) (hz : Measurable z) {L : ℝ} (hL : 0 ≤ L)
    (h_bound : ∀ x, |z x| ≤ L) (eig b : ι → ℝ)
    (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i) (r : ℝ)
    (hsum : Summable b) (henergy : Summable (fun i => eig i * b i))
    (h_norm : (∫ x, z x ^ 2 ∂μ) = ∑' i, b i)
    (h_cross : (∫ x, z x * (∫ y, z y ∂κ x) ∂μ) = ∑' i, Real.exp (-(r ^ 2 * eig i)) * b i) :
    (∫⁻ x, volumeHeatFluctuation κ z x ∂μ) ≤
      ENNReal.ofReal (2 * ∑' i, eig i * b i) * ENNReal.ofReal (r ^ 2) := by
  have h_exp_sum : Summable (fun i => Real.exp (-(r ^ 2 * eig i)) * b i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_nonneg _) (hb i)) _ hsum
    intro i
    have h_exp : Real.exp (-(r ^ 2 * eig i)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg r) (heig i)))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h_exp (hb i)
  have h_defect : (∑' i, (1 - Real.exp (-(r ^ 2 * eig i))) * b i) =
      (∑' i, b i) - (∑' i, Real.exp (-(r ^ 2 * eig i)) * b i) := by
    simp_rw [sub_mul, one_mul]
    exact hsum.tsum_sub h_exp_sum
  apply lintegral_heat_fluctuation_le_spectral_energy μ _ eig b heig hb r henergy
  rw [lintegral_volumeHeatFluctuation_eq_of_stationary μ κ h_stat z hz hL h_bound,
    h_norm, h_cross, ← h_defect]

end YauGap.Sampling
