module

public import YauGap.Spectral.NormalChainACLLimit
public import YauGap.Spectral.NormalChainACLProduct
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval Topology

namespace YauGap.Spectral

/-- Strong L¹ convergence on the product chart gives almost-everywhere
ACL with the limiting coordinate derivative. The input approximants
already have the elementary one-dimensional primitive identity. -/
theorem normal_chain_acl_fibers_of_L1 {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] (a b : ℝ) (hab : a < b)
    (F G : Y × ℝ → ℝ) (f g : ℕ → Y × ℝ → ℝ)
    (hF : ∀ y, ContinuousOn (fun t => F (y,t)) (Icc a b))
    (hFm : Measurable F) (hGm : Measurable G)
    (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hFInt : Integrable F (μ.prod (volume.restrict (Icc a b))))
    (hGInt : Integrable G (μ.prod (volume.restrict (Icc a b))))
    (hfInt : ∀ i, Integrable (f i) (μ.prod (volume.restrict (Icc a b))))
    (hgInt : ∀ i, Integrable (g i) (μ.prod (volume.restrict (Icc a b))))
    (hLine : ∀ i y t, t ∈ Icc a b → f i (y,t) - f i (y,a) = ∫ s in a..t, g i (y,s))
    (hL1F : Tendsto (fun i => ∫⁻ q, ENNReal.ofReal ‖f i q - F q‖
      ∂μ.prod (volume.restrict (Icc a b))) atTop (𝓝 0))
    (hL1G : Tendsto (fun i => ∫⁻ q, ENNReal.ofReal ‖g i q - G q‖
      ∂μ.prod (volume.restrict (Icc a b))) atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, AbsolutelyContinuousOnInterval (fun t => F (y,t)) a b ∧
      deriv (fun t => F (y,t)) =ᵐ[volume.restrict (Icc a b)] fun t => G (y,t) := by
  let I := Icc a b
  let ν := (volume : Measure ℝ).restrict I
  let A (i : ℕ) (q : Y × ℝ) := ENNReal.ofReal ‖f i q - F q‖
  let B (i : ℕ) (q : Y × ℝ) := ENNReal.ofReal ‖g i q - G q‖
  have hAm (i : ℕ) : Measurable (A i) := ((hfm i).sub hFm).norm.ennreal_ofReal
  have hBm (i : ℕ) : Measurable (B i) := ((hgm i).sub hGm).norm.ennreal_ofReal
  let E₁ (i : ℕ) (y : Y) := ∫⁻ t, A i (y,t) ∂ν
  let E₂ (i : ℕ) (y : Y) := ∫⁻ t, B i (y,t) ∂ν
  let E (i : ℕ) (y : Y) := E₁ i y + E₂ i y
  let e (i : ℕ) (y : Y) := (E i y).toReal
  have hm (i : ℕ) : Measurable (E i) :=
    (hAm i).lintegral_prod_right'.add (hBm i).lintegral_prod_right'
  have hMean : Tendsto (fun i => ∫⁻ y, E i y ∂μ) atTop (𝓝 0) := by
    have hEq (i : ℕ) : (∫⁻ y, E i y ∂μ) =
        (∫⁻ q, A i q ∂μ.prod ν) + (∫⁻ q, B i q ∂μ.prod ν) := by
      dsimp only [E]
      rw [lintegral_add_left (hAm i).lintegral_prod_right',
        lintegral_prod _ (hAm i).aemeasurable, lintegral_prod _ (hBm i).aemeasurable]
    simp_rw [hEq]
    simpa only [add_zero] using hL1F.add hL1G
  have hLp : Tendsto (fun i => eLpNorm (e i - 0) 1 μ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hMean ε hε] with i hi
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hm i).ennreal_toReal.aestronglyMeasurable]
    exact (lintegral_mono fun y => by
      dsimp only [e]
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le).trans hi
  obtain ⟨σ, hσ, hσe⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by simp : (1 : ℝ≥0∞) ≠ 0) hLp).exists_seq_tendsto_ae
  have hfLines : ∀ᵐ y ∂μ, ∀ i, Integrable (fun t => f i (y,t)) ν :=
    ae_all_iff.mpr fun i => (hfInt i).prod_right_ae
  have hgLines : ∀ᵐ y ∂μ, ∀ i, Integrable (fun t => g i (y,t)) ν :=
    ae_all_iff.mpr fun i => (hgInt i).prod_right_ae
  filter_upwards [hσe, hfLines, hgLines, hFInt.prod_right_ae, hGInt.prod_right_ae] with y hy hfy hgy hFy hGy
  have hEfin (i : ℕ) : E i y ≠ ∞ := by
    have hA := (hfy i).sub hFy
    have hB := (hgy i).sub hGy
    exact ENNReal.add_ne_top.mpr ⟨((hasFiniteIntegral_iff_norm _).mp hA.hasFiniteIntegral).ne,
      ((hasFiniteIntegral_iff_norm _).mp hB.hasFiniteIntegral).ne⟩
  have hElim : Tendsto (fun i => E (σ i) y) atTop (𝓝 0) := by
    have h' := ENNReal.tendsto_ofReal hy
    simpa only [e, Pi.zero_apply, ENNReal.ofReal_zero, ENNReal.ofReal_toReal (hEfin _)] using h'
  apply normal_chain_acl_line_of_L1 a b hab (fun t => F (y,t)) (fun t => G (y,t))
    (hF y) hGy (fun i t => f (σ i) (y,t)) (fun i t => g (σ i) (y,t)) (fun i => hgy (σ i))
    (fun i => hLine (σ i) y)
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hElim ε hε] with i hi
    rw [eLpNorm_one_eq_lintegral_eNorm ((hfy (σ i)).sub hFy).aestronglyMeasurable]
    simp only [Pi.sub_apply, ← ofReal_norm]
    exact (show E₁ (σ i) y ≤ E₁ (σ i) y + E₂ (σ i) y from le_self_add).trans hi
  · have hBlim : Tendsto (fun i => E₂ (σ i) y) atTop (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
      filter_upwards [ENNReal.tendsto_nhds_zero.mp hElim ε hε] with i hi
      exact (le_add_of_nonneg_left (zero_le (a := E₁ (σ i) y))).trans hi
    have hReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hBlim
    have hNorm (i : ℕ) : (∫ t in I, ‖g (σ i) (y,t) - G (y,t)‖) = (E₂ (σ i) y).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
        ((hgy (σ i)).sub hGy).aestronglyMeasurable.norm
    rw [ENNReal.toReal_zero] at hReal
    exact hReal.congr (fun i => (hNorm i).symm)

end YauGap.Spectral
