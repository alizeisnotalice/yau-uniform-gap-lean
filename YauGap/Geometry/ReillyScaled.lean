module

public import YauGap.Geometry.ReillyNormalPair

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory
open MeasureTheory
open YauGap.Harmonic YauGap.Limit YauGap.Resolvent

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The threshold form scales linearly with its second argument. -/
theorem thresholdForm_mul_right (hM : Hypersurface M) {a b : LocalAmbient n → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (k : ℝ) :
    thresholdForm M a (fun q => k * b q) = k * thresholdForm M a b := by
  unfold thresholdForm
  rw [← inner_surfaceGradientL2 hM ha (contDiff_const.mul hb),
    surfaceGradientL2_mul hM hb, real_inner_smul_right,
    inner_surfaceGradientL2 hM ha hb,
    ← inner_surfaceL2 hM (g := fun q => k * b q) ha.continuous (continuous_const.mul hb.continuous),
    surfaceL2_mul hM hb.continuous, real_inner_smul_right,
    inner_surfaceL2 hM ha.continuous hb.continuous]
  ring

/-- Scale a geometric charge by the ratio of the volume-energy scale to the
surface-area scale. The distribution, energy and Reilly identities then use the
rescaled charge and surface measure. -/
theorem scaled_reilly_identities {a b : LocalAmbient n → ℝ} (hM : Hypersurface M)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) {V : LocalAmbient n → LocalAmbient n}
    {H : LocalAmbient n → ℝ} (σ c : ℝ) (hc : 0 < c)
    (hCharge : ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g →
      (∫ q, ⟪V q, roundGradient g q⟫_ℝ ∂sphereVolume n) = surfaceInner M b g)
    (hEnergy : (∫ q, ‖V q‖ ^ 2 ∂sphereVolume n) = surfaceInner M a b)
    (hReilly : (∫ q, H q ∂sphereVolume n) = 2 * thresholdForm M a b) :
    let μ := ENNReal.ofReal c • surfaceMeasure M
    let X := fun q => (σ / c) * b q
    (∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g →
      σ * (∫ q, ⟪V q, roundGradient g q⟫_ℝ ∂sphereVolume n) = ∫ q, X q * g q ∂μ) ∧
    σ * (∫ q, ‖V q‖ ^ 2 ∂sphereVolume n) = ∫ q, a q * X q ∂μ ∧
    σ * (∫ q, H q ∂sphereVolume n) = 2 * (c * thresholdForm M a X) := by
  let μ := ENNReal.ofReal c • surfaceMeasure M
  let X := fun q => (σ / c) * b q
  have hcσ : c * (σ / c) = σ := mul_div_cancel₀ _ hc.ne'
  have hSurf (g : LocalAmbient n → ℝ) :
      (∫ q, X q * g q ∂μ) = σ * surfaceInner M b g := by
    change (∫ q, X q * g q ∂(ENNReal.ofReal c • surfaceMeasure M)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    simp_rw [X, mul_assoc]
    rw [integral_const_mul, ← mul_assoc, hcσ, surfaceInner]
  refine ⟨fun g hg => ?_, ?_, ?_⟩
  · rw [hCharge g hg, hSurf]
  · rw [hEnergy]
    have hs : (∫ q, a q * X q ∂μ) = ∫ q, X q * a q ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
    rw [hs, hSurf]
    congr 1
    unfold surfaceInner
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
  · rw [hReilly, thresholdForm_mul_right hM ha hb]
    calc
      σ * (2 * thresholdForm M a b) = 2 * (σ * thresholdForm M a b) := by ring
      _ = 2 * (c * ((σ / c) * thresholdForm M a b)) := by rw [← mul_assoc c, hcσ]

end

end YauGap.Geometry
