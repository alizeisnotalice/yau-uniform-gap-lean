module

public import YauGap.Geometry.ReillyChoiWang

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory
open MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The intrinsic bilinear form at the Choi–Wang threshold, evaluated
with the induced area. -/
def thresholdForm (M : Set (LocalAmbient n)) (f g : LocalAmbient n → ℝ) : ℝ :=
  dirichletForm M f g - ((n : ℝ) / 2) * surfaceInner M f g

theorem thresholdForm_nonneg_of_mean_zero (hThreshold : (n : ℝ) / 2 ≤ firstRayleighValue M)
    {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hMean : (∫ q, f q ∂surfaceMeasure M) = 0) :
    0 ≤ thresholdForm M f f := by
  rw [thresholdForm, surfaceInner_self, dirichletForm_self, sub_nonneg]
  have hMass : 0 ≤ surfaceMass M f := integral_nonneg (fun _ => sq_nonneg _)
  rcases hMass.eq_or_lt with hZero | hPos
  · rw [← hZero, mul_zero]
    exact dirichletEnergy_nonneg M f
  · exact (le_div_iff₀ hPos).mp (hThreshold.trans (firstRayleighValue_le ⟨hf, hMean, hPos⟩))

/-- Subtracting the genuine area average gives an admissible zero-mean function. -/
theorem centered_thresholdForm_nonneg (hM : Hypersurface M)
    (hThreshold : (n : ℝ) / 2 ≤ firstRayleighValue M) {f : LocalAmbient n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    let m := ((surfaceMeasure M) univ).toReal
    let a := (∫ q, f q ∂surfaceMeasure M) / m
    let g := fun q => f q - a
    0 ≤ thresholdForm M g g := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let m := ((surfaceMeasure M) univ).toReal
  let a := (∫ q, f q ∂surfaceMeasure M) / m
  let g := fun q => f q - a
  have hm : 0 < m := ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  change 0 ≤ thresholdForm M g g
  apply thresholdForm_nonneg_of_mean_zero hThreshold (hf.sub contDiff_const)
  change (∫ q, f q - a ∂surfaceMeasure M) = 0
  rw [integral_sub (surface_integrable_of_continuousOn hM hf.continuous.continuousOn)
    (integrable_const a), integral_const, smul_eq_mul]
  change (∫ q, f q ∂surfaceMeasure M) - m * ((∫ q, f q ∂surfaceMeasure M) / m) = 0
  rw [mul_div_cancel₀ _ hm.ne', sub_self]


/-- Subtracting a constant from the trace preserves its threshold pairing with a
mean-zero charge. -/
theorem thresholdForm_sub_const_left_of_mean_zero
    (hM : Hypersurface M) {f g : LocalAmbient n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hMean : (∫ q, g q ∂surfaceMeasure M) = 0) (d : ℝ) :
    thresholdForm M (fun q => f q - d) g = thresholdForm M f g := by
  unfold thresholdForm dirichletForm
  simp_rw [surfaceGradient_sub_const]
  have hI :
      surfaceInner M (fun q => f q - d) g = surfaceInner M f g := by
    unfold surfaceInner
    simp only [sub_mul]
    have hProd : Integrable (fun q => f q * g q) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hf.mul hg).continuousOn
    have hD : Integrable (fun q => d * g q) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (continuous_const.mul hg).continuousOn
    rw [integral_sub hProd hD, integral_const_mul, hMean, mul_zero, sub_zero]
  rw [hI]

end

end YauGap.Geometry
