module

public import YauGap.Rotation.ProjectorSmoothing
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Ball averages in ambient dimension n+1 cost the inverse radius in squared L² on
a measure with n-dimensional ball growth. This is the zeroth-order estimate in the
local trace argument. -/
theorem projector_ballAverage_trace_energy (n : ℕ) (hd : Module.finrank ℝ E = n + 1)
    {μ : Measure E} [SFinite μ] {r κ : ℝ} (hr : 0 < r) (_hκ : 0 ≤ κ)
    (hGrowth : ∀ z, μ (closedBall z r) ≤ ENNReal.ofReal (κ * r ^ n))
    {Y : E → W} (hYc : Continuous Y) (hY : MemLp Y 2 volume) :
    (∫⁻ y, ENNReal.ofReal (‖projectorLocalConvolution (fun _ ↦ 1) r Y y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal ((volume (closedBall (0 : E) 1)).toReal * κ / r) *
        ∫⁻ z, ENNReal.ofReal (‖Y z‖ ^ 2) := by
  let d := Module.finrank ℝ E
  let v := (volume (closedBall (0 : E) 1)).toReal
  let g (z : E) := ‖Y z‖ ^ 2
  let p (z : E) := ENNReal.ofReal (g z)
  let D : Set (E × E) := {b | dist b.2 b.1 ≤ r}
  let k (y z : E) := D.indicator (fun b ↦ p b.2) (y, z)
  have hgm : Measurable g := (hYc.norm.pow 2).measurable
  have hInt : Integrable g volume := hY.integrable_norm_pow (by decide)
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hgr (z : E) : 0 ≤ g z := sq_nonneg _
  have hk : Measurable (Function.uncurry k) :=
    ((hgm.ennreal_ofReal).comp measurable_snd).indicator
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have hrow (y z : E) : k y z = (closedBall y r).indicator p z := rfl
  have hcol (y z : E) : k y z = (closedBall z r).indicator (fun _ ↦ p z) y := by
    classical
    simp only [k, D, indicator_apply, mem_ofPred_eq, mem_closedBall, dist_comm z y]
  have hPt (y : E) :
      ‖projectorLocalConvolution (fun _ ↦ 1) r Y y‖ ^ 2 ≤ (v / r ^ d) * ∫ z in closedBall y r, g z := by
    have h := projectorLocalConvolution_sq_le (φ := fun _ : E ↦ (1 : ℝ)) continuous_const
      (K := 1) zero_le_one (by simp) hr hY y
    simp only [one_pow, one_mul] at h
    calc
      _ ≤ (v * ∫ z in closedBall y r, g z) / r ^ d :=
        (le_div_iff₀ (pow_pos hr _)).mpr (by rw [mul_comm]; exact h)
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (v / r ^ d) * (∫⁻ z, k y z) ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (‖projectorLocalConvolution (fun _ ↦ 1) r Y y‖ ^ 2) ≤
        ENNReal.ofReal (v / r ^ d) * (∫⁻ z, k y z)
      have heq : (∫⁻ z, k y z) = ENNReal.ofReal (∫ z in closedBall y r, g z) := by
        simp_rw [hrow]
        rw [lintegral_indicator isClosed_closedBall.measurableSet,
          ofReal_integral_eq_lintegral_ofReal hInt.integrableOn (Filter.Eventually.of_forall hgr)]
      rw [heq, ← ENNReal.ofReal_mul (div_nonneg hv (pow_nonneg hr.le _))]
      exact ENNReal.ofReal_le_ofReal (hPt y)
    _ = ENNReal.ofReal (v / r ^ d) * ∫⁻ z, ∫⁻ y, k y z ∂μ := by
      have hf : Measurable (fun y : E ↦ ∫⁻ z, k y z) := hk.lintegral_prod_right'
      rw [lintegral_const_mul _ hf, lintegral_lintegral_swap hk.aemeasurable]
    _ ≤ ENNReal.ofReal (v / r ^ d) * ∫⁻ z, p z * ENNReal.ofReal (κ * r ^ n) := by
      apply mul_le_mul' (le_refl _)
      apply lintegral_mono
      intro z
      simp_rw [hcol]
      rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
      exact mul_le_mul' (le_refl _) (hGrowth z)
    _ = _ := by
      have hp : Measurable p := hgm.ennreal_ofReal
      simp_rw [show ∀ z, p z * ENNReal.ofReal (κ * r ^ n) =
        ENNReal.ofReal (κ * r ^ n) * p z from fun z ↦ mul_comm _ _]
      rw [lintegral_const_mul _ hp, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hv (pow_nonneg hr.le _))]
      have he : v / r ^ d * (κ * r ^ n) = v * κ / r := by
        dsimp only [d]
        rw [hd, pow_succ]
        field_simp
      rw [he]

end

end YauGap.Rotation
