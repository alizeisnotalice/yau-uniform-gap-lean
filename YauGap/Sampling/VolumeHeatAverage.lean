module

public import YauGap.Sampling.VolumeHeat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Evolve the normalized trace measure of a comparison ball through the
heat kernel. The kernel may place its output in an ambient space. -/
noncomputable def volumeHeatAverage
    (κ : Kernel X Y) (μ : Measure X) (B : Set X) : Measure Y :=
  κ ∘ₘ ((μ B)⁻¹ • μ.restrict B)

theorem volumeHeatAverage_isProbabilityMeasure
    (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hmass : 0 < μ B) :
    IsProbabilityMeasure (volumeHeatAverage κ μ B) := by
  have : IsProbabilityMeasure ((μ B)⁻¹ • μ.restrict B) := by
    constructor
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hmass.ne' (measure_ne_top μ B)]
  unfold volumeHeatAverage
  infer_instance

/-- The normalized heat law's moment is the normalized integral of the
kernel moments over the original comparison ball. -/
theorem lintegral_volumeHeatAverage
    (κ : Kernel X Y) (μ : Measure X) [IsFiniteMeasure μ] (B : Set X)
    (hmass : 0 < μ B) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂volumeHeatAverage κ μ B) =
      ENNReal.ofReal (1 / μ.real B) * (∫⁻ x in B, (∫⁻ y, g y ∂κ x) ∂μ) := by
  have hm : 0 < μ.real B := ENNReal.toReal_pos hmass.ne' (measure_ne_top μ B)
  unfold volumeHeatAverage
  rw [Measure.lintegral_bind κ.aemeasurable hg.aemeasurable, lintegral_smul_measure, smul_eq_mul]
  rw [one_div, ENNReal.ofReal_inv_of_pos hm]
  simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)]

/-- A uniform bound for the kernel mass on the comparison ball passes
unchanged to the normalized heat law. -/
theorem volumeHeatAverage_mass_le_of_kernel_bound_ae
    (κ : Kernel X Y) (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (A : Set Y) (hA : MeasurableSet A)
    (hmass : 0 < μ B) (C : ℝ≥0∞) (h : ∀ᵐ x ∂μ.restrict B, κ x A ≤ C) :
    volumeHeatAverage κ μ B A ≤ C := by
  unfold volumeHeatAverage
  rw [Measure.bind_apply hA κ.aemeasurable, lintegral_smul_measure, smul_eq_mul]
  have hbound : (∫⁻ x in B, κ x A ∂μ) ≤ C * μ B := by
    rw [← setLIntegral_const]
    exact lintegral_mono_ae h
  calc
    (μ B)⁻¹ * (∫⁻ x in B, κ x A ∂μ) ≤ (μ B)⁻¹ * (C * μ B) := by gcongr
    _ = C := by
      rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel hmass.ne' (measure_ne_top μ B),
        one_mul]

theorem volumeHeatAverage_mass_le_of_kernel_bound
    (κ : Kernel X Y) (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hB : MeasurableSet B) (A : Set Y) (hA : MeasurableSet A)
    (hmass : 0 < μ B) (C : ℝ≥0∞) (h : ∀ x ∈ B, κ x A ≤ C) :
    volumeHeatAverage κ μ B A ≤ C :=
  volumeHeatAverage_mass_le_of_kernel_bound_ae κ μ B A hA hmass C ((ae_restrict_mem hB).mono h)

/-- The centered second heat increment from the original calculation. -/
noncomputable def volumeHeatFluctuation (κ : Kernel X X) (z : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((z y - z x) ^ 2) ∂κ x

theorem measurable_volumeHeatFluctuation (κ : Kernel X X) [IsSFiniteKernel κ]
    (z : X → ℝ) (hz : Measurable z) : Measurable (volumeHeatFluctuation κ z) := by
  have h : Measurable (Function.uncurry (fun x y => ENNReal.ofReal ((z y - z x) ^ 2))) :=
    (((hz.comp measurable_snd).sub (hz.comp measurable_fst)).pow_const _).ennreal_ofReal
  exact h.lintegral_kernel_prod_right'

/-- The normalized heat moment appearing in the pointwise volume
estimate, with the real mass normalization of the paper. -/
theorem lintegral_volumeHeatAverage_square_le_trace_add_fluctuation
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hmass : 0 < μ B) (z : X → ℝ) (hz : Measurable z) :
    (∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂volumeHeatAverage κ μ B) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) *
        (∫⁻ x in B, ENNReal.ofReal (z x ^ 2) + volumeHeatFluctuation κ z x ∂μ) := by
  rw [lintegral_volumeHeatAverage κ μ B hmass _ ((hz.pow_const _).ennreal_ofReal)]
  have hm := fun x => heat_second_moment_le_value_add_fluctuation (κ x) z hz (z x)
  calc
    ENNReal.ofReal (1 / μ.real B) * (∫⁻ x in B, ∫⁻ y, ENNReal.ofReal (z y ^ 2) ∂κ x ∂μ) ≤
        ENNReal.ofReal (1 / μ.real B) *
          (∫⁻ x in B, (2 : ℝ≥0∞) * (ENNReal.ofReal (z x ^ 2) + volumeHeatFluctuation κ z x) ∂μ) := by
      gcongr
      rw [mul_add]
      exact hm x
    _ = _ := by
      have hmeas : Measurable (fun x => ENNReal.ofReal (z x ^ 2) + volumeHeatFluctuation κ z x) :=
        ((hz.pow_const _).ennreal_ofReal).add (measurable_volumeHeatFluctuation κ z hz)
      rw [lintegral_const_mul _ hmeas]
      ac_rfl

variable [PseudoMetricSpace Y] [BorelSpace Y]

/-- A second-moment bound supplies the half-mass condition used in the
pointwise volume estimate. It applies directly to the normalized heat
law once the intrinsic heat spread estimate is supplied. -/
theorem probability_real_ball_mass_ge_half_of_second_moment
    (π : Measure Y) [IsProbabilityMeasure π] (y : Y) {R : ℝ} (hR : 0 < R)
    (hsecond : (∫⁻ v, ENNReal.ofReal (dist v y ^ 2) ∂π) ≤
      ENNReal.ofReal (R ^ 2) * (1 / 2 : ℝ≥0∞)) :
    1 / 2 ≤ π.real (ball y R) := by
  let C := ENNReal.ofReal (R ^ 2)
  let U := (ball y R)ᶜ
  have hCpos : 0 < C := ENNReal.ofReal_pos.2 (sq_pos_of_pos hR)
  have hCfinite : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hmoment : C * π U ≤ ∫⁻ v, ENNReal.ofReal (dist v y ^ 2) ∂π := by
    rw [← setLIntegral_const, ← lintegral_indicator measurableSet_ball.compl]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le
        (le_of_not_gt (show ¬dist v y < R from hv)) 2)
    · rw [indicator_of_notMem hv]
      exact zero_le
  have hhalf : π U ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      π U = C⁻¹ * (C * π U) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hCpos.ne' hCfinite, one_mul]
      _ ≤ C⁻¹ * (C * (1 / 2 : ℝ≥0∞)) := by
        exact mul_le_mul_of_nonneg_left (hmoment.trans hsecond) zero_le
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hCpos.ne' hCfinite, one_mul]
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top π U) (by norm_num)).2 hhalf
  change π.real U ≤ ((1 / 2 : ℝ≥0∞)).toReal at hreal
  norm_num [U, probReal_compl_eq_one_sub measurableSet_ball] at hreal
  linarith

end YauGap.Sampling
