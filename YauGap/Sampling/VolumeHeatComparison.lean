module

public import YauGap.Sampling.VolumeHeatBarrier
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-- The parabolic residual for the scalar barrier in squared chord
distance, where `g` stands for the intrinsic squared gradient of that
distance function. -/
noncomputable def volumeHeatParabolicResidual (n : ℕ) (ρ s w g : ℝ) : ℝ :=
  deriv (fun t => volumeHeatBarrier n ρ t w) s -
    deriv (volumeHeatBarrier n ρ s) w * (2 * (n : ℝ) - (n : ℝ) * w) -
    deriv (deriv (volumeHeatBarrier n ρ s)) w * g

/-- The barrier is a supersolution when the minimal chord-distance
Laplacian and gradient upper estimate are substituted. -/
theorem volumeHeatParabolicResidual_nonneg {n : ℕ} (hn : 0 < n)
    {ρ s w g : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hg : g ≤ 4 * w) :
    0 ≤ volumeHeatParabolicResidual n ρ s w g := by
  let ξ := volumeHeatBarrierRadius n ρ s
  have hξ : 0 < ξ := hs.trans_le (time_le_volumeHeatBarrierRadius hn ρ)
  rw [volumeHeatParabolicResidual, (hasDerivAt_volumeHeatBarrier_time hn ρ s w hξ).deriv,
    (hasDerivAt_volumeHeatBarrier_distance n ρ s w).deriv,
    (hasDerivAt_deriv_volumeHeatBarrier_distance n ρ s w).deriv]
  change 0 ≤ volumeHeatBarrier n ρ s w * ((n : ℝ) ^ 2 / 2 -
    (n : ℝ) * (1 + (n : ℝ) * ξ) / (2 * ξ) +
    w * (1 + (n : ℝ) * ξ) / (4 * ξ ^ 2)) -
    (-(1 / (4 * ξ)) * volumeHeatBarrier n ρ s w) * (2 * (n : ℝ) - (n : ℝ) * w) -
    ((1 / (4 * ξ)) ^ 2 * volumeHeatBarrier n ρ s w) * g
  have h_eq : volumeHeatBarrier n ρ s w * ((n : ℝ) ^ 2 / 2 -
    (n : ℝ) * (1 + (n : ℝ) * ξ) / (2 * ξ) +
    w * (1 + (n : ℝ) * ξ) / (4 * ξ ^ 2)) -
    (-(1 / (4 * ξ)) * volumeHeatBarrier n ρ s w) * (2 * (n : ℝ) - (n : ℝ) * w) -
    ((1 / (4 * ξ)) ^ 2 * volumeHeatBarrier n ρ s w) * g =
    volumeHeatBarrier n ρ s w * ((n : ℝ) ^ 2 / 2 -
      (n : ℝ) * (1 + (n : ℝ) * ξ) / (2 * ξ) +
      (2 * (n : ℝ) - (n : ℝ) * w) / (4 * ξ) +
      w * (1 + (n : ℝ) * ξ) / (4 * ξ ^ 2) - g / (16 * ξ ^ 2)) := by
    field_simp [hξ.ne']
    <;> ring
  have h_nonneg : 0 ≤ volumeHeatBarrier n ρ s w := by
    unfold volumeHeatBarrier
    change 0 ≤ Real.exp (1 / 4 + (n : ℝ) ^ 2 * s / 2) * ρ ^ n *
      ξ ^ (-(n : ℝ) / 2) * Real.exp (-w / (4 * ξ))
    positivity
  rw [h_eq]
  exact mul_nonneg h_nonneg (volumeHeatBarrier_residual_nonneg n hξ hg)

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- From the heat interpolation derivative rule and its endpoint
continuity, the positive barrier dominates the evolved ball indicator.
The derivative rule is stated for the genuine time interpolation,
without assuming the desired comparison. -/
theorem kernel_ball_le_volumeHeatBarrier_of_differentiation
    (κ : ℝ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (h_zero : ∀ y, κ 0 y = Measure.dirac y) (y x : X)
    {n : ℕ} (hn : 0 < n) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (g : X → ℝ) (hg : ∀ v, g v ≤ 4 * dist v x ^ 2)
    (h_init : Integrable (fun v => volumeHeatBarrier n ρ 0 (dist v x ^ 2)) (κ T y))
    (h_cont : ContinuousOn (fun s => ∫ v, volumeHeatBarrier n ρ s (dist v x ^ 2) ∂κ (T - s) y)
      (Icc 0 T))
    (h_diff : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun s => ∫ v, volumeHeatBarrier n ρ s (dist v x ^ 2) ∂κ (T - s) y)
        (∫ v, volumeHeatParabolicResidual n ρ s (dist v x ^ 2) (g v) ∂κ (T - s) y) s) :
    κ T y (ball x ρ) ≤ ENNReal.ofReal (volumeHeatBarrier n ρ T (dist y x ^ 2)) := by
  let F (s : ℝ) (v : X) := volumeHeatBarrier n ρ s (dist v x ^ 2)
  let H (s : ℝ) := ∫ v, F s v ∂κ (T - s) y
  have h_mon : MonotoneOn H (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s => ∫ v, volumeHeatParabolicResidual n ρ s (dist v x ^ 2) (g v) ∂κ (T - s) y)
      h_cont ?_ ?_
    · intro s hs
      exact (h_diff s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt
    · intro s hs
      have h_s : 0 < s := (mem_Ioo.1 (by simpa only [interior_Icc] using hs)).1
      exact integral_nonneg (fun v => volumeHeatParabolicResidual_nonneg hn hρ h_s (hg v))
  have h_end : H 0 ≤ H T := h_mon ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have h_final : H T = F T y := by
    dsimp only [H]
    rw [sub_self, h_zero]
    exact integral_dirac' _ _ (by
      unfold F volumeHeatBarrier
      exact (measurable_const.mul (Real.measurable_exp.comp
        ((((measurable_id.dist measurable_const).pow_const _).neg).div_const _))).stronglyMeasurable)
  have h_init_nonneg (v : X) : 0 ≤ F 0 v := by
    unfold F volumeHeatBarrier
    rw [volumeHeatBarrierRadius_zero]
    positivity
  calc
    κ T y (ball x ρ) = ∫⁻ v, (ball x ρ).indicator (fun _ => (1 : ℝ≥0∞)) v ∂κ T y := by
      rw [lintegral_indicator_const measurableSet_ball, one_mul]
    _ ≤ ∫⁻ v, ENNReal.ofReal (F 0 v) ∂κ T y := by
      classical
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ ball x ρ
      · rw [indicator_of_mem hv]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_volumeHeatBarrier_zero hρ
          (pow_le_pow_left₀ dist_nonneg (mem_ball.1 hv).le 2))
      · rw [indicator_of_notMem hv]
        exact zero_le
    _ = ENNReal.ofReal (H 0) := by
      dsimp only [H]
      rw [sub_zero, ofReal_integral_eq_lintegral_ofReal h_init (Eventually.of_forall h_init_nonneg)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h_end.trans_eq h_final)


/-- The intrinsic heat generator identity for squared chord distance
implies its expected linear-in-time broadening under the actual kernel. -/
theorem kernel_chord_secondMoment_le_of_differentiation
    (κ : ℝ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (h_zero : ∀ y, κ 0 y = Measure.dirac y) (y x : X) (n : ℕ)
    {T : ℝ} (hT : 0 < T)
    (h_int : ∀ s ∈ Icc 0 T, Integrable (fun v => dist v x ^ 2) (κ s y))
    (h_cont : ContinuousOn (fun s => ∫ v, dist v x ^ 2 ∂κ s y) (Icc 0 T))
    (h_diff : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => ∫ v, dist v x ^ 2 ∂κ s y)
      (∫ v, 2 * (n : ℝ) - (n : ℝ) * dist v x ^ 2 ∂κ s y) s) :
    (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ T y) ≤
      ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * T) := by
  let I (s : ℝ) := ∫ v, dist v x ^ 2 ∂κ s y
  let H (s : ℝ) := 2 * (n : ℝ) * s - I s
  let D (s : ℝ) := 2 * (n : ℝ) - ∫ v, 2 * (n : ℝ) - (n : ℝ) * dist v x ^ 2 ∂κ s y
  have h_H : ContinuousOn H (Icc 0 T) := (continuous_const.mul continuous_id).continuousOn.sub h_cont
  have h_mon : MonotoneOn H (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (f' := D) h_H ?_ ?_
    · intro s hs
      have h_eq : H = (fun s : ℝ => 2 * (n : ℝ) * s) -
          (fun s => ∫ v, dist v x ^ 2 ∂κ s y) := by
        funext t
        rfl
      rw [h_eq]
      simpa only [id_eq, mul_one, D] using
        (((hasDerivAt_id s).const_mul (2 * (n : ℝ))).sub
          (h_diff s (by simpa only [interior_Icc] using hs))).hasDerivWithinAt
    · intro s hs
      have hs' : s ∈ Ioo (0 : ℝ) T := by simpa only [interior_Icc] using hs
      have hint := h_int s ⟨hs'.1.le, hs'.2.le⟩
      have h_le : (∫ v, 2 * (n : ℝ) - (n : ℝ) * dist v x ^ 2 ∂κ s y) ≤
          ∫ _ : X, 2 * (n : ℝ) ∂κ s y := by
        apply integral_mono ((integrable_const _).sub (hint.const_mul _)) (integrable_const _)
        intro v
        exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      apply sub_nonneg.2
      simpa using h_le
  have h_end := h_mon (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
    (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hT.le
  have h_init : I 0 = dist y x ^ 2 := by
    dsimp only [I]
    rw [h_zero]
    exact integral_dirac' _ _ (((continuous_id.dist continuous_const).pow 2).measurable.stronglyMeasurable)
  have h_real : I T ≤ dist y x ^ 2 + 2 * (n : ℝ) * T := by
    change 2 * (n : ℝ) * 0 - I 0 ≤ 2 * (n : ℝ) * T - I T at h_end
    rw [h_init] at h_end
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (h_int T ⟨hT.le, le_rfl⟩)
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h_real

end YauGap.Sampling
