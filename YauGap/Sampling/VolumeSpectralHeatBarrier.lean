module

public import YauGap.Sampling.VolumeHeatComparison
public import YauGap.Sampling.VolumeHeatDuhamel
public import YauGap.Sampling.VolumeHeatProfile
public import YauGap.Sampling.VolumeHeatScalarChain
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set YauGap.Resolvent
open scoped ContDiff ENNReal NNReal Topology

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem continuous_volumeHeatBarrierRadius (n : ℕ) (ρ : ℝ) :
    Continuous (volumeHeatBarrierRadius n ρ) := by
  unfold volumeHeatBarrierRadius
  fun_prop

theorem contDiff_volumeHeatBarrier_profile (n : ℕ) (ρ s : ℝ) :
    ContDiff ℝ ∞ (volumeHeatBarrier n ρ s) := by
  let ξ := volumeHeatBarrierRadius n ρ s
  let C := Real.exp (1 / 4 + (n : ℝ) ^ 2 * s / 2) * ρ ^ n * ξ ^ (-(n : ℝ) / 2)
  change ContDiff ℝ ∞ (fun w => C * Real.exp (-w / (4 * ξ)))
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const _))

private theorem volumeHeatBarrierRadius_pos_of_nonneg {n : ℕ} (hn : 0 < n) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) : 0 < volumeHeatBarrierRadius n ρ s := by
  unfold volumeHeatBarrierRadius
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hρ) (Real.exp_pos _))
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) (Nat.cast_nonneg n))

/-- The explicit heat barrier compares against the actual spectral heat
in surface L². The argument uses its genuine weak generator and
positivity. -/
theorem volumeSurfaceSpectralHeat_le_barrier (hM : Hypersurface M) (hn : 0 < n)
    (p : E (n + 2)) (hp : ‖p‖ = 1) {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    let q := volumeSquaredChord p
    let F := volumeHeatBarrier n ρ
    let U (s : ℝ) := surfaceL2 hM (fun x => F s (q x))
      ((contDiff_volumeHeatBarrier_profile n ρ s).continuous.comp (contDiff_volumeSquaredChord p).continuous)
    volumeSurfaceSpectralHeat hM (Real.toNNReal T) (U 0) ≤ U T := by
  let q := volumeSquaredChord p
  let ξ := volumeHeatBarrierRadius n ρ
  let F := volumeHeatBarrier n ρ
  let F' (s w : ℝ) := F s w * ((n : ℝ) ^ 2 / 2 -
    (n : ℝ) * (1 + (n : ℝ) * ξ s) / (2 * ξ s) +
    w * (1 + (n : ℝ) * ξ s) / (4 * (ξ s) ^ 2))
  let I := {s : ℝ | 0 < ξ s}
  let K := Icc (0 : ℝ) 4
  have hq := contDiff_volumeSquaredChord p
  have hL : ContDiff ℝ ∞ (fun x => 2 * (n : ℝ) - (n : ℝ) * q x) :=
    contDiff_const.sub (contDiff_const.mul hq)
  have h_qK : ∀ x ∈ M, q x ∈ K := by
    intro x hx
    have h_bound : ‖x - p‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [hp, hM.2.2.1 x hx]; norm_num)
    refine ⟨sq_nonneg _, ?_⟩
    change ‖x - p‖ ^ 2 ≤ 4
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_bound 2
      _ = 4 := by norm_num
  have hξc := continuous_volumeHeatBarrierRadius n ρ
  have h_I : IsOpen I := isOpen_lt continuous_const hξc
  have h_times : Icc (0 : ℝ) T ⊆ I := fun s hs => volumeHeatBarrierRadius_pos_of_nonneg hn hρ hs.1
  have h_F (s : ℝ) : ContDiff ℝ ∞ (F s) := contDiff_volumeHeatBarrier_profile n ρ s
  have h_F' (s : ℝ) : Continuous (F' s) := by
    dsimp only [F']
    exact (h_F s).continuous.mul
      (continuous_const.add ((continuous_id.mul continuous_const).div_const _))
  have h_D (s : ℝ) (hs : s ∈ I) (w : ℝ) : HasDerivAt (fun s' => F s' w) (F' s w) s :=
    hasDerivAt_volumeHeatBarrier_time hn ρ s w hs
  have h_cont : ContinuousOn (Function.uncurry F') (I ×ˢ K) := by
    have hξ : ContinuousOn (fun z : ℝ × ℝ => ξ z.1) (I ×ˢ K) :=
      (hξc.comp continuous_fst).continuousOn
    have hξ₀ (z : ℝ × ℝ) (hz : z ∈ I ×ˢ K) : ξ z.1 ≠ 0 := (show 0 < ξ z.1 from hz.1).ne'
    have h_Fcont : ContinuousOn (Function.uncurry F) (I ×ˢ K) := by
      change ContinuousOn (fun z : ℝ × ℝ =>
        Real.exp (1 / 4 + (n : ℝ) ^ 2 * z.1 / 2) * ρ ^ n * ξ z.1 ^ (-(n : ℝ) / 2) *
          Real.exp (-z.2 / (4 * ξ z.1))) (I ×ˢ K)
      refine (((by fun_prop : ContinuousOn
        (fun z : ℝ × ℝ => Real.exp (1 / 4 + (n : ℝ) ^ 2 * z.1 / 2) * ρ ^ n) (I ×ˢ K))).mul
          (hξ.rpow_const (fun z hz => Or.inl (hξ₀ z hz)))).mul ?_
      have h_expInput : ContinuousOn (fun z : ℝ × ℝ => -z.2 / (4 * ξ z.1)) (I ×ˢ K) :=
        continuous_snd.neg.continuousOn.div (continuousOn_const.mul hξ)
          (fun z hz => mul_ne_zero (by norm_num) (hξ₀ z hz))
      exact Real.continuous_exp.comp_continuousOn h_expInput
    have h₁ : ContinuousOn (fun z : ℝ × ℝ => 1 + (n : ℝ) * ξ z.1) (I ×ˢ K) :=
      continuousOn_const.add (continuousOn_const.mul hξ)
    have h₂ : ContinuousOn (fun z : ℝ × ℝ => (n : ℝ) * (1 + (n : ℝ) * ξ z.1) / (2 * ξ z.1))
        (I ×ˢ K) :=
      (continuousOn_const.mul h₁).div (continuousOn_const.mul hξ)
        (fun z hz => mul_ne_zero (by norm_num) (hξ₀ z hz))
    have h₃ : ContinuousOn (fun z : ℝ × ℝ => z.2 * (1 + (n : ℝ) * ξ z.1) / (4 * (ξ z.1) ^ 2))
        (I ×ˢ K) :=
      (continuous_snd.continuousOn.mul h₁).div (continuousOn_const.mul (hξ.pow 2))
        (fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero _ (hξ₀ z hz)))
    exact h_Fcont.mul ((continuousOn_const.sub h₂).add h₃)
  obtain ⟨G, hG, hG_eq⟩ := exists_volumeGradientSquare_representative hM q hq
  let U (s : ℝ) := surfaceL2 hM (fun x => F s (q x)) ((h_F s).continuous.comp hq.continuous)
  let U' (s : ℝ) := surfaceL2 hM (fun x => F' s (q x)) ((h_F' s).comp hq.continuous)
  let L (s : ℝ) (x : E (n + 2)) := deriv (F s) (q x) * (2 * (n : ℝ) - (n : ℝ) * q x) +
    deriv (deriv (F s)) (q x) * G x
  choose hf h_lap h_gen using fun s : ℝ => volumeWeakHeatGenerator_comp_scalar hM (F s)
    (h_F s) q (fun x => 2 * (n : ℝ) - (n : ℝ) * q x) G hq hL
    (isLaplacian_volumeSquaredChord hM p hp) hG hG_eq
  let V (s : ℝ) := surfaceL2 hM (L s) (h_lap s).continuous
  have h_U (s : ℝ) (hs : s ∈ I) : HasDerivAt U (U' s) s :=
    hasDerivAt_surfaceL2_of_volumeProfile hM q hq.continuous F F'
      (fun r => (h_F r).continuous) h_F' h_I hs isCompact_Icc h_qK
      (fun r hr w _ => h_D r hr w) h_cont
  have h_res (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (U' s - V s) x := by
    have h_on : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    filter_upwards [h_on, Lp.coeFn_sub (U' s) (V s),
      surfaceL2_ae hM (fun x => F' s (q x)) ((h_F' s).comp hq.continuous),
      surfaceL2_ae hM (L s) (h_lap s).continuous] with x hx h_sub h_U' h_V
    rw [h_sub, Pi.sub_apply, h_U', h_V]
    have hGx : G x = ‖surfaceGradient M q x‖ ^ 2 := hG_eq hx
    change 0 ≤ F' s (q x) - (deriv (F s) (q x) * (2 * (n : ℝ) - (n : ℝ) * q x) +
      deriv (deriv (F s)) (q x) * G x)
    rw [hGx, ← (h_D s (h_times ⟨hs.1.le, hs.2.le⟩) (q x)).deriv, sub_add_eq_sub_sub]
    exact volumeHeatParabolicResidual_nonneg hn hρ hs.1
      (surfaceGradient_volumeSquaredChord_norm_sq_le hM p hx)
  exact volumeSurfaceSpectralHeat_le_of_supersolution hM U U' V hT
    (fun s hs => (h_U s (h_times hs)).continuousAt.continuousWithinAt)
    (fun s hs => h_U s (h_times ⟨hs.1.le, hs.2.le⟩))
    (fun s _ => h_gen s) h_res

/-- The heat of a ball indicator has the manuscript's uniform
power-growth bound for the actual spectral operator. -/
theorem volumeSurfaceSpectralHeat_ball_upper (hM : Hypersurface M) (hn : 0 < n)
    (p : E (n + 2)) (hp : ‖p‖ = 1) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ χ : ScalarL2 M, (χ : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] (ball p ρ).indicator (fun _ => 1) ∧
      ∀ᵐ x ∂surfaceMeasure M,
        (volumeSurfaceSpectralHeat hM (Real.toNNReal (r ^ 2)) χ) x ≤
          Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * (ρ / r) ^ n := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let χ : ScalarL2 M := indicatorConstLp 2 measurableSet_ball.nullMeasurableSet
    (measure_ne_top (surfaceMeasure M) (ball p ρ)) 1
  have hχ : (χ : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] (ball p ρ).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  refine ⟨χ, hχ, ?_⟩
  let q := volumeSquaredChord p
  let F := volumeHeatBarrier n ρ
  let U (s : ℝ) := surfaceL2 hM (fun x => F s (q x))
    ((contDiff_volumeHeatBarrier_profile n ρ s).continuous.comp (contDiff_volumeSquaredChord p).continuous)
  let T := r ^ 2
  let P := volumeSurfaceSpectralHeat hM (Real.toNNReal T)
  have hU (s : ℝ) : (U s : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] fun x => F s (q x) :=
    surfaceL2_ae hM _ _
  have h_initial : χ ≤ U 0 := by
    apply (Lp.coeFn_le _ _).1
    filter_upwards [hχ, hU 0] with x hx hy
    rw [hx, hy]
    by_cases h : x ∈ ball p ρ
    · rw [indicator_of_mem h]
      have h_dist : ‖x - p‖ ≤ ρ := by simpa only [dist_eq_norm] using (mem_ball.1 h).le
      exact one_le_volumeHeatBarrier_zero hρ (pow_le_pow_left₀ (norm_nonneg _) h_dist 2)
    · rw [indicator_of_notMem h]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hρ.le _))
        (Real.rpow_nonneg (volumeHeatBarrierRadius_pos_of_nonneg hn hρ le_rfl).le _)) (Real.exp_nonneg _)
  have h_image : P χ ≤ P (U 0) := by
    rw [← sub_nonneg, ← map_sub]
    exact (Lp.coeFn_nonneg _).1 (volumeSurfaceSpectralHeat_nonneg hM T.toNNReal (U 0 - χ)
      ((Lp.coeFn_nonneg _).2 (sub_nonneg.mpr h_initial)))
  have h_comparison : P (U 0) ≤ U T := volumeSurfaceSpectralHeat_le_barrier hM hn p hp hρ (by positivity)
  filter_upwards [(Lp.coeFn_le _ _).2 (h_image.trans h_comparison), hU T] with x hx hy
  rw [hy] at hx
  exact hx.trans (volumeHeatBarrier_at_square_le hn hρ hr hr₁ (sq_nonneg _))

end YauGap.Sampling
