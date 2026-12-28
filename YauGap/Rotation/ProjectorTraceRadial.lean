module

public import YauGap.Rotation.ProjectorMollifierDerivative
public import YauGap.Rotation.ProjectorTraceAverage

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The line-segment estimate, with the segment parameter squared so that the
first-derivative estimate at radius a²r carries a factor a. -/
theorem projector_trace_radial_segment {Y : E → W} (hY : ContDiff ℝ 1 Y)
    (x z : E) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ 1) :
    ‖Y (x + r • z) - Y x‖ ≤
      ∫ a in Ioc (0 : ℝ) 1, 2 * a * r * ‖fderiv ℝ Y (x + (a ^ 2 * r) • z)‖ := by
  let A := fderiv ℝ Y
  let γ (a : ℝ) := x + (a ^ 2 * r) • z
  let dγ (a : ℝ) := (2 * a * r) • z
  have hg (a : ℝ) : HasDerivAt γ (dγ a) a := by
    have hp := (((hasDerivAt_id' a).pow 2).mul_const r).smul_const z
    have h := hp.const_add x
    simpa only [γ, dγ, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one,
      Pi.pow_apply] using h
  have hf (a : ℝ) : HasDerivAt (Y ∘ γ) (A (γ a) (dγ a)) a :=
    (hY.differentiable (by decide) (γ a)).hasFDerivAt.comp_hasDerivAt a (hg a)
  have hcγ : Continuous γ := continuous_const.add
    (((continuous_id.pow 2).mul continuous_const).smul continuous_const)
  have hcdγ : Continuous dγ :=
    ((continuous_const.mul continuous_id).mul continuous_const).smul continuous_const
  have hcA : Continuous (fun a : ℝ ↦ A (γ a)) :=
    (hY.continuous_fderiv (by decide)).comp hcγ
  have hc : Continuous (fun a ↦ A (γ a) (dγ a)) := hcA.clm_apply hcdγ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ ↦ hf a)
    (hc.intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hFTC
  have hFTC' : (∫ a in Ioc (0 : ℝ) 1, A (γ a) (dγ a)) = Y (x + r • z) - Y x := by
    simpa only [Function.comp_apply, γ, one_pow, one_mul, zero_pow two_ne_zero, zero_mul,
      zero_smul, add_zero] using hFTC
  have hInt (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Ioc (0 : ℝ) 1) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNorm (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :
      ‖A (γ a) (dγ a)‖ ≤ 2 * a * r * ‖A (γ a)‖ := by
    have hnonneg : 0 ≤ 2 * a * r := mul_nonneg (mul_nonneg (by norm_num) ha.1.le) hr
    have hd : ‖dγ a‖ ≤ 2 * a * r := by
      change ‖(2 * a * r) • z‖ ≤ 2 * a * r
      rw [norm_smul, Real.norm_of_nonneg hnonneg]
      exact mul_le_of_le_one_right hnonneg hz
    exact ((A (γ a)).le_opNorm (dγ a)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd (norm_nonneg (A (γ a))))
  rw [← hFTC']
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (hInt _ hc.norm) (hInt _ ((continuous_const.mul continuous_id
    |>.mul continuous_const).mul hcA.norm))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact hNorm a ha

/-- A pointwise trace estimate in terms of the ambient ball averages of the test and
its derivative. The radial factor a permits a nonsingular L² summation over scales. -/
theorem projector_trace_radial_pointwise {m : Measure E} [IsProbabilityMeasure m]
    (hm : ∀ᵐ z ∂m, z ∈ closedBall (0 : E) 1) {Y : E → W} (hY : ContDiff ℝ 1 Y)
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ‖Y x‖ ≤ projectorAverageTranslations m r (fun z ↦ ‖Y z‖) x +
      2 * r * (∫ a in Ioc (0 : ℝ) 1, a *
        projectorAverageTranslations m (a ^ 2 * r) (fun z ↦ ‖fderiv ℝ Y z‖) x) := by
  let mI : Measure ℝ := volume.restrict (Ioc 0 1)
  have hProb : IsProbabilityMeasure mI := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]⟩
  let A := fderiv ℝ Y
  let k := closedBall (0 : E) 1
  let G (z : E) (a : ℝ) := 2 * a * r * ‖A (x + (a ^ 2 * r) • z)‖
  have hSeg : Continuous (fun p : E × ℝ ↦ x + (p.2 ^ 2 * r) • p.1) :=
    continuous_const.add (((continuous_snd.pow 2).mul continuous_const).smul continuous_fst)
  have hGc : Continuous (Function.uncurry G) :=
    ((continuous_const.mul continuous_snd).mul continuous_const).mul
      ((hY.continuous_fderiv (by decide)).comp hSeg).norm
  have hmI : ∀ᵐ a ∂mI, a ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ha ↦ Ioc_subset_Icc_self ha
  have hProdMem : ∀ᵐ p ∂m.prod mI, p ∈ k ×ˢ Icc (0 : ℝ) 1 :=
    (ae_prod_mem_iff_ae_ae_mem (isClosed_closedBall.measurableSet.prod measurableSet_Icc)).mpr <|
      hm.mono fun z hz ↦ hmI.mono fun a ha ↦ ⟨hz, ha⟩
  have hProd : Integrable (Function.uncurry G) (m.prod mI) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hProdMem]
    have hK : IsCompact (k ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    exact hGc.continuousOn.integrableOn_compact hK
  have hYInt : Integrable (fun z ↦ ‖Y (x + r • z)‖) m := by
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact (((hY.continuous.comp (continuous_const.add
      (continuous_const.smul continuous_id))).norm).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
  have hPoint : ∀ᵐ z ∂m, ‖Y x‖ ≤ ‖Y (x + r • z)‖ + ∫ a, G z a ∂mI := by
    filter_upwards [hm] with z hz
    have hz' : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hs := projector_trace_radial_segment hY x z hr hz'
    calc
      _ ≤ ‖Y (x + r • z)‖ + ‖Y x - Y (x + r • z)‖ := by
        simpa only [sub_add_cancel, add_comm ‖Y x - Y (x + r • z)‖] using
          norm_add_le (Y x - Y (x + r • z)) (Y (x + r • z))
      _ ≤ _ := by
        rw [norm_sub_rev]
        have hs' : ‖Y (x + r • z) - Y x‖ ≤ ∫ a, G z a ∂mI := hs
        exact add_le_add_right hs' _
  calc
    _ = ∫ _ : E, ‖Y x‖ ∂m := by simp only [integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    _ ≤ ∫ z, ‖Y (x + r • z)‖ + ∫ a, G z a ∂mI ∂m :=
      integral_mono_ae (integrable_const _) (hYInt.add hProd.integral_prod_left) hPoint
    _ = (∫ z, ‖Y (x + r • z)‖ ∂m) + ∫ a, ∫ z, G z a ∂m ∂mI := by
      have hGi : Integrable (fun z : E ↦ ∫ a, G z a ∂mI) m := hProd.integral_prod_left
      have hi : (∫ z, ∫ a, G z a ∂mI ∂m) = ∫ a, ∫ z, G z a ∂m ∂mI :=
        integral_integral_swap hProd
      exact (integral_add hYInt hGi).trans (congrArg (_ + ·) hi)
    _ = _ := by
      have hInt (a : ℝ) : (∫ z, G z a ∂m) =
          (2 * r) * (a * projectorAverageTranslations m (a ^ 2 * r) (fun z ↦ ‖A z‖) x) := by
        rw [show (fun z ↦ G z a) = fun z ↦ (2 * a * r) * ‖A (x + (a ^ 2 * r) • z)‖ from rfl,
          integral_const_mul, projectorAverageTranslations]
        ring
      simp_rw [hInt]
      rw [integral_const_mul]
      rfl

end

end YauGap.Rotation
