module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace YauGap.Spectral

/-- A cutoff written using the strict upper tail of the radial test.
Taking the cutoff constant below its support allows a radial mass at zero. -/
noncomputable def normalChainRadialCutoff (b : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioo 0 (Real.pi / 2), (Ioi s).indicator b t

private theorem radial_cutoff_eq_interval {b : ℝ → ℝ}
    (hSupp : support b ⊆ Ioo 0 (Real.pi / 2)) (s : ℝ) :
    normalChainRadialCutoff b s = ∫ t in s..Real.pi / 2, b t := by
  let R := Real.pi / 2
  let J := Ioo 0 R
  have hZero : ∀ t, t ∉ J → b t = 0 := fun _ ht => notMem_support.mp (fun h => ht (hSupp h))
  rw [normalChainRadialCutoff, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  change (∫ t in Ioi s ∩ J, b t) = ∫ t in s..R, b t
  by_cases hs : s ≤ R
  · rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
    have hI : Ioi s ∩ J = J ∩ Ioo s R := by
      ext t
      simp only [J, mem_inter_iff, mem_Ioi, mem_Ioo]
      tauto
    rw [hI, ← Measure.restrict_restrict measurableSet_Ioo]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hZero
  · have hrs := lt_of_not_ge hs
    have hEmpty : Ioi s ∩ J = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨hst, ht⟩
      exact (not_lt_of_ge hrs.le) (hst.trans ht.2)
    rw [hEmpty, Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_of_ge hrs.le]
    have hIntegral : (∫ t in Ioc R s, b t) = 0 := by
      refine integral_eq_zero_of_ae ?_
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun t ht =>
        hZero t (fun htJ => (not_lt_of_ge ht.1.le) htJ.2))
    rw [hIntegral, neg_zero]

/-- The strict cutoff used by Fubini is a genuine primitive of `-b`. -/
theorem normal_chain_radial_cutoff_derivative {b : ℝ → ℝ} (hb : Continuous b)
    (hSupp : support b ⊆ Ioo 0 (Real.pi / 2)) (s : ℝ) :
    HasDerivAt (normalChainRadialCutoff b) (-b s) s := by
  have hEq : normalChainRadialCutoff b = fun s => -(∫ t in (Real.pi / 2)..s, b t) := by
    funext s
    rw [radial_cutoff_eq_interval hSupp, intervalIntegral.integral_symm]
  rw [hEq]
  exact (hb.integral_hasStrictDerivAt (Real.pi / 2) s).hasDerivAt.neg

/-- For a smooth test supported strictly in the positive hemisphere, the
actual radial cutoff is smooth and locally constant at both angular poles. -/
theorem normal_chain_radial_cutoff_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hSupp : tsupport b ⊆ Ioo 0 (Real.pi / 2)) :
    ContDiff ℝ ∞ (normalChainRadialCutoff b) ∧
      (normalChainRadialCutoff b =ᶠ[𝓝 0] fun _ => normalChainRadialCutoff b 0) ∧
      (normalChainRadialCutoff b =ᶠ[𝓝 Real.pi] fun _ => normalChainRadialCutoff b Real.pi) := by
  have hDeriv := normal_chain_radial_cutoff_derivative hb.continuous ((subset_tsupport b).trans hSupp)
  have hDiff : Differentiable ℝ (normalChainRadialCutoff b) := fun s => (hDeriv s).differentiableAt
  have hFun : deriv (normalChainRadialCutoff b) = fun s => -b s := funext fun s => (hDeriv s).deriv
  have hConst (s : ℝ) (hs : s ∉ tsupport b) :
      normalChainRadialCutoff b =ᶠ[𝓝 s] fun _ => normalChainRadialCutoff b s := by
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isClosed_tsupport b).isOpen_compl s hs
    have hZ : (Metric.ball s ε).EqOn (deriv (normalChainRadialCutoff b)) 0 := by
      intro t ht
      rw [hFun, Pi.zero_apply]
      change -b t = 0
      exact neg_eq_zero.mpr (notMem_support.mp (fun h => hBall ht (subset_tsupport b h)))
    have hNeighborhood : ∀ᶠ t in 𝓝 s, t ∈ Metric.ball s ε := Metric.ball_mem_nhds s hε
    exact hNeighborhood.mono (fun _ ht =>
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
        hDiff.differentiableOn hZ ht (Metric.mem_ball_self hε))
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨hDiff, hFun.symm ▸ hb.neg⟩, hConst 0 ?_,
    hConst Real.pi ?_⟩
  · exact fun h => lt_irrefl 0 (hSupp h).1
  · exact fun h => (not_lt_of_ge (half_le_self Real.pi_pos.le)) (hSupp h).2

private theorem radial_test_integrable_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs] using hC x

private theorem radial_cutoff_fubini (ν : Measure ℝ) [IsFiniteMeasure ν]
    (b w : ℝ → ℝ) (hb : Measurable b) (hw : Measurable w) (M : ℝ)
    (hM : 0 ≤ M) (hB : ∀ t, |b t| ≤ M) (hW : ∀ s, |w s| ≤ 1) :
    (∫ s, w s * normalChainRadialCutoff b s ∂ν) =
      ∫ t in Ioo 0 (Real.pi / 2), b t * (∫ s in Iio t, w s ∂ν) := by
  let L := volume.restrict (Ioo 0 (Real.pi / 2))
  let : IsFiniteMeasure L := ⟨by simp [L, Real.volume_Ioo]⟩
  let k (s t : ℝ) := (Ioi s).indicator (fun t => w s * b t) t
  have hk (p : ℝ × ℝ) : uncurry k p =
      {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => w p.1 * b p.2) p := by
    rfl
  have hKm : Measurable (uncurry k) := by
    rw [funext hk]
    exact ((hw.comp measurable_fst).mul (hb.comp measurable_snd)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hK : Integrable (uncurry k) (ν.prod L) := by
    apply radial_test_integrable_bounded _ hKm M
    intro p
    rw [hk]
    by_cases hp : p.1 < p.2
    · rw [indicator_of_mem hp, abs_mul]
      calc
        _ ≤ 1 * |b p.2| := mul_le_mul_of_nonneg_right (hW _) (abs_nonneg _)
        _ ≤ M := by simpa using hB p.2
    · simpa [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < p.2} from hp)] using hM
  have hLeft (s : ℝ) : (∫ t, k s t ∂L) = w s * normalChainRadialCutoff b s := by
    have hKer : k s = fun t => w s * (Ioi s).indicator b t := by
      funext t
      by_cases ht : s < t <;> simp [k, ht]
    rw [hKer, integral_const_mul]
    rfl
  have hRight (t : ℝ) : (∫ s, k s t ∂ν) = b t * (∫ s in Iio t, w s ∂ν) := by
    have hKer : (fun s => k s t) = (Iio t).indicator (fun s => w s * b t) := by
      funext s
      by_cases hs : s < t <;> simp [k, hs]
    rw [hKer, integral_indicator measurableSet_Iio, integral_mul_const, mul_comm]
  have hSwap := integral_integral_swap hK
  simp_rw [hLeft, hRight] at hSwap
  exact hSwap

private theorem radial_cutoff_inner_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    {b w : ℝ → ℝ} (hb : Measurable b) (hw : Measurable w)
    (M : ℝ) (hB : ∀ t, |b t| ≤ M) (hW : ∀ s, |w s| ≤ 1) :
    Integrable (fun t => b t * (∫ s in Iio t, w s ∂ν))
      (volume.restrict (Ioo 0 (Real.pi / 2))) := by
  have hk : Measurable (fun p : ℝ × ℝ => (Iio p.1).indicator w p.2) := by
    have hEq : (fun p : ℝ × ℝ => (Iio p.1).indicator w p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => w p.2) := rfl
    rw [hEq]
    exact (hw.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hIntm : Measurable (fun t => ∫ s in Iio t, w s ∂ν) := by
    simp_rw [← integral_indicator measurableSet_Iio]
    exact hk.stronglyMeasurable.integral_prod_right'.measurable
  let L := volume.restrict (Ioo 0 (Real.pi / 2))
  let : IsFiniteMeasure L := ⟨by simp [L, Real.volume_Ioo]⟩
  refine radial_test_integrable_bounded L (hb.mul hIntm) (M * ν.real univ) fun t => ?_
  have hIw := norm_integral_le_of_norm_le_const (μ := ν.restrict (Iio t))
    (f := w) (C := 1) (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using hW s)
  rw [Real.norm_eq_abs, one_mul, measureReal_def, Measure.restrict_apply_univ,
    ← measureReal_def] at hIw
  rw [abs_mul]
  exact mul_le_mul (hB t) (hIw.trans (measureReal_mono (subset_univ _)))
    (abs_nonneg _) ((abs_nonneg _).trans (hB t))

/-- The radial distribution test implies the signed radial inequality for
each nonnegative test. `κ` is the radial component of the positive tensor,
bounded by its energy measure `ν`. The scalar `D` is the distributional
divergence pairing with the radial vector field, bounded using `ξ`. -/
theorem normal_chain_radial_distribution_test
    (ν κ ξ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure κ] [IsFiniteMeasure ξ]
    (hκ : κ ≤ ν) (n : ℕ) (b : ℝ → ℝ) (hb : Measurable b)
    (hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |b t| ≤ M)
    (hb₀ : ∀ t, 0 ≤ b t) (hbSupp : support b ⊆ Ioo 0 (Real.pi / 2))
    (hν₀ : ∀ᵐ s ∂ν, 0 ≤ s) (hξ₀ : ∀ᵐ s ∂ξ, 0 ≤ s) (D : ℝ)
    (hDiv : (n : ℝ) * (∫ s, Real.cos s * normalChainRadialCutoff b s ∂ν) -
      (∫ s, Real.sin s * b s ∂κ) = D)
    (hDivB : D ≤ ∫ s, Real.sin s * normalChainRadialCutoff b s ∂ξ) :
    (n : ℝ) * (∫ t in Ioo 0 (Real.pi / 2), b t * (Real.cos t * ν.real (Iio t))) ≤
      (∫ s, Real.sin s * b s ∂ν) +
        ∫ t in Ioo 0 (Real.pi / 2), b t * (Real.sin t * ξ.real (Iio t)) := by
  obtain ⟨M, hM, hMB⟩ := hB
  let L := volume.restrict (Ioo 0 (Real.pi / 2))
  let : IsFiniteMeasure L := ⟨by simp [L, Real.volume_Ioo]⟩
  have hcos := radial_cutoff_fubini ν b Real.cos hb Real.continuous_cos.measurable
    M hM hMB Real.abs_cos_le_one
  have hsin := radial_cutoff_fubini ξ b Real.sin hb Real.continuous_sin.measurable
    M hM hMB Real.abs_sin_le_one
  have hT (δ : Measure ℝ) [IsFiniteMeasure δ] (w : ℝ → ℝ) (hw : Measurable w)
      (hW : ∀ s, |w s| ≤ 1) : Integrable (fun t => b t * (w t * δ.real (Iio t))) L := by
    have hF : Monotone (fun t => δ.real (Iio t)) :=
      fun _ _ h => measureReal_mono (Iio_subset_Iio h)
    refine radial_test_integrable_bounded L (hb.mul (hw.mul hF.measurable))
      (M * δ.real univ) ?_
    intro t
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hX : |w t| * δ.real (Iio t) ≤ δ.real univ := by
      calc
        _ ≤ 1 * δ.real (Iio t) := mul_le_mul_of_nonneg_right (hW _) measureReal_nonneg
        _ ≤ _ := by simpa using (measureReal_mono (μ := δ) (subset_univ (Iio t)))
    exact mul_le_mul (hMB _) hX (mul_nonneg (abs_nonneg _) measureReal_nonneg) hM
  have hCosB : (∫ t in Ioo 0 (Real.pi / 2), b t * (Real.cos t * ν.real (Iio t))) ≤
      ∫ s, Real.cos s * normalChainRadialCutoff b s ∂ν := by
    rw [hcos]
    refine integral_mono_ae (hT ν Real.cos Real.continuous_cos.measurable Real.abs_cos_le_one)
      (radial_cutoff_inner_integrable ν hb Real.continuous_cos.measurable M hMB
        Real.abs_cos_le_one) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    apply mul_le_mul_of_nonneg_left _ (hb₀ t)
    have hInt := (radial_test_integrable_bounded ν Real.continuous_cos.measurable 1
      Real.abs_cos_le_one).restrict (s := Iio t)
    have hLe : (∫ s in Iio t, Real.cos t ∂ν) ≤ (∫ s in Iio t, Real.cos s ∂ν) := by
      refine integral_mono_ae (integrable_const _) hInt ?_
      filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Iio,
        ae_restrict_of_ae (s := Iio t) hν₀] with s hs hs₀
      exact Real.cos_le_cos_of_nonneg_of_le_pi hs₀ (by linarith [ht.2, Real.pi_pos]) hs.le
    simpa only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm] using hLe
  have hSinB : (∫ s, Real.sin s * normalChainRadialCutoff b s ∂ξ) ≤
      ∫ t in Ioo 0 (Real.pi / 2), b t * (Real.sin t * ξ.real (Iio t)) := by
    rw [hsin]
    refine integral_mono_ae
      (radial_cutoff_inner_integrable ξ hb Real.continuous_sin.measurable M hMB
        Real.abs_sin_le_one) (hT ξ Real.sin Real.continuous_sin.measurable Real.abs_sin_le_one) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    apply mul_le_mul_of_nonneg_left _ (hb₀ t)
    have hInt := (radial_test_integrable_bounded ξ Real.continuous_sin.measurable 1
      Real.abs_sin_le_one).restrict (s := Iio t)
    have hLe : (∫ s in Iio t, Real.sin s ∂ξ) ≤ (∫ s in Iio t, Real.sin t ∂ξ) := by
      refine integral_mono_ae hInt (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (μ := ξ) measurableSet_Iio,
        ae_restrict_of_ae (s := Iio t) hξ₀] with s hs hs₀
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht.2.le hs.le
    simpa only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm] using hLe
  have hBInt : Integrable (fun s => Real.sin s * b s) ν := by
    refine radial_test_integrable_bounded ν (Real.continuous_sin.measurable.mul hb) M ?_
    intro s
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one s) (abs_nonneg _)).trans
      (by simpa using hMB s)
  have hNonneg : ∀ s, 0 ≤ Real.sin s * b s := by
    intro s
    by_cases hs : b s = 0
    · simp [hs]
    · have ht := hbSupp (show s ∈ support b from hs)
      exact mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])) (hb₀ s)
  have hκν := integral_mono_measure hκ (ae_of_all _ hNonneg) hBInt
  have hCosN := mul_le_mul_of_nonneg_left hCosB (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hCosN, hκν, hDiv, hDivB, hSinB]

/-- A genuine signed radial component of the divergence is bounded by
the positive radial variation measure in the cutoff test. -/
theorem normal_chain_radial_signed_divergence_bound (ξ : Measure ℝ) [IsFiniteMeasure ξ]
    (m : SignedMeasure ℝ) (hDom : m.variation ≤ ξ)
    (hξ₀ : ∀ᵐ s ∂ξ, 0 ≤ s) (b : ℝ → ℝ) (hb : Continuous b) (hB : ∀ s, 0 ≤ b s)
    (hSupp : support b ⊆ Ioo 0 (Real.pi / 2)) (M : ℝ) (hM : 0 ≤ M) (hBM : ∀ s, |b s| ≤ M) :
    |∫ᵛ s, Real.sin s * normalChainRadialCutoff b s ∂•m| ≤
      ∫ s, Real.sin s * normalChainRadialCutoff b s ∂ξ := by
  let J := Ioo 0 (Real.pi / 2)
  let L := volume.restrict J
  let : IsFiniteMeasure L := ⟨by simp [L, J, Real.volume_Ioo]⟩
  let w (s : ℝ) := Real.sin s * normalChainRadialCutoff b s
  have hCut : Continuous (normalChainRadialCutoff b) := continuous_iff_continuousAt.mpr fun s =>
    (normal_chain_radial_cutoff_derivative hb hSupp s).continuousAt
  have hW (s : ℝ) (hs : 0 ≤ s) : 0 ≤ w s := by
    by_cases h : s < Real.pi / 2
    · refine mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs ?_) ?_
      · exact h.le.trans (half_le_self Real.pi_pos.le)
      · exact integral_nonneg (indicator_nonneg (fun t _ => hB t))
    · have hCutZero : normalChainRadialCutoff b s = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact indicator_of_notMem (show t ∉ Ioi s from not_lt_of_ge (ht.2.le.trans
          (le_of_not_gt h))) _
      simp [w, hCutZero]
  have hWB (s : ℝ) : |w s| ≤ M * L.real univ := by
    have hCutB : |normalChainRadialCutoff b s| ≤ M * L.real univ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (μ := L) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs]
      by_cases h : t ∈ Ioi s
      · rw [indicator_of_mem h]
        exact hBM t
      · rw [indicator_of_notMem h, abs_zero]
        exact hM
    rw [show |w s| = |Real.sin s| * |normalChainRadialCutoff b s| from abs_mul _ _]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one s) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hCutB)
  have hInt : Integrable w ξ := radial_test_integrable_bounded ξ
    (Real.continuous_sin.mul hCut).measurable _ hWB
  have hAE : 0 ≤ᵐ[ξ] w := hξ₀.mono hW
  have hVar : 0 ≤ᵐ[m.variation] w := (Measure.absolutelyContinuous_of_le hDom).ae_le hAE
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hD := VectorMeasure.norm_integral_le_integral_norm (μ := m) (B := B) (f := w)
  simp only [B, ContinuousLinearMap.opNorm_lsmul, one_mul, Real.norm_eq_abs] at hD
  have hAbs : (∫ s, |w s| ∂m.variation) = ∫ s, w s ∂m.variation :=
    integral_congr_ae (hVar.mono fun _ hw => abs_of_nonneg hw)
  rw [hAbs] at hD
  exact hD.trans (integral_mono_measure hDom hAE hInt)

end YauGap.Spectral
