module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval ENNReal

namespace YauGap.Spectral

/-- The strict-ball radial cumulative mass is the left-continuous convention
(F(t)=\nu((-infty,t))). -/
noncomputable def radialCumulative (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ν.real (Iio t)

theorem radial_cumulative_increment (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) :
    radialCumulative ν b = radialCumulative ν a + ν.real (Ico a b) := by
  unfold radialCumulative
  rw [← Iio_union_Ico_eq_Iio hab, measureReal_union ?_ measurableSet_Ico]
  exact Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₂.1) h₁)

private theorem radial_indicator_Fubini (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (w g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc a b))
    (hDeriv : ∀ s ∈ Icc a b, HasDerivAt w (g s) s) :
    (∫ s in Ico a b, w b - w s ∂ν) =
      ∫ t in a..b, g t * ν.real (Ico a t) := by
  let ν' := ν.restrict (Ico a b)
  let vol' := volume.restrict (Ioc a b)
  let kern (s t : ℝ) := (Ioi s).indicator g t
  have hIg : Integrable g vol' :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hMeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hForm : uncurry kern = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => g p.2) := rfl
  have hK : Integrable (uncurry kern) (ν'.prod vol') := by
    rw [hForm]
    exact (hIg.comp_snd ν').indicator hMeas
  have hLeft : ∀ᵐ s ∂ν', (∫ t, kern s t ∂vol') = w b - w s := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ico] with s hs
    change (∫ t, (Ioi s).indicator g t ∂volume.restrict (Ioc a b)) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hInter : Ioi s ∩ Ioc a b = Ioc s b := by
      ext t
      constructor
      · rintro ⟨hst, _, htb⟩
        exact ⟨hst, htb⟩
      · intro ht
        exact ⟨ht.1, hs.1.trans_lt ht.1, ht.2⟩
    rw [hInter, ← intervalIntegral.integral_of_le hs.2.le]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hs.2.le] at ht
      exact hDeriv t ⟨hs.1.trans ht.1, ht.2⟩
    · exact (hg.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2.le
  have hRight : ∀ᵐ t ∂vol', (∫ s, kern s t ∂ν') = g t * ν.real (Ico a t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hker : (fun s => kern s t) = (Iio t).indicator (fun _ => g t) := rfl
    rw [hker, integral_indicator measurableSet_Iio]
    change (∫ s, g t ∂(ν.restrict (Ico a b)).restrict (Iio t)) = _
    rw [Measure.restrict_restrict measurableSet_Iio, inter_comm (Iio t), Ico_inter_Iio,
      min_eq_right ht.2, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply_univ, ← measureReal_def, mul_comm]
  have hSwap := integral_integral_swap hK
  rw [integral_congr_ae hLeft, integral_congr_ae hRight] at hSwap
  rw [intervalIntegral.integral_of_le hab]
  exact hSwap

/-- Product integration by parts for the actual radial cumulative mass,
including all atoms in ([a,b)). Only the smooth factor is differentiated. -/
theorem radial_stieltjes_product_rule (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (w g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc a b))
    (hDeriv : ∀ s ∈ Icc a b, HasDerivAt w (g s) s) :
    w b * radialCumulative ν b - w a * radialCumulative ν a =
      (∫ s in Ico a b, w s ∂ν) + ∫ t in a..b, g t * radialCumulative ν t := by
  let F := radialCumulative ν
  let ν' := ν.restrict (Ico a b)
  let vol' := volume.restrict (Ioc a b)
  have hw : ContinuousOn w (Icc a b) := HasDerivAt.continuousOn hDeriv
  have hIw : Integrable w ν' := (hw.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hIg : Integrable g vol' := (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF : Monotone F := by
    intro s t hst
    exact measureReal_mono (Iio_subset_Iio hst)
  have hIFg : Integrable (fun t => g t * F t) vol' := by
    have hFa : ∀ t, |F t| ≤ ν.real univ := by
      intro t
      change |ν.real (Iio t)| ≤ ν.real univ
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    have hFBound : MemLp F ∞ vol' := memLp_top_of_bound hF.measurable.aestronglyMeasurable
      (ν.real univ) (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using hFa t))
    exact (hIg.mul_of_top_right hFBound).congr
      (ae_of_all _ (fun t => mul_comm (F t) (g t)))
  have hProd := radial_indicator_Fubini ν hab w g hg hDeriv
  rw [intervalIntegral.integral_of_le hab] at hProd ⊢
  change (∫ s, w b - w s ∂ν') = (∫ t, g t * ν.real (Ico a t) ∂vol') at hProd
  have hRight :
      (∫ t, g t * ν.real (Ico a t) ∂vol') =
        ∫ t, g t * F t - g t * F a ∂vol' := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have htI := radial_cumulative_increment ν ht.1.le
    change F t = F a + ν.real (Ico a t) at htI
    nlinarith only [congrArg (fun y => g t * y) htI]
  have hgFTC : (∫ t, g t ∂vol') = w b - w a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hDeriv s (uIcc_of_le hab ▸ hs)) (hg.intervalIntegrable_of_Icc hab)
  rw [hRight, integral_sub hIFg (hIg.mul_const _), integral_mul_const, hgFTC,
    integral_sub (integrable_const _) hIw, integral_const, smul_eq_mul] at hProd
  have hFInc := radial_cumulative_increment ν hab
  change F b = F a + ν.real (Ico a b) at hFInc
  change w b * F b - w a * F a = (∫ s, w s ∂ν') + ∫ t, g t * F t ∂vol'
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at hProd
  rw [hFInc]
  nlinarith only [hProd]


/-- The actual spherical integrating factor and its derivative. -/
theorem hasDerivAt_spherical_radial_weight (A : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 < t) (htπ : t < Real.pi) :
    HasDerivAt (fun s => Real.exp (A * s) / (Real.sin s)^n)
      ((A - (n : ℝ) * Real.cos t / Real.sin t) * (Real.exp (A * t) / (Real.sin t)^n)) t := by
  have hAt : HasDerivAt (fun s : ℝ => A * s) A t := by
    simpa using (hasDerivAt_id t).const_mul A
  have hE : HasDerivAt (fun s => Real.exp (A * s)) (Real.exp (A * t) * A) t :=
    (Real.hasDerivAt_exp (A * t)).comp t hAt
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht htπ
  cases n with
  | zero => simpa [mul_comm] using hE
  | succ n =>
      have hd : HasDerivAt (fun s => (Real.sin s)^(n + 1))
          (((n : ℝ) + 1) * (Real.sin t)^n * Real.cos t) t := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
          (Real.hasDerivAt_sin t).fun_pow (n + 1)
      have hquot := hE.fun_div hd (pow_ne_zero _ hsin.ne')
      convert hquot using 1
      simp only [Nat.cast_succ, pow_succ]
      field_simp [hsin.ne']

/-- The weighted interval form of the radial divergence inequality gives
monotonicity with the exact spherical denominator. The preceding product
rule handles atoms at radius endpoints via ([a,b)). -/
theorem spherical_radial_monotone_of_interval_flux (ν : Measure ℝ) [IsFiniteMeasure ν]
    (A R : ℝ) (n : ℕ) (hR : R < Real.pi)
    (hFlux : ∀ a ∈ Ioc (0 : ℝ) R, ∀ b ∈ Ioc (0 : ℝ) R, a ≤ b →
      (∫ t in a..b, ((Real.exp (A * t) / (Real.sin t)^n) *
        ((n : ℝ) * Real.cos t / Real.sin t - A)) * radialCumulative ν t) ≤
      ∫ t in Ico a b, Real.exp (A * t) / (Real.sin t)^n ∂ν) :
    MonotoneOn (fun t => Real.exp (A * t) * radialCumulative ν t / (Real.sin t)^n)
      (Ioc (0 : ℝ) R) := by
  intro a ha b hb hab
  let w (t : ℝ) := Real.exp (A * t) / (Real.sin t)^n
  let g (t : ℝ) := (A - (n : ℝ) * Real.cos t / Real.sin t) * w t
  have hS (t : ℝ) (ht : t ∈ Icc a b) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (ha.1.trans_le ht.1) ((ht.2.trans hb.2).trans_lt hR)
  have hw : ContinuousOn w (Icc a b) := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
      ((Real.continuous_sin.pow n).continuousOn) (fun t ht => pow_ne_zero _ (hS t ht).ne')
  have hrat : ContinuousOn (fun t => (n : ℝ) * Real.cos t / Real.sin t) (Icc a b) :=
    ((continuous_const.mul Real.continuous_cos).continuousOn).div Real.continuous_sin.continuousOn
      (fun t ht => (hS t ht).ne')
  have hg : ContinuousOn g (Icc a b) := (continuous_const.continuousOn.sub hrat).mul hw
  have hDeriv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt w (g t) t :=
    hasDerivAt_spherical_radial_weight A n (ha.1.trans_le ht.1) ((ht.2.trans hb.2).trans_lt hR)
  have hProd := radial_stieltjes_product_rule ν hab w g hg hDeriv
  have hneg : (fun t => g t * radialCumulative ν t) =
      fun t => -((w t * ((n : ℝ) * Real.cos t / Real.sin t - A)) * radialCumulative ν t) := by
    funext t
    dsimp [g]
    ring
  simp_rw [hneg] at hProd
  rw [intervalIntegral.integral_neg] at hProd
  have hTest := hFlux a ha b hb hab
  change (∫ t in a..b, (w t * ((n : ℝ) * Real.cos t / Real.sin t - A)) *
    radialCumulative ν t) ≤ ∫ t in Ico a b, w t ∂ν at hTest
  have hVerdict : w a * radialCumulative ν a ≤ w b * radialCumulative ν b := by
    linarith only [hProd, hTest]
  simpa only [w, div_mul_eq_mul_div] using hVerdict


theorem radial_cumulative_mono (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Monotone (radialCumulative ν) :=
  fun _ _ h => measureReal_mono (Iio_subset_Iio h)

/-- Comparing two radii with the exact spherical factor and a nonzero
divergence budget. The premise is the radial inequality tested with
((\sin t)^{-n}) on the half-open interval. -/
theorem spherical_radial_comparison_with_divergence
    (ν ξ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbπ : b < Real.pi)
    (hFlux : (∫ t in a..b,
      (((n : ℝ) * Real.cos t / Real.sin t) * radialCumulative ν t - radialCumulative ξ t) /
        (Real.sin t)^n) ≤ (∫ t in Ico a b, 1 / (Real.sin t)^n ∂ν)) :
    radialCumulative ν a / (Real.sin a)^n ≤ radialCumulative ν b / (Real.sin b)^n +
      ∫ t in a..b, radialCumulative ξ t / (Real.sin t)^n := by
  let w (t : ℝ) := 1 / (Real.sin t)^n
  let D (t : ℝ) := (n : ℝ) * Real.cos t / Real.sin t
  let g (t : ℝ) := -D t * w t
  have hS (t : ℝ) (ht : t ∈ Icc a b) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (ht.2.trans_lt hbπ)
  have hw : ContinuousOn w (Icc a b) := by
    exact continuousOn_const.div ((Real.continuous_sin.pow n).continuousOn)
      (fun t ht => pow_ne_zero _ (hS t ht).ne')
  have hD : ContinuousOn D (Icc a b) :=
    ((continuous_const.mul Real.continuous_cos).continuousOn).div Real.continuous_sin.continuousOn
      (fun t ht => (hS t ht).ne')
  have hg : ContinuousOn g (Icc a b) := hD.neg.mul hw
  have hDeriv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt w (g t) t := by
    simpa only [w, g, D, zero_mul, Real.exp_zero, zero_sub] using
      hasDerivAt_spherical_radial_weight 0 n (ha.trans_le ht.1) (ht.2.trans_lt hbπ)
  have hw' : ContinuousOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hg' : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hab]
  have hνI : IntervalIntegrable (fun t => g t * radialCumulative ν t) volume a b :=
    ((radial_cumulative_mono ν).intervalIntegrable (a := a) (b := b)).continuousOn_mul hg'
  have hξI : IntervalIntegrable (fun t => w t * radialCumulative ξ t) volume a b :=
    ((radial_cumulative_mono ξ).intervalIntegrable (a := a) (b := b)).continuousOn_mul hw'
  have hProd := radial_stieltjes_product_rule ν hab w g hg hDeriv
  have hEq :
      (fun t => (D t * radialCumulative ν t - radialCumulative ξ t) / (Real.sin t)^n) =
        fun t => -(g t * radialCumulative ν t) - w t * radialCumulative ξ t := by
    funext t
    dsimp [g, w]
    rw [div_eq_mul_inv, one_div]
    ring
  change (∫ t in a..b, (D t * radialCumulative ν t - radialCumulative ξ t) / (Real.sin t)^n) ≤
    ∫ t in Ico a b, w t ∂ν at hFlux
  have hνNeg : IntervalIntegrable (fun t => -(g t * radialCumulative ν t)) volume a b := hνI.neg
  rw [hEq, intervalIntegral.integral_sub hνNeg hξI, intervalIntegral.integral_neg] at hFlux
  have h := show w a * radialCumulative ν a ≤
      w b * radialCumulative ν b + ∫ t in a..b, w t * radialCumulative ξ t by
    linarith only [hProd, hFlux]
  simpa only [w, div_mul_eq_mul_div, one_mul, mul_comm] using h

/-- A power bound on the limiting divergence mass implies the literal
radial integral estimate used in each step of the normal-chain bootstrap.
Only the weighted interval inequality, not the improved power, is an input. -/
theorem spherical_radial_power_budget
    (ν ξ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] (n q : ℕ)
    {R C : ℝ} (hR : 0 < R) (hRπ : R ≤ Real.pi / 2) (hC : 0 ≤ C)
    (hξ : ∀ s, 0 < s → s ≤ R → radialCumulative ξ s ≤ C * s^((q : ℝ) + 1 / 2))
    (hFlux : ∀ t, 0 < t → t ≤ R →
      (∫ s in t..R,
        (((n : ℝ) * Real.cos s / Real.sin s) * radialCumulative ν s - radialCumulative ξ s) /
          (Real.sin s)^n) ≤ (∫ s in Ico t R, 1 / (Real.sin s)^n ∂ν)) :
    ∀ t, 0 < t → t ≤ R →
      radialCumulative ν t ≤
        max (radialCumulative ν R / (Real.sin R)^n) (C * (Real.pi / 2)^n) *
          (t^n * (1 + ∫ s in t..R, s^((q : ℝ) + 1 / 2 - (n : ℝ)))) := by
  intro t ht htR
  let A := radialCumulative ν R / (Real.sin R)^n
  let B := C * (Real.pi / 2)^n
  let p : ℝ := (q : ℝ) + 1 / 2 - (n : ℝ)
  have hR' : R < Real.pi := hRπ.trans_lt (by linarith [Real.pi_pos])
  have hSin (s : ℝ) (hs : s ∈ Icc t R) : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi (ht.trans_le hs.1) (hs.2.trans_lt hR')
  have hw : ContinuousOn (fun s => 1 / (Real.sin s)^n) (uIcc t R) := by
    rw [uIcc_of_le htR]
    exact continuousOn_const.div ((Real.continuous_sin.pow n).continuousOn)
      (fun s hs => pow_ne_zero _ (hSin s hs).ne')
  have hIξ : IntervalIntegrable (fun s => radialCumulative ξ s / (Real.sin s)^n) volume t R := by
    simpa only [div_eq_mul_inv, one_mul] using
      ((radial_cumulative_mono ξ).intervalIntegrable (a := t) (b := R)).mul_continuousOn hw
  have h0 : (0 : ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le htR]
    exact fun hs => ht.not_ge hs.1
  have hIp : IntervalIntegrable (fun s => s^p) volume t R :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hInt₀ : 0 ≤ ∫ s in t..R, s^p :=
    intervalIntegral.integral_nonneg htR (fun s hs => Real.rpow_nonneg (ht.le.trans hs.1) _)
  have hInt :
      (∫ s in t..R, radialCumulative ξ s / (Real.sin s)^n) ≤ B * ∫ s in t..R, s^p := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on htR hIξ (hIp.const_mul _) ?_
    intro s hs
    have hs₀ := ht.trans_le hs.1
    have hsine := Real.mul_le_sin hs₀.le (hs.2.trans hRπ)
    have hbase : 0 < 2 / Real.pi * s :=
      mul_pos (div_pos (by norm_num) Real.pi_pos) hs₀
    have hsinpower := pow_le_pow_left₀ hbase.le hsine n
    calc
      _ ≤ radialCumulative ξ s / (2 / Real.pi * s)^n :=
        div_le_div_of_nonneg_left measureReal_nonneg (pow_pos hbase _) hsinpower
      _ ≤ (C * s^((q : ℝ) + 1 / 2)) / (2 / Real.pi * s)^n :=
        div_le_div_of_nonneg_right (hξ s hs₀ hs.2) (pow_pos hbase _).le
      _ = B * s^p := by
        dsimp [B, p]
        rw [Real.rpow_sub_natCast hs₀.ne', mul_pow, div_pow, div_pow]
        have hπ := Real.pi_pos.ne'
        field_simp [hπ, hs₀.ne']
  have hA₀ : 0 ≤ A := div_nonneg measureReal_nonneg
    (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hR hR').le _)
  have hComp := spherical_radial_comparison_with_divergence ν ξ n ht htR hR'
    (hFlux t ht htR)
  have hFt : radialCumulative ν t ≤ (A + B * (∫ s in t..R, s^p)) * (Real.sin t)^n :=
    (div_le_iff₀ (pow_pos (hSin t ⟨le_rfl, htR⟩) _)).mp (hComp.trans (add_le_add le_rfl hInt))
  have hCoeff : 0 ≤ A + B * (∫ s in t..R, s^p) :=
    add_nonneg hA₀ (mul_nonneg (by dsimp [B]; positivity) hInt₀)
  change radialCumulative ν t ≤ max A B * (t^n * (1 + ∫ s in t..R, s^p))
  calc
    _ ≤ _ := hFt
    _ ≤ (A + B * (∫ s in t..R, s^p)) * t^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hSin t ⟨le_rfl, htR⟩).le
        (Real.sin_le ht.le) _) hCoeff
    _ ≤ (max A B + max A B * (∫ s in t..R, s^p)) * t^n :=
      mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hInt₀)) (pow_nonneg ht.le _)
    _ = _ := by ring

end YauGap.Spectral
