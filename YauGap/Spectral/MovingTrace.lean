module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

/-- Convergence in measure when the testing measure may vary with the sequence. -/
def MovingInMeasure {E : Type*} [PseudoMetricSpace E]
    (μ : ℕ → Measure X) (u : ℕ → X → E) (v : X → E) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun i => μ i {x | δ < dist (u i x) (v x)}) atTop (𝓝 0)

/-- The final truncation step of Lemma 2.2.

The good sets and their complement-mass bounds are inputs. For each fixed
(A>0), the squared discrepancy must tend to zero against the restricted
measures. The proof chooses (A) for the exceptional mass before applying
the limit in the sequence index at that fixed (A). -/
theorem moving_of_restricted_square (μ : ℕ → Measure X)
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (G : ℝ → ℕ → Set X) (hG : ∀ A i, MeasurableSet (G A i))
    (loss : ℝ → ℝ≥0∞) (hLoss : Tendsto loss atTop (𝓝 0))
    (hBad : ∀ A > 0, ∀ i, μ i ((G A i)ᶜ) ≤ loss A)
    (hGood : ∀ A > 0, Tendsto (fun i =>
      ∫⁻ x, ENNReal.ofReal (dist (u i x) (v x) ^ 2) ∂((μ i).restrict (G A i))) atTop (𝓝 0)) :
    MovingInMeasure μ u v := by
  intro δ hδ
  let D (i : ℕ) : Set X := {x | δ < dist (u i x) (v x)}
  let S (i : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (dist (u i x) (v x) ^ 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (δ ^ 2)
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hδ 2))
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hS (i : ℕ) : Measurable (S i) := (((hu i).dist hv).pow_const _).ennreal_ofReal
  have hD (i : ℕ) : MeasurableSet (D i) := measurableSet_lt measurable_const ((hu i).dist hv)
  change Tendsto (fun i => μ i (D i)) atTop (𝓝 0)
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε, by simp⟩
  obtain ⟨A, hA, hsmall⟩ :
      ∃ A : ℝ, 0 < A ∧ loss A ≤ ε / 2 := by
    have he : ∀ᶠ A : ℝ in atTop, 0 < A ∧ loss A ≤ ε / 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), ENNReal.tendsto_nhds_zero.mp hLoss _ hhalf]
        with A hA hAmass
      exact ⟨hA, hAmass⟩
    exact he.exists
  let q (i : ℕ) := (μ i).restrict (G A i)
  have hcut : Tendsto (fun i => (∫⁻ x, S i x ∂(q i)) / c) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      (ENNReal.Tendsto.mul_const (b := c⁻¹) (hGood A hA)
        (Or.inr (ENNReal.inv_ne_top.mpr hc)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hcut _ hhalf] with i hi
  have hDsub : D i ⊆ {x | c ≤ S i x} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hx' : δ < dist (u i x) (v x) := hx
    nlinarith [dist_nonneg (x := u i x) (y := v x)]
  have hCheb : q i (D i) ≤ (∫⁻ x, S i x ∂(q i)) / c :=
    (measure_mono hDsub).trans (meas_ge_le_lintegral_div (hS i).aemeasurable hc hc')
  have hsplit : μ i (D i) = q i (D i) + (μ i).restrict ((G A i)ᶜ) (D i) := by
    rw [← add_apply, Measure.restrict_add_restrict_compl (hG A i)]
  have hbadPart : (μ i).restrict ((G A i)ᶜ) (D i) ≤ loss A := by
    calc
      _ ≤ (μ i).restrict ((G A i)ᶜ) univ := measure_mono (subset_univ (D i))
      _ = μ i ((G A i)ᶜ) := by simp
      _ ≤ loss A := hBad A hA i
  calc
    μ i (D i) = q i (D i) + (μ i).restrict ((G A i)ᶜ) (D i) := hsplit
    _ ≤ ε / 2 + ε / 2 := add_le_add (hCheb.trans hi) (hbadPart.trans hsmall)
    _ = ε := ENNReal.add_halves _


/-- The fixed-cutoff trace constants can depend arbitrarily on the cutoff.
Only their finiteness and convergence of the common Sobolev error enter
the final moving-trace step. -/
theorem moving_of_trace_bound (μ : ℕ → Measure X)
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (G : ℝ → ℕ → Set X) (hG : ∀ A i, MeasurableSet (G A i))
    (loss : ℝ → ℝ≥0∞) (hLoss : Tendsto loss atTop (𝓝 0))
    (hBad : ∀ A > 0, ∀ i, μ i ((G A i)ᶜ) ≤ loss A)
    (E : ℕ → ℝ≥0∞) (hE : Tendsto E atTop (𝓝 0))
    (K : ℝ → ℝ≥0∞) (hK : ∀ A > 0, K A ≠ ∞)
    (hTrace : ∀ A > 0, ∀ i,
      (∫⁻ x, ENNReal.ofReal (dist (u i x) (v x) ^ 2) ∂((μ i).restrict (G A i))) ≤
        K A * E i) :
    MovingInMeasure μ u v := by
  apply moving_of_restricted_square μ u v hu hv G hG loss hLoss hBad
  intro A hA
  have hUpper : Tendsto (fun i => K A * E i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE (Or.inr (hK A hA))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hUpper ε hε] with i hi
  exact (hTrace A hA i).trans hi

/-- Moving convergence is inherited by any family of measures dominated
termwise by the original testing measures. -/
theorem moving_mono {E : Type*} [PseudoMetricSpace E] {μ ν : ℕ → Measure X}
    {u : ℕ → X → E} {v : X → E} (h : MovingInMeasure μ u v) (hν : ∀ i, ν i ≤ μ i) :
    MovingInMeasure ν u v := by
  intro δ hδ
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h δ hδ) ε hε] with i hi
  exact ((hν i) _).trans hi


/-- The nonlinear moving-measure step in Lemma 2.3.

The limit has a bounded range, but the approximants need not have one.
Uniform continuity is used only on a compact neighborhood of the limit
range, and global boundedness of the multiplier controls the discarded set. -/
theorem moving_bounded_multiplier_lintegral
    (μ : ℕ → Measure X) (M : ℝ≥0∞) (hM : M ≠ ∞) (hMass : ∀ i, μ i univ ≤ M)
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (hMove : MovingInMeasure μ u v) (R : ℝ) (hRange : ∀ x, |v x| ≤ R)
    (F : ℝ → ℝ) (hF : Continuous F) (C : ℝ) (hFBound : ∀ y, |F y| ≤ C) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |F (u i x) - F (v x)| ∂(μ i)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  have hh : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨ne_of_gt hε, by simp⟩
  obtain ⟨a, ha, haMass⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hh.ne'
  let K := ENNReal.ofReal (2 * C)
  obtain ⟨b, hb, hbBound⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := K) ENNReal.ofReal_ne_top hh.ne'
  let I : Set ℝ := Icc (-R - 1) (R + 1)
  have hUniform : UniformContinuousOn F I :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨d, hd, hNear⟩ :=
    Metric.uniformContinuousOn_iff.mp hUniform (a : ℝ) (by exact_mod_cast ha)
  let δ := min d 1 / 2
  have hδ : 0 < δ := div_pos (lt_min hd zero_lt_one) (by norm_num)
  have hδd : δ < d := by
    dsimp [δ]
    linarith [min_le_left d (1 : ℝ)]
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    linarith [min_le_right d (1 : ℝ)]
  let bad (i : ℕ) := {x | δ < dist (u i x) (v x)}
  have hbadM (i : ℕ) : MeasurableSet (bad i) :=
    measurableSet_lt measurable_const ((hu i).dist hv)
  have hbad : ∀ᶠ i : ℕ in atTop, μ i (bad i) ≤ (b : ℝ≥0∞) :=
    ENNReal.tendsto_nhds_zero.mp (hMove δ hδ) _ (ENNReal.coe_pos.mpr hb)
  filter_upwards [hbad] with i hi
  have hpoint (x : X) : ENNReal.ofReal |F (u i x) - F (v x)| ≤
      (a : ℝ≥0∞) + (bad i).indicator (fun _ => K) x := by
    by_cases hx : x ∈ bad i
    · have hglobal : |F (u i x) - F (v x)| ≤ 2 * C := by
        obtain ⟨h₁, h₂⟩ := abs_le.mp (hFBound (u i x))
        obtain ⟨h₃, h₄⟩ := abs_le.mp (hFBound (v x))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal hglobal).trans (le_add_of_nonneg_left zero_le)
    · have hclose : dist (u i x) (v x) ≤ δ := le_of_not_gt hx
      obtain ⟨hvlow, hvhigh⟩ := abs_le.mp (hRange x)
      have hvin : v x ∈ I := ⟨by linarith, by linarith⟩
      have hclose₁ : dist (u i x) (v x) ≤ 1 := hclose.trans hδ1
      rw [Real.dist_eq] at hclose₁
      obtain ⟨hulo, huhi⟩ := abs_le.mp hclose₁
      have huin : u i x ∈ I := ⟨by linarith, by linarith⟩
      have htest := hNear (u i x) huin (v x) hvin (hclose.trans_lt hδd)
      rw [Real.dist_eq] at htest
      rw [indicator_of_notMem hx, add_zero, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal htest.le
  calc
    _ ≤ ∫⁻ x, (a : ℝ≥0∞) + (bad i).indicator (fun _ => K) x ∂(μ i) :=
      lintegral_mono hpoint
    _ = (a : ℝ≥0∞) * μ i univ + K * μ i (bad i) := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const (hbadM i)]
    _ ≤ ε / 2 + ε / 2 := by
      apply add_le_add
      · exact (mul_le_mul_right (hMass i) _).trans haMass.le
      · exact (mul_le_mul_right hi _).trans (by simpa only [mul_comm] using hbBound.le)
    _ = ε := ENNReal.add_halves _

/-- The same nonlinear convergence stated in the ordinary (L^1) integral. -/
theorem moving_bounded_multiplier_integral
    (μ : ℕ → Measure X) (M : ℝ≥0∞) (hM : M ≠ ∞) (hMass : ∀ i, μ i univ ≤ M)
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (hMove : MovingInMeasure μ u v) (R : ℝ) (hRange : ∀ x, |v x| ≤ R)
    (F : ℝ → ℝ) (hF : Continuous F) (C : ℝ) (hFBound : ∀ y, |F y| ≤ C) :
    Tendsto (fun i => ∫ x, |F (u i x) - F (v x)| ∂(μ i)) atTop (𝓝 0) := by
  have h := moving_bounded_multiplier_lintegral μ M hM hMass u v hu hv hMove R hRange F hF C hFBound
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have heq (i : ℕ) : (∫ x, |F (u i x) - F (v x)| ∂(μ i)) =
      (∫⁻ x, ENNReal.ofReal |F (u i x) - F (v x)| ∂(μ i)).toReal := by
    apply integral_eq_lintegral_of_nonneg_ae
    · exact ae_of_all _ fun x => abs_nonneg _
    · exact (continuous_abs.measurable.comp
        ((hF.measurable.comp (hu i)).sub (hF.measurable.comp hv))).aestronglyMeasurable
  simpa only [Function.comp_def, ENNReal.toReal_zero, ← heq] using h'


/-- A bounded continuous nonlinear multiplier can be passed to the limit
against weakly converging signed measures, under moving convergence for
a family of positive measures dominating the variations. -/
theorem moving_signed_multiplier_limit [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : ℕ → Measure X) (M : ℝ≥0∞) (hM : M ≠ ∞) (hMass : ∀ i, μ i univ ≤ M)
    (σ : ℕ → SignedMeasure X) (σlim : SignedMeasure X)
    (hDom : ∀ i, (σ i).variation ≤ μ i)
    (hWeak : ∀ test : X → ℝ, Continuous test → (∃ C : ℝ, ∀ x, |test x| ≤ C) →
      Tendsto (fun i => ∫ᵛ x, test x ∂•(σ i)) atTop (𝓝 (∫ᵛ x, test x ∂•σlim)))
    (u : ℕ → X → ℝ) (v : X → ℝ) (hu : ∀ i, Measurable (u i)) (hv : Continuous v)
    (hMove : MovingInMeasure μ u v) (R : ℝ) (hRange : ∀ x, |v x| ≤ R)
    (F : ℝ → ℝ) (hF : Continuous F) (C : ℝ) (hFBound : ∀ y, |F y| ≤ C) :
    Tendsto (fun i => ∫ᵛ x, F (u i x) ∂•(σ i)) atTop (𝓝 (∫ᵛ x, F (v x) ∂•σlim)) := by
  have hMass' (i : ℕ) : (σ i).variation univ ≤ M := ((hDom i) univ).trans (hMass i)
  have hL := moving_bounded_multiplier_lintegral (fun i => (σ i).variation) M hM hMass'
    u v hu hv.measurable (moving_mono hMove hDom) R hRange F hF C hFBound
  have hL' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hInt (i : ℕ) (f : X → ℝ) (hf : Measurable f) (hfb : ∀ x, |f x| ≤ C) :
      (σ i).Integrable f := by
    let : IsFiniteMeasure (σ i).variation := ⟨(hMass' i).trans_lt (lt_top_iff_ne_top.mpr hM)⟩
    exact (integrable_const C).mono' hf.aestronglyMeasurable <|
      ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfb x
  apply (hWeak (fun x => F (v x)) (hF.comp hv) ⟨C, fun x => hFBound (v x)⟩).congr_dist
  have hUpper : Tendsto (fun i => ‖B‖ *
      (∫⁻ x, ENNReal.ofReal |F (u i x) - F (v x)| ∂((σ i).variation)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖B‖)).mul hL'
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hUpper
  rw [dist_comm]
  have h₁ := hInt i (fun x => F (u i x)) (hF.measurable.comp (hu i)) (fun x => hFBound (u i x))
  have h₂ := hInt i (fun x => F (v x)) (hF.measurable.comp hv.measurable) (fun x => hFBound (v x))
  simpa only [edist_dist, Real.dist_eq] using VectorMeasure.dist_integral_le_lintegral_edist (B := B) h₁ h₂


/-- The good-center radial estimate follows from monotonicity of the actual
integrating factor. This does not assume continuity of the radial mass, so
radii with boundary mass are retained. The derivation of the monotonicity
from the tensor divergence is a separate geometric step. -/
theorem radial_growth_of_integrating_factor (A r₀ : ℝ) (n : ℕ) (F : ℝ → ℝ)
    (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hrπ : r₀ < Real.pi)
    (hF₀ : ∀ t ∈ Ioc (0 : ℝ) r₀, 0 ≤ F t)
    (hMonotone : MonotoneOn (fun t => Real.exp (A * t) * F t / (Real.sin t)^n)
      (Ioc (0 : ℝ) r₀)) :
    ∀ t ∈ Ioc (0 : ℝ) r₀,
      F t ≤ (Real.exp (A * r₀) * F r₀ / (Real.sin r₀)^n) * t^n := by
  intro t ht
  have hrmem : r₀ ∈ Ioc (0 : ℝ) r₀ := ⟨hr₀, le_rfl⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt hrπ)
  have hsinR : 0 < Real.sin r₀ := Real.sin_pos_of_pos_of_lt_pi hr₀ hrπ
  have hMono := hMonotone ht hrmem ht.2
  have hBound : 0 ≤ Real.exp (A * r₀) * F r₀ / (Real.sin r₀)^n :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hF₀ _ hrmem)) (pow_pos hsinR _).le
  calc
    F t = 1 * F t := (one_mul _).symm
    _ ≤ Real.exp (A * t) * F t :=
      mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hA ht.1.le)) (hF₀ _ ht)
    _ ≤ (Real.exp (A * r₀) * F r₀ / (Real.sin r₀)^n) * (Real.sin t)^n :=
      (div_le_iff₀ (pow_pos hsin _)).mp hMono
    _ ≤ (Real.exp (A * r₀) * F r₀ / (Real.sin r₀)^n) * t^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin.le (Real.sin_le ht.1.le) n) hBound

/-- Good-center growth becomes an every-center growth estimate for the
restricted measure. Small balls are doubled about a point in the good set;
the global mass bound controls the remaining radii. -/
theorem restricted_ball_growth [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (η : Measure X) (G : Set X) (r₀ K M : ℝ) (hr₀ : 0 < r₀) (hM₀ : 0 ≤ M)
    (hMass : η univ ≤ ENNReal.ofReal M) (n : ℕ)
    (hCenters : ∀ y ∈ G, ∀ t > 0, t ≤ r₀ →
      η (Metric.ball y t) ≤ ENNReal.ofReal (K * t^n)) :
    ∀ x t, 0 < t →
      (η.restrict G) (Metric.ball x t) ≤
        ENNReal.ofReal (max (K * (2 : ℝ)^n) (M * (2 / r₀)^n) * t^n) := by
  intro x t ht
  by_cases hsmall : 2 * t ≤ r₀
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    by_cases hex : (Metric.ball x t ∩ G).Nonempty
    · obtain ⟨y, hyx, hyG⟩ := hex
      have hsub : Metric.ball x t ∩ G ⊆ Metric.ball y (2 * t) := by
        intro z hz
        change dist z y < 2 * t
        have hz' : dist z x < t := hz.1
        have hy' : dist y x < t := hyx
        have htr := dist_triangle_right z y x
        linarith
      calc
        η (Metric.ball x t ∩ G) ≤ η (Metric.ball y (2 * t)) := measure_mono hsub
        _ ≤ ENNReal.ofReal (K * (2 * t)^n) :=
          hCenters y hyG (2 * t) (by linarith) hsmall
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le n)
    · rw [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
      exact zero_le
  · have hratio : 1 ≤ (2 / r₀) * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₀, one_mul]
      exact le_of_lt (lt_of_not_ge hsmall)
    have hpow : 1 ≤ ((2 / r₀) * t)^n := one_le_pow₀ hratio
    calc
      (η.restrict G) (Metric.ball x t) ≤ η univ :=
        (Measure.restrict_le_self _).trans (measure_mono (subset_univ _))
      _ ≤ ENNReal.ofReal M := hMass
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          M = M * 1 := (mul_one _).symm
          _ ≤ M * ((2 / r₀) * t)^n := mul_le_mul_of_nonneg_left hpow hM₀
          _ = (M * (2 / r₀)^n) * t^n := by rw [mul_pow, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.le n)

end YauGap.Spectral
