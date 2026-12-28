module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence and convergence of the squared norms imply the
one-sided energy bound, by testing against the weak limit itself. -/
theorem normal_chain_weak_energy_le_limit (f : ℕ → H) (g : H) (l : ℝ)
    (hWeak : ∀ h : H, Tendsto (fun i => ⟪f i, h⟫_ℝ) atTop (𝓝 ⟪g, h⟫_ℝ))
    (hEnergy : Tendsto (fun i => ‖f i‖ ^ 2) atTop (𝓝 l)) : ‖g‖ ^ 2 ≤ l := by
  have hMix := (tendsto_const_nhds (x := (2 : ℝ))).mul (hWeak g)
  have hRight := hEnergy.add (tendsto_const_nhds (x := ‖g‖ ^ 2))
  have hLe : 2 * ⟪g, g⟫_ℝ ≤ l + ‖g‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto' hMix hRight (fun i => ?_)
    have hSq := sq_nonneg ‖f i - g‖
    rw [norm_sub_sq_real] at hSq
    linarith only [hSq]
  rw [real_inner_self_eq_norm_sq] at hLe
  linarith only [hLe]

variable {X : Type*} [MeasurableSpace X]

/-- The mixed bulk measure of two real L² gradient fields has variation
dominated by the arithmetic mean of their squared energies. -/
theorem normal_chain_mixed_gradient_variation (μ : Measure X) (f g : Lp H 2 μ) :
    (μ.withDensityᵥ (fun x => ⟪f x, g x⟫_ℝ)).variation ≤
      μ.withDensity (fun x => ENNReal.ofReal ((‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2)) := by
  rw [Measure.variation_withDensityᵥ (MeasureTheory.L2.integrable_inner f g)]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  change ‖⟪f x, g x⟫_ℝ‖ₑ ≤ ENNReal.ofReal ((‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2)
  rw [Real.eNorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  refine (abs_real_inner_le_norm (f x) (g x)).trans ?_
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- Local lower semicontinuity for an actual weakly convergent (L^2)
sequence of Hilbert-valued gradients. Bounded nonnegative tests are
inserted by their square root, with no assumption of (L^2) convergence. -/
theorem normal_chain_weighted_L2_energy_le_limit (μ : Measure X)
    (f : ℕ → Lp H 2 μ) (g : Lp H 2 μ) (φ : X → ℝ) (l : ℝ)
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, 0 ≤ φ x ∧ φ x ≤ C)
    (hWeak : ∀ h : Lp H 2 μ, Tendsto (fun i => ⟪f i, h⟫_ℝ) atTop (𝓝 ⟪g, h⟫_ℝ))
    (hEnergy : Tendsto (fun i => ∫ x, φ x * ‖f i x‖ ^ 2 ∂μ) atTop (𝓝 l)) :
    (∫ x, φ x * ‖g x‖ ^ 2 ∂μ) ≤ l := by
  let s (x : X) := Real.sqrt (φ x)
  have hTop : MemLp s ∞ μ := by
    refine memLp_top_of_bound (Real.continuous_sqrt.measurable.comp hφ).aestronglyMeasurable
      (Real.sqrt C) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hC x).2
  have hLp (u : Lp H 2 μ) : MemLp (fun x => s x • u x) 2 μ := hTop.smul (Lp.memLp u)
  let w (u : Lp H 2 μ) : Lp H 2 μ := (hLp u).toLp _
  have hLift (u : Lp H 2 μ) : w u =ᵐ[μ] fun x => s x • u x := (hLp u).coeFn_toLp
  have hAdj (u v : Lp H 2 μ) : ⟪w u, v⟫_ℝ = ⟪u, w v⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLift u, hLift v] with x hu hv
    rw [hu, hv, real_inner_smul_left, real_inner_smul_right]
  have hNorm (u : Lp H 2 μ) : ‖w u‖ ^ 2 = ∫ x, φ x * ‖u x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLift u] with x hx
    rw [hx, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (hC x).1, real_inner_self_eq_norm_sq]
  have hWeakW (v : Lp H 2 μ) :
      Tendsto (fun i => ⟪w (f i), v⟫_ℝ) atTop (𝓝 ⟪w g, v⟫_ℝ) := by
    simpa only [hAdj] using hWeak (w v)
  have hEn : Tendsto (fun i => ‖w (f i)‖ ^ 2) atTop (𝓝 l) := by
    simpa only [hNorm] using hEnergy
  rw [← hNorm]
  exact normal_chain_weak_energy_le_limit _ _ l hWeakW hEn

/-- The weak limit of the squared-gradient measures dominates the actual
squared weak gradient. Continuous cutoff tests give the estimate on open
sets by regularity and Urysohn's lemma, and then on every measurable set. -/
theorem normal_chain_weak_energy_measure_le [MetricSpace X] [BorelSpace X]
    (μ η : Measure X) [IsFiniteMeasure η] (f : ℕ → Lp H 2 μ) (g : Lp H 2 μ)
    (hWeak : ∀ h : Lp H 2 μ, Tendsto (fun i => ⟪f i, h⟫_ℝ) atTop (𝓝 ⟪g, h⟫_ℝ))
    (hη : ∀ φ : C(X, ℝ), (∀ x, φ x ∈ Icc 0 1) →
      Tendsto (fun i => ∫ x, φ x * ‖f i x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, φ x ∂η))) :
    μ.withDensity (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) ≤ η := by
  let μg := μ.withDensity (fun x => ENNReal.ofReal (‖g x‖ ^ 2))
  have hSq : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  let : IsFiniteMeasure μg := by
    apply isFiniteMeasure_withDensity
    have hF := (hasFiniteIntegral_iff_norm _).mp hSq.hasFiniteIntegral
    simpa only [Real.norm_of_nonneg (sq_nonneg _), lt_top_iff_ne_top] using hF
  have hTest (φ : C(X, ℝ)) (hφ : ∀ x, φ x ∈ Icc 0 1) :
      (∫ x, φ x ∂μg) ≤ ∫ x, φ x ∂η := by
    change (∫ x, φ x ∂μ.withDensity (fun x => ENNReal.ofReal (‖g x‖ ^ 2))) ≤ ∫ x, φ x ∂η
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const 2).ennreal_ofReal)
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm _ (φ _)]
    exact normal_chain_weighted_L2_energy_le_limit μ f g φ _ φ.continuous.measurable 1
      hφ hWeak (hη φ hφ)
  have hOpen (U : Set X) (hU : IsOpen U) : μg U ≤ η U := by
    rw [hU.measure_eq_iSup_isClosed μg]
    refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
    obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
      (disjoint_left.mpr (fun _ hxU hxK => hxU (hKU hxK)))
    have hInt (δ : Measure X) [IsFiniteMeasure δ] : Integrable φ δ := by
      refine (integrable_const (1 : ℝ)).mono' φ.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (hφ x).1]
      exact (hφ x).2
    have hLower : μg.real K ≤ ∫ x, φ x ∂μg := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
        (hInt μg) (fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, hφ1 hx]
      · rw [indicator_of_notMem hx]
        exact (hφ x).1
    have hUpper : (∫ x, φ x ∂η) ≤ η.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono (hInt η) ((integrable_const (1 : ℝ)).indicator hU.measurableSet) (fun x => ?_)
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (hφ x).2
      · rw [indicator_of_notMem hx, hφ0 hx, Pi.zero_apply]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μg _) (measure_ne_top η _)).mp
      (hLower.trans ((hTest φ hφ).trans hUpper))
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [S.measure_eq_iInf_isOpen η]
  exact le_iInf₂ fun U hSU => le_iInf fun hU => (measure_mono hSU).trans (hOpen U hU)

end YauGap.Spectral
