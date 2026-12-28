module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.TietzeExtension
public import YauGap.Spectral.NormalChainLimit
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

private theorem chain_integrable_bounded (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (h : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := h
  exact (integrable_const C).mono' hf.aestronglyMeasurable <|
    ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x

/-- Uniform convergence of the test functions passes through integration
against the fixed positive finite limit measure. -/
theorem normal_chain_positive_test_uniform_limit (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hUniform : ∀ i x, |f i x - g x| ≤ e i) :
    Tendsto (fun i => ∫ x, f i x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hUpper : Tendsto (fun i => e i * μ.real Set.univ) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul tendsto_const_nhds
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hUpper
  rw [dist_eq_norm, ← integral_sub (hf i) hg]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hUniform i x)

/-- Uniform convergence also passes through integration against a signed
finite limit, controlled by its genuine total variation. -/
theorem normal_chain_signed_test_uniform_limit (m : SignedMeasure X)
    [IsFiniteMeasure m.variation] (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ i, m.Integrable (f i)) (hg : m.Integrable g)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hUniform : ∀ i x, |f i x - g x| ≤ e i) :
    Tendsto (fun i => ∫ᵛ x, f i x ∂•m) atTop (𝓝 (∫ᵛ x, g x ∂•m)) := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hUpper : Tendsto (fun i => e i * ‖B‖ * m.variation.real Set.univ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (he.mul (tendsto_const_nhds (x := ‖B‖))).mul
      (tendsto_const_nhds (x := m.variation.real Set.univ))
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hUpper
  rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub (B := B) (hf i) hg]
  exact VectorMeasure.norm_integral_le_of_norm_le_const (B := B) (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hUniform i x)

/-- The common cross-gradient term cancels for the regular tests, before
approximating the continuous test. Thus no derivative of the limiting
test is required, including when it is the square of the Hölder limit. -/
theorem normal_chain_extend_linear_test
    (omega z : Measure X) [IsFiniteMeasure omega] [IsFiniteMeasure z]
    (m : SignedMeasure X) [IsFiniteMeasure m.variation] (n : ℝ)
    (φ : ℕ → X → ℝ) (ψ : X → ℝ) (hφm : ∀ i, Measurable (φ i)) (hψm : Measurable ψ)
    (hφB : ∀ i, ∃ C : ℝ, ∀ x, |φ i x| ≤ C) (hψB : ∃ C : ℝ, ∀ x, |ψ x| ≤ C)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hApprox : ∀ i x, |φ i x - ψ x| ≤ e i)
    (cross : ℕ → ℝ)
    (hBulk : ∀ i, (∫ᵛ x, φ i x ∂•m) = (∫ x, φ i x ∂z) - cross i)
    (hIntrinsic : ∀ i, (∫ x, φ i x ∂omega) = n / 2 * (∫ x, φ i x ∂z) - n * cross i) :
    (∫ x, ψ x ∂omega) = n * (∫ᵛ x, ψ x ∂•m) - n / 2 * (∫ x, ψ x ∂z) := by
  have homega := normal_chain_positive_test_uniform_limit omega φ ψ
    (fun i => chain_integrable_bounded omega (hφm i) (hφB i))
    (chain_integrable_bounded omega hψm hψB) e he hApprox
  have hz := normal_chain_positive_test_uniform_limit z φ ψ
    (fun i => chain_integrable_bounded z (hφm i) (hφB i))
    (chain_integrable_bounded z hψm hψB) e he hApprox
  have hm := normal_chain_signed_test_uniform_limit m φ ψ
    (fun i => chain_integrable_bounded m.variation (hφm i) (hφB i))
    (chain_integrable_bounded m.variation hψm hψB) e he hApprox
  have hRight := ((tendsto_const_nhds (x := n)).mul hm).sub
    ((tendsto_const_nhds (x := n / 2)).mul hz)
  refine tendsto_nhds_unique_of_forall homega hRight (fun i => ?_)
  rw [hBulk, hIntrinsic]
  ring

section SmoothTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every continuous scalar test on a compact subset of the Euclidean
ambient space is a uniform limit of ambient smooth tests. -/
theorem normal_chain_ambient_smooth_test_approximation {K : Set E} (hK : IsCompact K)
    (ψ : C(K, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x : K, |φ x - ψ x| ≤ ε := by
  obtain ⟨f, hf⟩ := ψ.exists_restrict_eq hK.isClosed
  have hUC : UniformContinuousOn f (Metric.cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ, hControl⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  obtain ⟨φ, hφ, hApprox⟩ := f.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min zero_lt_one hδ)
  refine ⟨φ, hφ, fun x => ?_⟩
  have hx : f x = ψ x := ContinuousMap.congr_fun hf x
  rw [← hx, ← Real.dist_eq]
  apply hApprox x ε
  intro y hy
  rw [Metric.mem_ball, lt_min_iff] at hy
  exact (hControl y (Metric.mem_cthickening_of_dist_le y (x : E) 1 K x.property hy.1.le)
    x (Metric.self_subset_cthickening _ x.property) hy.2).le

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem chain_compact_test_bound {K : Set E} (hK : IsCompact K) (g : C(K, ℝ)) :
    ∃ C : ℝ, ∀ x, |g x| ≤ C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image g.continuous
  obtain ⟨C, hC⟩ := (hg.image continuous_abs).bddAbove
  exact ⟨C, fun x => hC ⟨g x, ⟨x, rfl⟩, rfl⟩⟩

/-- On a compact subset of the ambient space, the two original smooth
linear tests determine the continuous test identity. The common gradient
term is eliminated at each smooth test before taking the uniform limit. -/
theorem normal_chain_extend_ambient_smooth_tests {K : Set E} (hK : IsCompact K)
    (omega z : Measure K) [IsFiniteMeasure omega] [IsFiniteMeasure z]
    (m : SignedMeasure K) [IsFiniteMeasure m.variation] (n : ℝ) (ψ : C(K, ℝ))
    (hTests : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → ∃ cross : ℝ,
      (∫ᵛ x : K, φ x ∂•m) = (∫ x : K, φ x ∂z) - cross ∧
      (∫ x : K, φ x ∂omega) = n / 2 * (∫ x : K, φ x ∂z) - n * cross) :
    (∫ x : K, ψ x ∂omega) = n * (∫ᵛ x : K, ψ x ∂•m) - n / 2 * (∫ x : K, ψ x ∂z) := by
  let e : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i
  have he : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  choose φ hφ hApprox using fun i =>
    normal_chain_ambient_smooth_test_approximation hK ψ (e i) (pow_pos (by norm_num) i)
  choose cross hBulk hIntrinsic using fun i => hTests (φ i) (hφ i)
  exact normal_chain_extend_linear_test omega z m n (fun i x => φ i x) ψ
    (fun i => ((hφ i).continuous.comp continuous_subtypeVal).measurable)
    ψ.continuous.measurable
    (fun i => chain_compact_test_bound hK ⟨_, (hφ i).continuous.comp continuous_subtypeVal⟩)
    (chain_compact_test_bound hK ψ)
    e he hApprox cross hBulk hIntrinsic

/-- Boundary square and fourth moments vanish on a compact Euclidean
surface when the original smooth linear tests and the cubic limit hold. -/
theorem normal_chain_smooth_tests_zero_boundary {K : Set E} (hK : IsCompact K)
    (n : ℝ) (hn : 0 < n) (omega z : Measure K) [IsFiniteMeasure omega] [IsFiniteMeasure z]
    (m : SignedMeasure K) [IsFiniteMeasure m.variation] (W : C(K, ℝ))
    (hTests : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → ∃ cross : ℝ,
      (∫ᵛ x : K, φ x ∂•m) = (∫ x : K, φ x ∂z) - cross ∧
      (∫ x : K, φ x ∂omega) = n / 2 * (∫ x : K, φ x ∂z) - n * cross)
    (hCubic : 3 * (∫ᵛ x, (W x)^2 ∂•m) = ∫ x, (W x)^2 ∂z) :
    (∫ x, (W x)^2 ∂z) = 0 ∧ (W =ᵐ[z] 0) ∧ (∫ x, (W x)^4 ∂z) = 0 := by
  let ψ : C(K, ℝ) := ⟨fun x => (W x)^2, W.continuous.pow 2⟩
  have hIdentity := normal_chain_extend_ambient_smooth_tests hK omega z m n ψ hTests
  change (∫ x, (W x)^2 ∂omega) = n * (∫ᵛ x, (W x)^2 ∂•m) -
    n / 2 * (∫ x, (W x)^2 ∂z) at hIdentity
  let cross := (∫ x, (W x)^2 ∂z) - (∫ᵛ x, (W x)^2 ∂•m)
  refine normal_chain_zero_boundary_moments n hn z omega m W cross
    (chain_integrable_bounded z ψ.continuous.measurable (chain_compact_test_bound hK ψ)) ?_ ?_ hCubic
  · dsimp [cross]
    ring
  · rw [hIdentity]
    dsimp [cross]
    ring

end SmoothTests

end YauGap.Spectral
