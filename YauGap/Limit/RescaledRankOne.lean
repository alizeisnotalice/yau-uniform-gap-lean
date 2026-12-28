module

public import YauGap.Limit.RescaledCoefficient
public import YauGap.Limit.RescaledIntegrationByParts
public import YauGap.Limit.RescaledResidual

/-! # The rank-one residual from exact covariant chart tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Function MeasureTheory Metric Set
open scoped Topology ContDiff InnerProductSpace

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

/-- The weak Hessian of a rescaled potential is tested against coordinate
volume, while its jump is tested against actual rescaled area. For
bounded height and area, the normalized Euclidean conormal gives the same
limiting rank-one test as the Riemannian covector. -/
theorem rank_one_residual_of_covariant_chart_tests
    (dx : Measure E) [IsFiniteMeasure dx] (m : ℕ → Measure Z) [∀ i, IsFiniteMeasure (m i)]
    (q : Z → E) (hq : Measurable q) (D : Set E) (e : sphere (0 : E) 1) (v : E)
    {w p J R Γ : ℕ → E → ℝ} {V : ℕ → Z → ℝ} {a : ℕ → Z → E}
    (hV : ∀ i, Measurable (V i)) (ha : ∀ i, Measurable (a i))
    {L M : ℝ} (hL : 0 ≤ L) (hVL : ∀ᶠ i in atTop, ∀ z, ‖V i z‖ ≤ L)
    (hM : ∀ᶠ i in atTop, (m i).real univ ≤ M)
    (hJ : ∀ i x, x ∈ D → ContDiffAt ℝ ∞ (J i) x) (hJ₀ : ∀ i x, x ∈ D → J i x ≠ 0)
    (hJlim : TendstoUniformly (fun i z => J i (q z)) (fun _ => 1) atTop)
    (halim : TendstoUniformly (fun i z => ‖a i z‖) (fun _ => 1) atTop)
    (hJm : ∀ i, Measurable (J i))
    (hR : ∀ i, MemLp (R i) 2 dx)
    (hR₀ : Tendsto (fun i => ∫ x, R i x ^ 2 ∂dx) atTop (𝓝 0))
    (hΓ : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ x ∂dx, ‖Γ i x‖ ≤ ε)
    (hfirst : ∀ i (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ x, w i x * fderiv ℝ ψ x v ∂dx) = -(∫ x, p i x * ψ x ∂dx))
    (hcov : ∀ i (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      -(∫ x, p i x * (fderiv ℝ ψ x v * J i x + ψ x * fderiv ℝ (J i) x v) ∂dx) -
          (∫ x, Γ i x * ψ x * J i x ∂dx) =
        (∫ x, R i x * ψ x * J i x ∂dx) -
          (∫ z, (V i z * ⟪v, a i z⟫_ℝ ^ 2) * ψ (q z) ∂m i))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    Tendsto (fun i => (∫ x, w i x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂dx) +
      (∫ z, (φ (q z) * ⟪v, (unitConormal e (a i z)).val⟫_ℝ ^ 2) * V i z ∂m i)) atTop (𝓝 0) := by
  let P i (z : Z) := (φ (q z) * ⟪v, (unitConormal e (a i z)).val⟫_ℝ ^ 2) * V i z
  let b i (z : Z) := ‖a i z‖ ^ 2 / J i (q z)
  have hblim : TendstoUniformlyOn b (fun _ => 1) atTop univ :=
    tendstoUniformlyOn_jump_density_ratio
      (tendstoUniformlyOn_univ.mpr halim) (tendstoUniformlyOn_univ.mpr hJlim)
  have hbs := Metric.tendstoUniformlyOn_iff.mp hblim
  obtain ⟨B, _, hB⟩ := hcs.exists_bound_iteratedFDeriv hφ 0
  have hφB (x : E) : ‖φ x‖ ≤ B := by simpa using hB 0 le_rfl x
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hφC (x : E) : ‖φ x‖ ≤ C := (hφB x).trans (le_max_left _ _)
  let L' := C * ‖v‖ ^ 2 * L
  have hL' : 0 ≤ L' := by dsimp [L']; positivity
  have hP : ∀ᶠ i in atTop, ∀ z, ‖P i z‖ ≤ L' := by
    filter_upwards [hVL] with i hi z
    have hn := mem_sphere_zero_iff_norm.mp (unitConormal e (a i z)).property
    have hinner := abs_real_inner_le_norm v (unitConormal e (a i z)).val
    rw [hn, mul_one] at hinner
    calc
      _ = ‖φ (q z)‖ * |⟪v, (unitConormal e (a i z)).val⟫_ℝ| ^ 2 * ‖V i z‖ := by
        simp [P, norm_mul, norm_pow, Real.norm_eq_abs]
      _ ≤ L' := by
        dsimp [L']
        have hinner₂ := pow_le_pow_left₀ (abs_nonneg _) hinner 2
        exact mul_le_mul (mul_le_mul (hφC (q z)) hinner₂ (sq_nonneg _) hC.le)
          (hi z) (abs_nonneg _) (by positivity)
  have hPm (i : ℕ) : Measurable (P i) := by
    have hn := measurable_subtypeVal.comp ((measurable_unitConormal e).comp (ha i))
    have hinner : Measurable (fun z => ⟪v, (unitConormal e (a i z)).val⟫_ℝ) :=
      (innerSL ℝ v).continuous.measurable.comp hn
    exact ((hφ.continuous.measurable.comp hq).mul (hinner.pow_const 2)).mul (hV i)
  have hbm (i : ℕ) : Measurable (b i) := ((ha i).norm.pow_const 2).div ((hJm i).comp hq)
  have hsmallQ : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ z ∂(m i), ‖P i z * (1 - b i z)‖ ≤ ε := by
    intro ε hε
    have hLadd : 0 < L' + 1 := by positivity
    filter_upwards [hP, hbs (ε / (L' + 1)) (div_pos hε hLadd)] with i hi hh
    exact ae_of_all _ fun z => by
      rw [norm_mul, ← dist_eq_norm]
      calc
        _ ≤ (L' + 1) * (ε / (L' + 1)) := by
          gcongr
          · exact (hi z).trans (le_add_of_nonneg_right zero_le_one)
          · exact (hh z (mem_univ _)).le
        _ = ε := by field_simp
  have hsmallG : ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ x ∂dx, ‖Γ i x * φ x‖ ≤ ε := by
    intro ε hε
    filter_upwards [hΓ (ε / C) (div_pos hε hC)] with i hi
    filter_upwards [hi] with x hx
    rw [norm_mul]
    calc
      _ ≤ ε / C * C := mul_le_mul hx (hφC x) (norm_nonneg _) (div_pos hε hC).le
      _ = ε := div_mul_cancel₀ _ hC.ne'
  have hQ₀ := integral_tendsto_zero_of_ae_eventually_small hM hsmallQ
  have hG₀ := integral_tendsto_zero_of_ae_eventually_small
    (μ := fun _ => dx) (M := dx.real univ) (Eventually.of_forall (fun _ => le_rfl)) hsmallG
  have hφLp : MemLp φ 2 dx :=
    MemLp.of_bound hφ.continuous.aestronglyMeasurable C (ae_of_all _ hφC)
  have hRtest := integral_mul_tendsto_zero_of_sq_tendsto_zero hR
    (fun _ => hφLp) hR₀ (B := ∫ x, φ x ^ 2 ∂dx) (Eventually.of_forall (fun _ => le_rfl))
  have hlim := (hRtest.add hG₀).add hQ₀
  have hEq : ∀ᶠ i in atTop, (∫ x, w i x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂dx) +
      (∫ z, P i z ∂m i) =
      (∫ x, R i x * φ x ∂dx) + (∫ x, Γ i x * φ x ∂dx) +
        (∫ z, P i z * (1 - b i z) ∂m i) := by
    filter_upwards [hP, hbs 1 zero_lt_one] with i hi hb
    have hPi : Integrable (P i) (m i) :=
      memLp_one_iff_integrable.mp (MemLp.of_bound (hPm i).aestronglyMeasurable L' (ae_of_all _ hi))
    have hPbi : Integrable (fun z => P i z * b i z) (m i) := by
      apply hPi.mul_bdd (c := 2) (hbm i).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        have h := hb z (mem_univ z)
        rw [dist_comm, Real.dist_eq] at h
        exact (abs_le.mpr ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩ :
          |b i z| ≤ 2)
    have hh := euclidean_hessian_test_of_weighted dx (m i) q D v (hJ i) (hJ₀ i)
      (hfirst i) (hcov i) hφ hcs hs
    rw [hh]
    have h1 : (∫ z, (V i z * ⟪v, a i z⟫_ℝ ^ 2) * (φ (q z) / J i (q z)) ∂m i) =
        ∫ z, P i z * b i z ∂m i := by
      congr with z
      rw [inner_sq_eq_norm_sq_mul_inner_unitConormal_sq e]
      dsimp only [P, b]
      simp only [div_eq_mul_inv]
      ring
    have h2 : (∫ z, P i z * (1 - b i z) ∂m i) =
        (∫ z, P i z ∂m i) - (∫ z, P i z * b i z ∂m i) := by
      simp_rw [mul_sub, mul_one]
      exact integral_sub hPi hPbi
    rw [h1, h2]
    ring
  exact (by simpa using hlim :
    Tendsto (fun i => (∫ x, R i x * φ x ∂dx) + (∫ x, Γ i x * φ x ∂dx) +
      (∫ z, P i z * (1 - b i z) ∂m i)) atTop (𝓝 0)).congr'
    (hEq.mono fun _ h => h.symm)

end YauGap.Limit
