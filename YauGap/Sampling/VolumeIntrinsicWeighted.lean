module

public import YauGap.Sampling.VolumeCanonicalTraceMeasure
public import YauGap.Sampling.VolumePiecewiseSphereBudget
public import YauGap.Sampling.VolumeSpectralTraceData
public import YauGap.Sampling.VolumeTraceRepresentative

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric ProbabilityTheory Set YauGap.Resolvent
open scoped ContDiff ENNReal InnerProductSpace NNReal ProbabilityTheory

/-- The dimension-dependent weighted volume estimate for the actual
scaled minimal area. The remaining kernel inputs are the intrinsic
transition bounds, stationarity, and representation of spectral heat. -/
theorem exists_intrinsic_piecewise_weighted_volume_cost (n : ℕ) (hn : 0 < n) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ d₀ ≤ 1 / 3 ∧ 0 ≤ K ∧
    ∀ {M : Set (E (n + 2))} (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c ≠ ⊤)
      (σ : ℝ) (hσ : 0 < σ)
      (κ : ℕ → Kernel M M) [∀ j, IsMarkovKernel (κ j)]
      (z : sphere (0 : E (n + 2)) 1 → ℝ) (hz : Measurable z),
      let μ := volumeSphereTraceMeasure M c
      let μM := volumeIntrinsicTraceMeasure M c
      let r := volumeDyadicRadius (d₀ / 4)
      (∀ j (w : sphere (0 : E (n + 2)) 1) ρ, 0 < ρ → ∀ᵐ x : M ∂μM,
        κ j x {y | dist y.1 w.1 < ρ} ≤
          ENNReal.ofReal (Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * (ρ / r j) ^ n)) →
      (∀ j (w : sphere (0 : E (n + 2)) 1), ∀ᵐ x : M ∂μM,
        (∫⁻ v, ENNReal.ofReal (dist v.1 w.1 ^ 2) ∂κ j x) ≤
          ENNReal.ofReal (dist x.1 w.1 ^ 2 + 2 * (n : ℝ) * r j ^ 2)) →
      (∀ j, κ j ∘ₘ μM = μM) →
      (∀ j (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f),
        let u := surfaceL2 hM f hf.continuous
        (∫ x : M, f x.1 * (∫ y : M, f y.1 ∂κ j x) ∂μM) =
          c.toReal * ⟪u, volumeSurfaceSpectralHeat hM (Real.toNNReal (r j ^ 2)) u⟫_ℝ) →
      ∀ {ι : Type*} (O : ι → Set (E (n + 2))) (hO : ∀ i, IsOpen (O i))
      (h_cover : sphere (0 : E (n + 2)) 1 ⊆ ⋃ i, O i)
      (Y : ι → E (n + 2) → E n × ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
      (a b : ι → E n × ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
      (h_common : ∀ i u, a i (u, 0) = b i (u, 0))
      (h_repr : ∀ i (x : sphere (0 : E (n + 2)) 1), x.1 ∈ O i →
        z x = volumePiecewiseTrace (a i) (b i) (Y i x.1))
      (h_interface : ∀ i (x : sphere (0 : E (n + 2)) 1), x.1 ∈ O i →
        (x.1 ∈ M ↔ (Y i x.1).2 = 0)),
      ∃ Z₀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x : sphere (0 : E (n + 2)) 1, Z₀ x.1 = z x) ∧
      (∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ Z₀ x.1) ∧
      (∀ x : M, f x.1 = z (volumeTraceInclusion hM x)) ∧
      IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ d₀ x ^ 2)
        {x | densityRadius μ n σ d₀ x < d₀ / 4} (samplingSphereVolume (n + 1)) ∧
      σ * (∫ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
        z x ^ 2 / densityRadius μ n σ d₀ x ^ 2 ∂samplingSphereVolume (n + 1)) ≤
      K * (σ * (∫ x, ‖sphereVolumeGradient Z₀ x.1‖ ^ 2 ∂samplingSphereVolume (n + 1)) +
        (∫ x, z x ^ 2 ∂μ) + (∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂(c • surfaceMeasure M))) := by
  classical
  let C : ℝ := 2 * ((n : ℝ) + 5)
  let d₀ := 1 / (24 * C + 3)
  let A := Real.exp ((n : ℝ) / 4) * 2 ^ n
  let Θ := Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hd₀ : 0 < d₀ := by positivity
  have hd₁ : d₀ ≤ 1 / 3 := by
    dsimp only [d₀]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hA : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hΘ : 0 ≤ Θ := Real.exp_nonneg _
  have hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2 := by
    dsimp [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h_small : 24 * C * (d₀ / 4) ≤ 1 / 2 := by
    have h_eq : 24 * C * (d₀ / 4) = (6 * C) / (24 * C + 3) := by dsimp only [d₀]; ring
    rw [h_eq]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt ((1 + A * 1) * (A * 5 ^ n)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK, h_budget⟩ := exists_piecewise_weighted_sphere_volume_cost (E := E n)
    n M₀ hn hd₀ hd₁ (a := 1) zero_lt_one le_rfl hA hM₀.le hC hΘ hpq (by norm_num) (by norm_num)
    hChoose h_small
  refine ⟨d₀, K, hd₀, hd₁, hK, ?_⟩
  intro M hM c hc σ hσ κ instκ z hz
  dsimp only
  intro h_growth h_spread h_stat h_cross
    ι O hO h_cover Y hY a b ha hb h_common h_repr h_interface
  let S := sphere (0 : E (n + 2)) 1
  let μ := volumeSphereTraceMeasure M c
  let μM := volumeIntrinsicTraceMeasure M c
  let r := volumeDyadicRadius (d₀ / 4)
  let : IsFiniteMeasure μ := volumeSphereTraceMeasure_isFinite hM hc
  let : IsFiniteMeasure μM := volumeIntrinsicTraceMeasure_isFinite hM hc
  have hmon : RadialMassGrowth μ n d₀ A := radialMassGrowth_volumeSphereTraceMeasure hM c hc (by linarith)
  have h_Msphere : M ⊆ S := fun x hx => by
    simpa only [S, mem_sphere, dist_zero_right] using hM.2.2.1 x hx
  obtain ⟨f, hf, h_f⟩ := exists_smooth_volumeTraceRepresentative hM z O hO
    (h_Msphere.trans h_cover) Y hY a b ha h_common (fun i x _ hx => h_repr i x hx)
    (fun i x hx h_in => (h_interface i ⟨x, h_Msphere hx⟩ h_in).1 hx)
  obtain ⟨x₀, hx₀⟩ := hM.2.1.nonempty
  let x₀M : M := ⟨x₀, hx₀⟩
  let e := volumeTraceInclusion hM
  let g := volumeTraceProjection x₀M
  let he := measurable_volumeTraceInclusion hM
  let hg := measurable_volumeTraceProjection hM x₀M
  let κS (j : ℕ) := volumeAmbientKernel (κ j) e g hg
  let : ∀ j, IsMarkovKernel (κS j) := fun j => isMarkovKernel_volumeAmbientKernel (κ j) he hg
  have h_map : μM.map e = μ := map_volumeIntrinsicTraceMeasure_inclusion hM c
  have h_fM (x : M) : z (e x) = f x.1 := (h_f (e x) x.2).symm
  have h_trace : Integrable (fun x => z x ^ 2) μ := by
    have h_int := (surface_integrable_of_continuousOn hM (hf.continuous.pow 2).continuousOn).smul_measure hc
    rw [← map_volumeIntrinsicTraceMeasure_val hM c] at h_int
    have h_int' : Integrable (fun x : M => f x.1 ^ 2) μM :=
      (integrable_map_measure (hf.continuous.pow 2).aestronglyMeasurable
        measurable_subtypeVal.aemeasurable).1 h_int
    rw [← h_map]
    apply (integrable_map_measure (hz.pow_const 2).aestronglyMeasurable he.aemeasurable).2
    exact h_int'.congr (ae_of_all _ (fun x => congrArg (· ^ 2) (h_fM x).symm))
  let W := volumeSpectralTraceWeight hM c f hf.continuous
  let eig (i : SpectralIndex hM) := i.1⁻¹ - 1
  have h_mass := hasSum_volumeSpectralTraceWeight hM c f hf.continuous
  have h_energy := hasSum_volumeSpectralTraceWeight_energy hM c f hf
  have hκ_growth (j : ℕ) (w : S) (ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᵐ y ∂μ, κS j y (ball w ρ) ≤ ENNReal.ofReal (Θ * (ρ / r j) ^ n) := by
    rw [← h_map]
    exact volumeTraceKernel_ae_ball_bound hM x₀M (κ j) μM w ρ _
      (h_growth j w ρ hρ)
  have hκ_spread (j : ℕ) (w : S) : ∀ᵐ y ∂μ,
      (∫⁻ v, ENNReal.ofReal (dist v w ^ 2) ∂κS j y) ≤
        ENNReal.ofReal (dist y w ^ 2 + 2 * (n : ℝ) * r j ^ 2) := by
    rw [← h_map]
    exact volumeTraceKernel_ae_chord_moment hM x₀M (κ j) μM w _
      (h_spread j w)
  have hκ_stat (j : ℕ) : κS j ∘ₘ μ = μ := by
    rw [← h_map]
    exact volumeAmbientKernel_stationary (κ j) μM he hg
      (volumeTraceProjection_leftInverse hM x₀M) (h_stat j)
  have h_norm : (∫ x, z x ^ 2 ∂μ) = ∑' i, W i := by
    rw [integral_volumeSphereTrace_of_ambient hM c _ (hz.pow_const 2) _
      (hf.continuous.pow 2).measurable (fun x => congrArg (· ^ 2) (h_fM x))]
    exact h_mass.tsum_eq.symm
  have hκ_cross (j : ℕ) : (∫ x, z x * (∫ y, z y ∂κS j x) ∂μ) =
      ∑' i, Real.exp (-(r j ^ 2 * eig i)) * W i := by
    rw [← h_map, integral_volumeAmbientKernel_cross (κ j) μM he hg
      (volumeTraceProjection_leftInverse hM x₀M) z hz]
    calc
      _ = ∫ x : M, f x.1 * (∫ y : M, f y.1 ∂κ j x) ∂μM := by
        apply integral_congr_ae
        refine ae_of_all _ (fun x => ?_)
        change z (e x) * (∫ y : M, z (e y) ∂κ j x) = _
        rw [h_fM x, integral_congr_ae (ae_of_all _ h_fM)]
      _ = c.toReal * ⟪surfaceL2 hM f hf.continuous, volumeSurfaceSpectralHeat hM
          (Real.toNNReal (r j ^ 2)) (surfaceL2 hM f hf.continuous)⟫_ℝ := h_cross j f hf
      _ = _ := (hasSum_volumeSpectralTraceWeight_heat hM c f hf.continuous (r j)).tsum_eq.symm
  obtain ⟨Z₀, hZ₀, h_diff, h_int, h_bound⟩ := h_budget hM μ
    (volumeSphereTraceMeasure_ae_on_surface hM c) σ hσ hmon κS z hz eig W
    (volumeHeatMode_nonneg hM) (volumeSpectralTraceWeight_nonneg hM c f hf.continuous)
    h_mass.summable h_energy.summable h_trace hκ_growth hκ_spread hκ_stat h_norm hκ_cross
    O hO h_cover Y hY a b ha hb h_common h_repr h_interface
  refine ⟨Z₀, f, hf, hZ₀, h_diff, fun x => (h_fM x).symm, h_int, ?_⟩
  rw [← h_energy.tsum_eq]
  exact h_bound

end YauGap.Sampling
