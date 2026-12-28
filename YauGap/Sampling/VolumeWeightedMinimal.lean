module

public import YauGap.Normal.Coupling
public import YauGap.Sampling.VolumeCouplingKernel
public import YauGap.Sampling.VolumeDensityMinimal
public import YauGap.Sampling.VolumeIntrinsicWeighted
public import YauGap.Sampling.VolumeSmallerCap
public import YauGap.Sampling.VolumeSpectralKernelEstimates

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric ProbabilityTheory Set YauGap.Resolvent
open scoped ContDiff ENNReal InnerProductSpace NNReal ProbabilityTheory

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The positive, constant-preserving and self-adjoint spectral heat has
a stationary Markov transition on the ambient trace measure. -/
theorem exists_volumeSurfaceSpectralHeat_kernel (hM : Hypersurface M) (t : ℝ≥0) :
    ∃ κ : Kernel (E (n + 2)) (E (n + 2)), IsMarkovKernel κ ∧
      κ ∘ₘ surfaceMeasure M = surfaceMeasure M ∧
      VolumeKernelRep (volumeSurfaceSpectralHeat hM t) κ := by
  have h_markov : YauGap.Normal.Markov hM (volumeSurfaceSpectralHeat hM t) :=
    ⟨volumeSurfaceSpectralHeat_nonneg hM t, volumeSurfaceSpectralHeat_one hM t,
      volumeSurfaceSpectralHeat_inner hM t⟩
  obtain ⟨π, h_finite, h_joint⟩ := h_markov.continuous_joint
  let : IsFiniteMeasure π := h_finite
  refine ⟨π.condKernel, inferInstance, ?_, ?_⟩
  · exact volumeCoupling_condKernel_stationary π h_joint.left h_joint.right
  · exact volumeCoupling_condKernel_ae hM _ π h_joint.left h_joint.right
      (fun u v => h_joint.pair_ae u v Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl)

/-- The weighted volume cost of §4.1 for actual minimal area and a
continuous piecewise smooth function given in smooth collar charts.
All scales and constants are chosen prior to the surface, area scaling,
positive density threshold and trace. -/
theorem exists_weighted_volume_cost_minimal (n : ℕ) (hn : 0 < n) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ d₀ ≤ 1 / 3 ∧ 0 ≤ K ∧
    ∀ d : ℝ, 0 < d → d ≤ d₀ →
    ∀ {M : Set (E (n + 2))} (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c ≠ ⊤)
      (σ : ℝ) (hσ : 0 < σ)
      (z : sphere (0 : E (n + 2)) 1 → ℝ) (hz : Measurable z)
      {ι : Type*} (O : ι → Set (E (n + 2))) (hO : ∀ i, IsOpen (O i))
      (h_cover : sphere (0 : E (n + 2)) 1 ⊆ ⋃ i, O i)
      (Y : ι → E (n + 2) → E n × ℝ) (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) (O i))
      (a b : ι → E n × ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
      (h_common : ∀ i u, a i (u, 0) = b i (u, 0))
      (h_repr : ∀ i (x : sphere (0 : E (n + 2)) 1), x.1 ∈ O i →
        z x = volumePiecewiseTrace (a i) (b i) (Y i x.1))
      (h_interface : ∀ i (x : sphere (0 : E (n + 2)) 1), x.1 ∈ O i →
        (x.1 ∈ M ↔ (Y i x.1).2 = 0)),
      let μ := volumeSphereTraceMeasure M c
      ∃ Z₀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x : sphere (0 : E (n + 2)) 1, Z₀ x.1 = z x) ∧
      (∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ Z₀ x.1) ∧
      (∀ x : M, f x.1 = z (volumeTraceInclusion hM x)) ∧
      IntegrableOn (fun x => z x ^ 2 / densityRadius μ n σ d x ^ 2)
        {x | densityRadius μ n σ d x < d / 4} (samplingSphereVolume (n + 1)) ∧
      σ * (∫ x in {x | densityRadius μ n σ d x < d / 4},
        z x ^ 2 / densityRadius μ n σ d x ^ 2 ∂samplingSphereVolume (n + 1)) ≤
      K * (σ * (∫ x, ‖sphereVolumeGradient Z₀ x.1‖ ^ 2 ∂samplingSphereVolume (n + 1)) +
        (∫ x, z x ^ 2 ∂μ) + (∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂(c • surfaceMeasure M))) := by
  classical
  obtain ⟨d₀, K, hd₀, h_small, hK, h_volume⟩ := exists_intrinsic_piecewise_weighted_volume_cost n hn
  refine ⟨d₀, K, hd₀, h_small, hK, ?_⟩
  intro d hd hd_small M hM c hc σ hσ z hz ι O hO h_cover Y hY a b ha hb h_common h_repr h_interface
  let r := volumeDyadicRadius (d₀ / 4)
  have h_r (j : ℕ) : 0 < r j := volumeDyadicRadius_pos (by positivity) j
  have h_r₁ (j : ℕ) : r j ≤ 1 := (volumeDyadicRadius_le_start (by positivity) j).trans (by linarith)
  choose κ h_markov h_stat h_rep using
    fun j => exists_volumeSurfaceSpectralHeat_kernel hM (Real.toNNReal (r j ^ 2))
  let : ∀ j, IsMarkovKernel (κ j) := h_markov
  obtain ⟨x₀, hx₀⟩ := hM.2.1.nonempty
  let xM : M := ⟨x₀, hx₀⟩
  let κM (j : ℕ) := volumeIntrinsicKernel hM xM (κ j)
  let : ∀ j, IsMarkovKernel (κM j) := fun j => isMarkovKernel_volumeIntrinsicKernel hM xM (κ j)
  have h_norm (p : sphere (0 : E (n + 2)) 1) : ‖p.1‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using p.2
  obtain ⟨Z₀, f, hf, hZ₀, h_diff, h_f, h_int, h_bound⟩ := h_volume hM c hc σ hσ κM z hz
    (fun j p ρ hρ => volumeIntrinsicSpectralKernel_ball hM hn xM (κ j) (h_stat j) c p.1
      (h_norm p) hρ (h_r j) (h_r₁ j) (h_rep j))
    (fun j p => volumeIntrinsicSpectralKernel_spread hM xM (κ j) (h_stat j) c p.1
      (h_norm p) (r j) (h_rep j))
    (fun j => volumeIntrinsicKernel_stationary hM xM (κ j) (h_stat j) c)
    (fun j f hf => volumeIntrinsicSpectralKernel_cross hM xM (κ j) (h_stat j) c
      (h_rep j) f hf.continuous)
    O hO h_cover Y hY a b ha hb h_common h_repr h_interface
  let μ := volumeSphereTraceMeasure M c
  let : IsFiniteMeasure μ := volumeSphereTraceMeasure_isFinite hM hc
  have hd₁ : d ≤ 1 := hd_small.trans (h_small.trans (by norm_num))
  obtain ⟨⟨ε, hε, h_lower⟩, _⟩ := volumeMinimal_densityRadius_basic hM hn c hc hσ hd hd₁
  have h_meas : Measurable (densityRadius μ n σ d) :=
    measurable_densityRadius_for_volume μ n hσ.le hd.le hε h_lower
  obtain ⟨h_int', h_cost⟩ := volumeCost_smaller_cap μ (samplingSphereVolume (n + 1))
    n σ z hd hd_small h_meas h_int
  exact ⟨Z₀, f, hf, hZ₀, h_diff, h_f, h_int', (mul_le_mul_of_nonneg_left h_cost hσ.le).trans h_bound⟩

end YauGap.Sampling
