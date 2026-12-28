module

public import YauGap.Sampling.VolumeIntrinsicKernelTransport
public import YauGap.Sampling.VolumeSpectralHeatBarrier
public import YauGap.Sampling.VolumeHeatChord
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric ProbabilityTheory Set YauGap.Resolvent
open scoped ContDiff ENNReal InnerProductSpace NNReal ProbabilityTheory

variable {n : ℕ} {M : Set (E (n + 2))}

/-- An ambient probability kernel that realizes a specified heat operator
on every class in the actual surface L² space. -/
def VolumeKernelRep (P : ScalarL2 M →L[ℝ] ScalarL2 M)
    (κ : Kernel (E (n + 2)) (E (n + 2))) : Prop :=
  ∀ v : ScalarL2 M,
    (fun x => ∫ y, v y ∂κ x) =ᵐ[surfaceMeasure M] (P v : E (n + 2) → ℝ)

theorem VolumeKernelRep.ambient_test {P : ScalarL2 M →L[ℝ] ScalarL2 M}
    {κ : Kernel (E (n + 2)) (E (n + 2))} (h_rep : VolumeKernelRep P κ)
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M)
    (v : ScalarL2 M) (f : E (n + 2) → ℝ) (h_f : f =ᵐ[surfaceMeasure M] (v : E (n + 2) → ℝ)) :
    (fun x => ∫ y, f y ∂κ x) =ᵐ[surfaceMeasure M] (P v : E (n + 2) → ℝ) := by
  let H (μ : Measure (E (n + 2))) : Prop := f =ᵐ[μ] (v : E (n + 2) → ℝ)
  have h : H (κ ∘ₘ surfaceMeasure M) := (congrArg H h_stat).mpr h_f
  filter_upwards [h_rep v, Measure.ae_ae_of_ae_comp h] with x hp hx
  rw [integral_congr_ae hx, hp]

/-- The scalar heat comparison gives the claimed growth on every open
comparison ball for almost every starting point of the same kernel. -/
theorem volumeIntrinsicSpectralKernel_ball (hM : Hypersurface M) (hn : 0 < n) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2))) [IsMarkovKernel κ]
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M) (c : ℝ≥0∞)
    (p : E (n + 2)) (hp : ‖p‖ = 1) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (h_rep : VolumeKernelRep (volumeSurfaceSpectralHeat hM (Real.toNNReal (r ^ 2))) κ) :
    ∀ᵐ x : M ∂volumeIntrinsicTraceMeasure M c,
      volumeIntrinsicKernel hM x₀ κ x {y | dist y.1 p < ρ} ≤
        ENNReal.ofReal (Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * (ρ / r) ^ n) := by
  obtain ⟨u, hu, h_le⟩ := volumeSurfaceSpectralHeat_ball_upper hM hn p hp hρ hr hr₁
  let f := (ball p ρ).indicator (fun _ => (1 : ℝ))
  have h_rep' := h_rep.ambient_test h_stat u f hu.symm
  have h_ball := ae_volumeIntrinsicTrace_of_surfaceMeasure hM c (h_rep'.trans_le h_le)
  filter_upwards [h_ball, ae_map_volumeIntrinsicKernel_val hM x₀ κ h_stat c] with x h_bound hx
  have h_mass : volumeIntrinsicKernel hM x₀ κ x {y | dist y.1 p < ρ} = κ x.1 (ball p ρ) := by
    rw [← hx, Measure.map_apply measurable_subtypeVal measurableSet_ball]
    rfl
  change (∫ y, f y ∂κ x.1) ≤ _ at h_bound
  rw [h_mass, ← ENNReal.ofReal_toReal (measure_ne_top (κ x.1) (ball p ρ))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, (ball p ρ).indicator (1 : E (n + 2) → ℝ) y ∂κ x.1) ≤ _ at h_bound
  simpa only [integral_indicator_one measurableSet_ball, measureReal_def] using h_bound

/-- The exact centered chord evolution provides the corresponding local
second moment for the disintegrated law. -/
theorem volumeIntrinsicSpectralKernel_spread (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2)))
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M) (c : ℝ≥0∞)
    (p : E (n + 2)) (hp : ‖p‖ = 1) (r : ℝ)
    (h_rep : VolumeKernelRep (volumeSurfaceSpectralHeat hM (Real.toNNReal (r ^ 2))) κ) :
    ∀ᵐ x : M ∂volumeIntrinsicTraceMeasure M c,
      (∫⁻ y, ENNReal.ofReal (dist y.1 p ^ 2) ∂volumeIntrinsicKernel hM x₀ κ x) ≤
        ENNReal.ofReal (dist x.1 p ^ 2 + 2 * (n : ℝ) * r ^ 2) := by
  let q := volumeSquaredChord p
  have hq : Continuous q := (contDiff_volumeSquaredChord p).continuous
  let u := surfaceL2 hM q hq
  have h_rep' := h_rep.ambient_test h_stat u q (surfaceL2_ae hM q hq).symm
  have h_le := volumeSurfaceSpectralHeat_chord_moment_le hM (Real.toNNReal (r ^ 2)) p hp
  have h_bound := ae_volumeIntrinsicTrace_of_surfaceMeasure hM c (h_rep'.trans_le h_le)
  have h_int : Integrable q (κ ∘ₘ surfaceMeasure M) := by
    rw [h_stat]
    exact surface_integrable_of_continuousOn hM hq.continuousOn
  have h_int' := ae_volumeIntrinsicTrace_of_surfaceMeasure hM c
    (Measure.ae_integrable_of_integrable_comp h_int)
  filter_upwards [h_bound, h_int', ae_map_volumeIntrinsicKernel_val hM x₀ κ h_stat c] with x hb hi hx
  have h_nonneg : 0 ≤ᵐ[κ x.1] q := ae_of_all _ fun _ => sq_nonneg _
  simp only [dist_eq_norm]
  change (∫⁻ y, ENNReal.ofReal (q y.1) ∂volumeIntrinsicKernel hM x₀ κ x) ≤
    ENNReal.ofReal (q x.1 + 2 * (n : ℝ) * r ^ 2)
  rw [← lintegral_map (f := fun y => ENNReal.ofReal (q y)) hq.measurable.ennreal_ofReal
    measurable_subtypeVal, hx,
    ← ofReal_integral_eq_lintegral_ofReal hi h_nonneg]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.coe_toNNReal _ (sq_nonneg r)] using hb)

/-- The same projected kernel retains the spectral mixed quadratic
term, including an arbitrary finite scaling and the zero scaling. -/
theorem volumeIntrinsicSpectralKernel_cross (hM : Hypersurface M) (x₀ : M)
    (κ : Kernel (E (n + 2)) (E (n + 2))) [IsMarkovKernel κ]
    (h_stat : κ ∘ₘ surfaceMeasure M = surfaceMeasure M) (c : ℝ≥0∞)
    {P : ScalarL2 M →L[ℝ] ScalarL2 M} (h_rep : VolumeKernelRep P κ)
    (f : E (n + 2) → ℝ) (hf : Continuous f) :
    let u := surfaceL2 hM f hf
    (∫ x : M, f x.1 * (∫ y : M, f y.1 ∂volumeIntrinsicKernel hM x₀ κ x)
      ∂volumeIntrinsicTraceMeasure M c) = c.toReal * ⟪u, P u⟫_ℝ := by
  let u := surfaceL2 hM f hf
  let μ := volumeIntrinsicTraceMeasure M c
  let K := volumeIntrinsicKernel hM x₀ κ
  let g := fun x => ∫ y, f y ∂κ x
  have hg : Measurable g := (hf.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have h_repr := h_rep.ambient_test h_stat u f (surfaceL2_ae hM f hf).symm
  have h_first : (∫ x : M, f x.1 * (∫ y : M, f y.1 ∂K x) ∂μ) = ∫ x : M, f x.1 * g x.1 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_map_volumeIntrinsicKernel_val hM x₀ κ h_stat c] with x hx
    change f x.1 * (∫ y : M, f y.1 ∂K x) = f x.1 * (∫ y, f y ∂κ x.1)
    rw [← integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable, hx]
  change (∫ x : M, f x.1 * (∫ y : M, f y.1 ∂K x) ∂μ) = c.toReal * ⟪u, P u⟫_ℝ
  rw [h_first, ← integral_map (f := fun x => f x * g x) measurable_subtypeVal.aemeasurable
    (hf.measurable.mul hg).aestronglyMeasurable,
    map_volumeIntrinsicTraceMeasure_val hM c, integral_smul_measure, smul_eq_mul, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [h_repr, surfaceL2_ae hM f hf] with x h_g h_u
  change u x = f x at h_u
  change f x * g x = ⟪u x, (P u) x⟫_ℝ
  rw [show g x = (P u) x from h_g, ← h_u]
  simp only [RCLike.inner_apply', RCLike.conj_to_real]

end YauGap.Sampling
