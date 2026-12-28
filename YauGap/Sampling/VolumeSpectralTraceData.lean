module

public import YauGap.Sampling.VolumeSpectralHeat
public import YauGap.Sampling.VolumeTraceEnergy
public import YauGap.Sampling.VolumeHeatHilbertBasis

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory YauGap.Resolvent
open scoped ContDiff ENNReal InnerProductSpace NNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The normalized squared coefficients of the common smooth trace.
The scaling of the trace area is kept in each coefficient. -/
noncomputable def volumeSpectralTraceWeight (hM : Hypersurface M) (c : ℝ≥0∞)
    (f : E (n + 2) → ℝ) (hf : Continuous f) (i : SpectralIndex hM) : ℝ :=
  c.toReal * ⟪fullSpectralBasis hM i, surfaceL2 hM f hf⟫_ℝ ^ 2

theorem volumeSpectralTraceWeight_nonneg (hM : Hypersurface M) (c : ℝ≥0∞)
    (f : E (n + 2) → ℝ) (hf : Continuous f) (i : SpectralIndex hM) :
    0 ≤ volumeSpectralTraceWeight hM c f hf i :=
  mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem hasSum_volumeSpectralTraceWeight (hM : Hypersurface M) (c : ℝ≥0∞)
    (f : E (n + 2) → ℝ) (hf : Continuous f) :
    HasSum (volumeSpectralTraceWeight hM c f hf) (∫ x, f x ^ 2 ∂(c • surfaceMeasure M)) := by
  rw [integral_smul_measure, smul_eq_mul]
  have h := (heatBasis_hasSum_sq (fullSpectralBasis hM) (surfaceL2 hM f hf)).mul_left c.toReal
  rw [surfaceL2_norm_sq hM hf] at h
  exact h

theorem hasSum_volumeSpectralTraceWeight_energy (hM : Hypersurface M) (c : ℝ≥0∞)
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasSum (fun i => (i.1⁻¹ - 1) * volumeSpectralTraceWeight hM c f hf.continuous i)
      (∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂(c • surfaceMeasure M)) :=
  hasSum_volumeSmoothTraceEnergy_scaled hM f hf c

/-- The actual graph-resolvent heat operator supplies the intrinsic
quadratic form at the squared spatial radius. This identity is ready
for a kernel representation against the same normalized trace. -/
theorem hasSum_volumeSpectralTraceWeight_heat (hM : Hypersurface M) (c : ℝ≥0∞)
    (f : E (n + 2) → ℝ) (hf : Continuous f) (r : ℝ) :
    let u := surfaceL2 hM f hf
    let P := volumeSurfaceSpectralHeat hM (Real.toNNReal (r ^ 2))
    HasSum (fun i => Real.exp (-(r ^ 2 * (i.1⁻¹ - 1))) *
      volumeSpectralTraceWeight hM c f hf i) (c.toReal * ⟪u, P u⟫_ℝ) := by
  let e := fullSpectralBasis hM
  let t := Real.toNNReal (r ^ 2)
  let P := volumeSurfaceSpectralHeat hM t
  let u := surfaceL2 hM f hf
  have h_eigen (i : SpectralIndex hM) : P (e i) = Real.exp (-(r ^ 2 * (i.1⁻¹ - 1))) • e i := by
    simpa only [P, t, Real.coe_toNNReal _ (sq_nonneg r)] using volumeSurfaceSpectralHeat_basis hM t i
  have h := heatBasis_hasSum_quadratic e P (volumeSurfaceSpectralHeat_inner hM t)
    (fun i : SpectralIndex hM => i.1⁻¹ - 1) r h_eigen u
  change HasSum (fun i => Real.exp (-(r ^ 2 * (i.1⁻¹ - 1))) *
    volumeSpectralTraceWeight hM c f hf i) (c.toReal * ⟪u, P u⟫_ℝ)
  convert h.mul_left c.toReal using 1
  funext i
  unfold volumeSpectralTraceWeight
  dsimp only [u, e]
  ring

end YauGap.Sampling
