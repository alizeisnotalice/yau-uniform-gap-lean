module

public import YauGap.Rayleigh
public import YauGap.Sampling.VolumeTangentIntrinsic

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Two representatives with the same restriction to the unit sphere
give the same ambient energy if each is differentiable almost everywhere. -/
theorem volumeSphereEnergy_congr
    (Z W : E (n + 2) → ℝ)
    (hZ : ∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ Z x.1)
    (hW : ∀ᵐ x ∂samplingSphereVolume (n + 1), DifferentiableAt ℝ W x.1)
    (h_eq : EqOn Z W (sphere (0 : E (n + 2)) 1)) :
    (∫ x, ‖sphereVolumeGradient Z x.1‖ ^ 2 ∂samplingSphereVolume (n + 1)) =
      ∫ x, ‖sphereVolumeGradient W x.1‖ ^ 2 ∂samplingSphereVolume (n + 1) := by
  apply integral_congr_ae
  filter_upwards [hZ, hW] with x hxZ hxW
  have hx : ‖x.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.2
  have h_grad := sphereVolumeGradient_eq_of_eventuallyEq_on_sphere x.1 hx Z W hxZ hxW
    (Eventually.of_forall fun y hy => h_eq (show y ∈ sphere (0 : E (n + 2)) 1 from by
      simpa only [mem_sphere, dist_zero_right] using hy))
  rw [h_grad]

/-- The surface energy of a differentiable representative likewise
depends only on the common thermal trace, for every area scaling. -/
theorem volumeTraceEnergy_congr (hM : Hypersurface M) (c : ℝ≥0∞)
    (f g : E (n + 2) → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h_eq : EqOn f g M) :
    (∫ x, ‖surfaceGradient M f x‖ ^ 2 ∂(c • surfaceMeasure M)) =
      ∫ x, ‖surfaceGradient M g x‖ ^ 2 ∂(c • surfaceMeasure M) := by
  apply integral_congr_ae
  have h_on : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [Measure.ae_smul_measure h_on c] with x hx
  rw [surfaceGradient_congr hM.2.2.2.1 hf hg h_eq hx]

end YauGap.Sampling
