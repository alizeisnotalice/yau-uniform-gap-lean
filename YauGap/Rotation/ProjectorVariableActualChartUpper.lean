module

public import YauGap.Rotation.ProjectorSphereChartTransfer

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal InnerProductSpace NNReal
open YauGap.Sampling

namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
local notation "T" x => (ℝ ∙ x)ᗮ

/-- True chart pushforward upper measure distortion for a nonnegative
integrand dominated on the coordinate disk by an arbitrary nonnegative test. -/
theorem projectorVariable_sphereChart_volume_upper (x:F) (hx:‖x‖=1) (m:ℕ)
    (hm:Module.finrank ℝ (T x)=m) {U:Set (T x)} (hU:MeasurableSet U) (hU':U⊆ball 0 (1/2))
    (g:F → ℝ≥0∞) (v:↥((ℝ ∙ x)ᗮ) → ℝ≥0∞) (hv:∀u∈U,g (sphereVolumeChart x u)≤v u):
    (∫⁻ q in sphereVolumeChart x '' U,g q∂(μHE[m]:Measure F))≤(2:ℝ≥0∞)^m*(∫⁻ u,v u) := by
  have hV:=(sphereChartPullback_restrict_comparison x hx m (r:=1/2) le_rfl).2
  rw [←hm,InnerProductSpace.euclideanHausdorffMeasure_eq_volume,hm] at hV
  have hVU:=Measure.restrict_mono_measure (s:=U) hV
  rw [Measure.restrict_restrict_of_subset hU',Measure.restrict_smul,Measure.restrict_restrict_of_subset hU'] at hVU
  rw [←projector_sphereChart_lintegral x (μHE[m]:Measure F) U g]
  calc
    _≤∫⁻ u in U,v u∂((μHE[m]:Measure F).comap (sphereVolumeChart x)):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with u hu
      exact hv u hu
    _≤∫⁻ u,v u∂((2:ℝ≥0∞)^m•(volume:Measure (T x)).restrict U):=lintegral_mono' hVU le_rfl
    _=(2:ℝ≥0∞)^m*(∫⁻ u in U,v u):=by rw [lintegral_smul_measure,smul_eq_mul]
    _≤_:=mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

end YauGap.Rotation
