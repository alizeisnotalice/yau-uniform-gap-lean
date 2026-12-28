module
public import YauGap.Rotation.AngularScaleGeometryTraceCovariant

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

variable {X:Type*}[MeasurableSpace X]

/-- Convert a genuine nonnegative finite integral estimate to ordinary
real Bochner integrals, without a spurious toReal inequality at top. -/
theorem angularScale_trace_real_integrals (μ ν:Measure X)(f g k:X→ℝ)
    {a b:ℝ}(ha:0≤a)(hb:0≤b)
    (hf:Integrable f μ)(hg:Integrable g ν)(hk:Integrable k ν)
    (hf0:∀x,0≤f x)(hg0:∀x,0≤g x)(hk0:∀x,0≤k x)
    (h:(∫⁻ x,ENNReal.ofReal (f x)∂μ)≤ENNReal.ofReal a*(∫⁻ x,ENNReal.ofReal (g x)∂ν)+
      ENNReal.ofReal b*(∫⁻ x,ENNReal.ofReal (k x)∂ν)):
    (∫x,f x∂μ)≤a*(∫x,g x∂ν)+b*(∫x,k x∂ν):=by
  have hgI:0≤∫x,g x∂ν:=integral_nonneg hg0
  have hkI:0≤∫x,k x∂ν:=integral_nonneg hk0
  rw [←ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ←ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0),
    ←ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ hk0),
    ←ENNReal.ofReal_mul ha,←ENNReal.ofReal_mul hb,
    ←ENNReal.ofReal_add (mul_nonneg ha hgI) (mul_nonneg hb hkI)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ha hgI) (mul_nonneg hb hkI))).mp h

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularScale_trace_smooth_scalar_integrable {U:Set V}(hU:MeasurableSet U)(hUS:U⊆unitSphere n)
    (μ:Measure V)[IsFiniteMeasure μ]{Z:V→ℝ}(hZ:Continuous Z):
    IntegrableOn (fun q=>‖Z q‖^2) U μ :=
  (hZ.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact (isCompact_unitSphere n) hU hUS (measure_ne_top _ _)

theorem angularScale_trace_value_integrable {U:Set V}(hU:MeasurableSet U)(hUS:U⊆unitSphere n)
    (μ:Measure V)[IsFiniteMeasure μ]{Y:V→V}(hY:ContDiff ℝ ∞ Y):
    IntegrableOn (fun q=>‖radialTangentField Y q‖^2) U μ:=by
  have h:(Continuous (fun q=>‖traceRadialExtension Y q‖^2)):=(contDiff_traceRadialExtension hY).continuous.norm.pow 2
  have hI:=h.continuousOn.integrableOn_of_subset_isCompact (μ:=μ)
    (isCompact_unitSphere n) hU hUS (measure_ne_top _ _)
  apply hI.congr
  filter_upwards [ae_restrict_mem hU] with q hq
  rw [(traceRadialExtension_eventuallyEq Y (hUS hq)).self_of_nhds]

theorem angularScale_trace_volume_integrable {Y:V→V}(hY:ContDiff ℝ ∞ Y):
    Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n)∧
      Integrable (covariantEnergy Y) (sphereVolume n) :=by
  have hV:Integrable (fun q=>‖traceRadialExtension Y q‖^2) (sphereVolume n):=
    integrable_sphereVolume_of_continuous ((contDiff_traceRadialExtension hY).continuous.norm.pow 2)
  have hS:∀ᵐ q∂sphereVolume n,‖q‖=1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  have hV':Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n):=by
    apply hV.congr
    filter_upwards [hS] with q hq
    rw [(traceRadialExtension_eventuallyEq Y hq).self_of_nhds]
  have hJ:Integrable (fun q=>‖oneFormJetRep Y q‖^2) (sphereVolume n):=
    (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hY).aestronglyMeasurable).mp (memLp_oneFormJetRep hY)
  refine ⟨hV',?_⟩
  apply (hJ.sub hV').congr
  apply ae_of_all
  intro q
  change ‖oneFormJetRep Y q‖^2-‖radialTangentField Y q‖^2=covariantEnergy Y q
  rw [oneFormJetRep_norm_sq]
  ring

/-- Literal scalar trace-scale in the ordinary real integral
notation of the paper, not just its nonnegative extension. -/
theorem angularScale_trace_global_scalar_real (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→(∀x∈U,closedBall x (3*h)⊆O)→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Z:LocalAmbient n→ℝ},ContDiff ℝ 1 Z→
    (∫ q in U,‖Z q‖^2∂μ)≤
      (C*κ/h)*(∫ q in O,‖Z q‖^2∂sphereVolume n)+
      (C*κ*h)*(∫ q in O,‖sphereVolumeGradient Z q‖^2∂sphereVolume n):=by
  obtain ⟨C,hC,hTr⟩:=angularScale_trace_global_scalar n
  refine ⟨C,hC,?_⟩
  intro U O hU hO hUS μ _ h κ hh hhS hκ hSub hGrowth Z hZ
  have hI0:=angularScale_trace_smooth_scalar_integrable hU hUS μ hZ.continuous
  have hI1:Integrable (fun q=>‖Z q‖^2) (sphereVolume n):=integrable_sphereVolume_of_continuous (hZ.continuous.norm.pow 2)
  have hI2:Integrable (fun q=>‖sphereVolumeGradient Z q‖^2) (sphereVolume n):=
    integrable_sphereVolume_of_continuous ((continuous_sphereVolumeGradient Z hZ).norm.pow 2)
  exact angularScale_trace_real_integrals (μ.restrict U) ((sphereVolume n).restrict O) _ _ _
    (by positivity) (by positivity) hI0 hI1.integrableOn hI2.integrableOn
    (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) (fun _=>sq_nonneg _)
    (hTr hU hO hUS μ hh hhS hκ hSub hGrowth hZ)

/-- Exact original covariant vector real integral trace-scale,
with smooth physical tangent representation and only actual sphere
volume in the prescribed local enlargement. -/
theorem angularScale_trace_global_covariant_real (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→(∀x∈U,closedBall x (3*h)⊆O)→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Y:LocalAmbient n→LocalAmbient n},ContDiff ℝ ∞ Y→
    (∫ q in U,‖radialTangentField Y q‖^2∂μ)≤
      (C*κ/h)*(∫ q in O,‖radialTangentField Y q‖^2∂sphereVolume n)+
      (C*κ*h)*(∫ q in O,covariantEnergy Y q∂sphereVolume n):=by
  obtain ⟨C,hC,hTr⟩:=angularScale_trace_global_covariant n
  refine ⟨C,hC,?_⟩
  intro U O hU hO hUS μ _ h κ hh hhS hκ hSub hGrowth Y hY
  have hI0:=angularScale_trace_value_integrable hU hUS μ hY
  obtain ⟨hI1,hI2⟩:=angularScale_trace_volume_integrable hY
  exact angularScale_trace_real_integrals (μ.restrict U) ((sphereVolume n).restrict O) _ _ _
    (by positivity) (by positivity) hI0 hI1.integrableOn hI2.integrableOn
    (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) (fun _=>tensorNormSquared_nonneg _)
    (hTr hU hO hUS μ hh hhS hκ hSub hGrowth hY)

end YauGap.Rotation
