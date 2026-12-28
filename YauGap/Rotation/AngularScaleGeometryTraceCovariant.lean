module
public import YauGap.Rotation.AngularScaleGeometryTraceVector

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators Classical
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

/-- Exact original trace-scale receiver, with the actual spherical
covariant derivative energy (not the ambient differential) and
localized volume terms. The h-weighted lower-order jet term has been
absorbed into the h⁻¹ field value budget. -/
theorem angularScale_trace_global_covariant (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→(∀x∈U,closedBall x (3*h)⊆O)→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Y:LocalAmbient n→LocalAmbient n},ContDiff ℝ ∞ Y→
    (∫⁻ q in U,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂μ)≤
      ENNReal.ofReal (C*κ/h)*(∫⁻ q in O,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n)+
      ENNReal.ofReal (C*κ*h)*(∫⁻ q in O,ENNReal.ofReal (covariantEnergy Y q)∂sphereVolume n):=by
  obtain ⟨C,hC,hTr⟩:=angularScale_trace_global_tangent n
  refine ⟨2*C,by positivity,?_⟩
  intro U O hU hO hUS μ _ h κ hh hhSmall hκ hSub hGrowth Y hY
  let ν:Measure (LocalAmbient n):=(sphereVolume n).restrict O
  let f(q:LocalAmbient n):=ENNReal.ofReal (‖radialTangentField Y q‖^2)
  let g(q:LocalAmbient n):=ENNReal.ofReal (covariantEnergy Y q)
  have hS:∀ᵐ q∂ν,‖q‖=1:=by
    apply ae_restrict_of_ae
    rw [sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  have hf:AEMeasurable f ν:=by
    let f₀(q:LocalAmbient n):=ENNReal.ofReal (‖traceRadialExtension Y q‖^2)
    have hf₀:Measurable f₀:=(contDiff_traceRadialExtension hY).continuous.norm.pow 2 |>.measurable.ennreal_ofReal
    apply hf₀.aemeasurable.congr
    filter_upwards [hS] with q hq
    change ENNReal.ofReal (‖traceRadialExtension Y q‖^2)=ENNReal.ofReal (‖radialTangentField Y q‖^2)
    rw [(traceRadialExtension_eventuallyEq Y hq).self_of_nhds]
  have hg0(q:LocalAmbient n):0≤covariantEnergy Y q:=tensorNormSquared_nonneg _
  have hJ:(∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂ν)=(∫⁻ q,f q∂ν)+(∫⁻ q,g q∂ν):=by
    simp_rw [oneFormJetRep_norm_sq,ENNReal.ofReal_add (sq_nonneg _) (hg0 _)]
    exact lintegral_add_left' hf _
  refine (hTr hU hO hUS μ hh hhSmall hκ hSub hGrowth hY).trans ?_
  change ENNReal.ofReal (C*κ/h)*(∫⁻ q,f q∂ν)+ENNReal.ofReal (C*κ*h)*(∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂ν)≤
    ENNReal.ofReal (2*C*κ/h)*(∫⁻ q,f q∂ν)+ENNReal.ofReal (2*C*κ*h)*(∫⁻ q,g q∂ν)
  rw [hJ,mul_add,←add_assoc,←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have h0:0≤C*κ:=mul_nonneg hC.le hκ
    apply (le_div_iff₀ hh).mpr
    have hSq:h^2≤1:=by
      have hh1:h≤1:=by linarith
      exact (pow_le_pow_left₀ hh.le hh1 2).trans_eq (one_pow _)
    field_simp [hh.ne']
    nlinarith [mul_le_mul_of_nonneg_left hSq h0]
  · apply mul_le_mul_left
    exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤C*κ*h by positivity])

end YauGap.Rotation
