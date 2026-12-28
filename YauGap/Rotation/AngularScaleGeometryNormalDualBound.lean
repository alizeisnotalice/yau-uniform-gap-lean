module
public import YauGap.Rotation.AngularScaleGeometryNormalDual

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

/-- Exact local cross term in the compact angular upper argument,
already compensated by the true sharp angular supremum. One uses the
literal bound |d_M A|≤sqrt(A)e as the test hypothesis. -/
theorem angularScale_normal_dual_bound (n:ℕ)(hn:2≤n):
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A e:RoundSphere n→ℝ),Measurable A→Measurable e→(∀x,0≤A x∧A x≤1)→(∀x,0≤e x)→
    ∀ (F:RoundSphere n→LocalAmbient n),
    (∀ᵐ y∂sphericalSurfaceMeasure M,‖F y‖≤Real.sqrt (A y)*e y)→
    ∀ {t κ weight C:ℝ},0<t→t<δ→t≤Real.pi/2→0≤κ→0<weight→0≤C→
    (∀s,0<s→s≤t→MeasurableSet (shortRotationBall (LocalAmbient n) s))→
    ∀ (k:ℝ→ℝ),
    IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)→
    (∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)→
    (∀y s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A (ball y s)≤ENNReal.ofReal (κ*s^n))→
    ∀ B:ℝ≥0∞,(∀s,0<s→s≤t→ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) A
      (physicalSurfaceNormal M c))≤B)→
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A
    (ENNReal.ofReal |∫ y,⟪F y,angularScaleNormalIntegral M c weight t k η y⟫_ℝ∂sphericalSurfaceMeasure M|)^2≤
      ENNReal.ofReal (D*C^2*κ*t)*B*(∫⁻ y,ENNReal.ofReal (e y)^2∂sphericalSurfaceMeasure M) :=by
  obtain ⟨δ,D,hδ,hD,hP⟩:=angularScale_projection_bound n hn
  refine ⟨δ,D,hδ,hD,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A e hA he hAb he0 F hF t κ weight C ht htδ htπ hκ hwgt hC hBall k hI hDer hGrowth B hB
  let m:=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hT:=physicalSurfaceNormal_tangent_ae hM hc
  have hP':=hP a w hw haw (μ:=μ) (ν:=ν) m A (physicalSurfaceNormal M c) hA hNm hAb hNu hT
    ht htδ hκ hBall hGrowth B hB
  dsimp only
  refine (angularScale_normal_dual_sq hM hc hwgt ht htπ hC hI hDer m (sphericalSurfaceMeasure_ae hM)
    A e hA he hAb he0 F hF).trans ?_
  refine (mul_le_mul_left (mul_le_mul_right hP' _) _).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  congr 2 <;> ring

end YauGap.Rotation
