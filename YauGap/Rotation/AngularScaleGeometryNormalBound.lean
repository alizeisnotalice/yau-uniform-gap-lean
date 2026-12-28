module
public import YauGap.Rotation.AngularScaleGeometryNormalPhysical

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

/-- The full weighted on-surface differentiated normal contribution
in the normalized compact Green potential. The only scale input is
the true angular energy supremum; the derivative edge bound is the
actual radial Haar Green one. -/
theorem angularScale_normal_bound (n:ℕ)(hn:2≤n):
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ {t κ weight C:ℝ},0<t→t<δ→t≤Real.pi/2→0≤κ→0<weight→0≤C→
    (∀s,0<s→s≤t→MeasurableSet (shortRotationBall (LocalAmbient n) s))→
    ∀ (k:ℝ→ℝ),
    IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)→
    (∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)→
    (∀y s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A (ball y s)≤ENNReal.ofReal (κ*s^n))→
    ∀ B:ℝ≥0∞,(∀s,0<s→s≤t→ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) A
      (physicalSurfaceNormal M c))≤B)→
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A
    (∫⁻ y,(ENNReal.ofReal ‖angularScaleNormalIntegral M c weight t k η y‖)^2∂η)≤
      ENNReal.ofReal (D*C^2*κ*t)*B :=by
  obtain ⟨δ,D,hδ,hD,hP⟩:=angularScale_projection_bound n hn
  refine ⟨δ,D,hδ,hD,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A hA hAb t κ weight C ht htδ htπ hκ hwgt hC hBall k hI hDer hGrowth B hB
  let m:=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  let η:=angularScaleWeightedMeasure m A
  have hLe:η≤m:=angularScaleWeightedMeasure_le m A (fun x=>(hAb x).2)
  haveI:IsFiniteMeasure η:=isFiniteMeasure_of_le _ hLe
  have hSupp:∀ᵐ y:RoundSphere n∂η,(y:LocalAmbient n)∈M:=ae_mono hLe (sphericalSurfaceMeasure_ae hM)
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hT:=physicalSurfaceNormal_tangent_ae hM hc
  have hP':=hP a w hw haw (μ:=μ) (ν:=ν) m A (physicalSurfaceNormal M c) hA hNm hAb hNu hT
    ht htδ hκ hBall hGrowth B hB
  dsimp only
  refine (angularScale_normalIntegral_sq hM hc hwgt ht htπ hC hI hDer η hSupp).trans ?_
  refine (mul_le_mul_right hP' _).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  congr 2 <;> ring

end YauGap.Rotation
