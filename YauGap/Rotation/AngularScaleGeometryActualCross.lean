module
public import YauGap.Rotation.AngularScaleGeometryYoung
public import YauGap.Rotation.AngularScaleGeometryNormalDualBound
public import YauGap.Rotation.AngularScaleGeometryNormalDualPhysical

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

theorem angularScale_real_cross_of_ennreal {X C κ t B E:ℝ}
    (hC:0≤C)(hκ:0≤κ)(ht:0≤t)(hB:0≤B)(hE:0≤E)
    (h:(ENNReal.ofReal |X|)^2≤ENNReal.ofReal (C*κ*t)*ENNReal.ofReal B*ENNReal.ofReal E):
    X^2≤C*κ*t*B*E:=by
  rw [←ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Direct real-valued receiver using the very same local sharp-Haar
supremum, rather than an auxiliary nonnegative model. This is the
square hypothesis of the verified simultaneous absorption. -/
theorem angularScale_actualCross_real (n:ℕ)(hn:2≤n):
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A e:RoundSphere n→ℝ),Measurable A→Measurable e→(∀x,0≤A x∧A x≤1)→(∀x,0≤e x)→
    ∀ (F:RoundSphere n→LocalAmbient n),
    (∀ᵐ y∂sphericalSurfaceMeasure M,‖F y‖≤Real.sqrt (A y)*e y)→
    ∀ {t κ weight C d E:ℝ},0<t→t≤d→d<δ→t≤Real.pi/2→0≤κ→0<weight→0≤C→0≤E→
    (∀s,0<s→s≤d→MeasurableSet (shortRotationBall (LocalAmbient n) s))→
    ∀ (k:ℝ→ℝ),
    IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)→
    (∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)→
    (∀y s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A (ball y s)≤ENNReal.ofReal (κ*s^n))→
    (∫⁻ y,ENNReal.ofReal (e y)^2∂sphericalSurfaceMeasure M)≤ENNReal.ofReal E→
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) A
    let J:=fun s=>angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)
    (∫ y,⟪F y,angularScaleNormalIntegral M c weight t k η y⟫_ℝ∂sphericalSurfaceMeasure M)^2≤
      (D*C^2)*κ*t*angularScaleLocalSup J d*E:=by
  obtain ⟨δ₁,D,hδ₁,hD,hDual⟩:=angularScale_normal_dual_bound n hn
  obtain ⟨δ₂,hδ₂,hSup⟩:=angularScale_actualSup_spec n hn
  refine ⟨min δ₁ δ₂,D,lt_min hδ₁ hδ₂,hD,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A e hA he hAb he0 F hF t κ weight C d E ht htd hdδ htπ hκ hwgt hC hE hBall k hI hDer hGrowth hEn
  obtain ⟨B,hB,hSup'⟩:=hSup hM hc
  have hS:=hSup' a w hw haw (μ:=μ) (ν:=ν) A hA hAb (ht.trans_le htd)
    (hdδ.trans_le (min_le_right _ _)) hBall
  let J:=fun s=>angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)
  let S:=angularScaleLocalSup J d
  have hS0:0≤S:=hS.1
  have hUpper (s:ℝ)(hs:0<s)(hst:s≤t):ENNReal.ofReal (J s)≤ENNReal.ofReal S:=
    ENNReal.ofReal_le_ofReal (hS.2.2 s hs (hst.trans htd))
  have hD':=hDual hM hc a w hw haw (μ:=μ) (ν:=ν) A e hA he hAb he0 F hF ht
    ((htd.trans_lt hdδ).trans_le (min_le_left _ _)) htπ hκ hwgt hC
    (fun s hs hst=>hBall s hs (hst.trans htd)) k hI hDer hGrowth (ENNReal.ofReal S) hUpper
  dsimp only
  apply angularScale_real_cross_of_ennreal (show 0≤D*C^2 by positivity) hκ ht.le hS0 hE
  exact hD'.trans (mul_le_mul_right hEn _)

end YauGap.Rotation
