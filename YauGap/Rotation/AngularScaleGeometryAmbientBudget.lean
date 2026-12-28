module
public import YauGap.Rotation.AngularScaleGeometryAmbientPair
public import YauGap.Rotation.ProjectedGradientRegularFinite

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Both actual ambient physical area factors, not just one, are restored
from the common sphere-volume normalized angular identity. -/
theorem angularScale_ambient_pair_eq {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    (Q:V→V→ℝ≥0∞)(s:ℝ):
    projectedRegular_pairMass ((surfaceMeasure M).restrict P) ((surfaceMeasure M).restrict P) Q s=
      (roundVolume n univ)^2*projectedRegular_pairMass
        ((sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P))
        ((sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P))
        (fun y x=>Q y.val x.val) s :=by
  rw [←root_wedge_source_map hM hP,angularScale_pairMass_map,angularScale_surface_restrict_scale hM hP]
  exact angularScale_pairMass_scale _ _ (measure_ne_top _ _) _ _

theorem angularScale_pairMass_mono {X:Type*}[MeasurableSpace X][PseudoMetricSpace X]
    {μ τ ρ:Measure X}(hμ:μ≤ρ)(hτ:τ≤ρ)(Q:X→X→ℝ≥0∞)(s:ℝ):
    projectedRegular_pairMass μ τ Q s≤projectedRegular_pairMass ρ ρ Q s:=by
  unfold projectedRegular_pairMass
  exact (lintegral_mono (fun x=>lintegral_mono' hμ le_rfl)).trans (lintegral_mono' hτ le_rfl)

/-- Same exact physical angle budget for the actual ambient surface
measure and every pair of dominated local cutoff measures. Constants
are now dimension-only, since roundVolume depends only on n. -/
theorem angularScale_ambient_pair_bound (n:ℕ)(hn:2≤n):
    ∃ δ C:ℝ,0<δ∧0<C∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
      (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ P:Set (LocalAmbient n),MeasurableSet P→(∀x:RoundSphere n,(x:LocalAmbient n)∈P→A x=1)→
    ∀ (m τ:Measure (LocalAmbient n)),m≤(surfaceMeasure M).restrict P→τ≤(surfaceMeasure M).restrict P→
    ∀ {s:ℝ},0<s→4*s<δ→MeasurableSet (shortRotationBall (LocalAmbient n) (4*s))→
      projectedRegular_pairMass m τ (fun y x=>ENNReal.ofReal (projectedRegular_angle M c y x)) s≤
        ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w (4*s) (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)) :=by
  obtain ⟨δ,C,hδ,hC,hEst⟩:=angularScale_physical_pair_bound n hn
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  have hW':ENNReal.ofReal W=roundVolume n univ:=by
    dsimp [W,Measure.real]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨δ,W^2*C,hδ,by positivity,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A hA hAb P hP hOn m τ hm hτ s hs hsδ hBall
  refine (angularScale_pairMass_mono hm hτ _ _).trans ?_
  rw [angularScale_ambient_pair_eq hM hP]
  have h:=hEst hM hc a w hw haw (μ:=μ) (ν:=ν) A hA hAb hs hsδ hBall
    (Subtype.val ⁻¹' P) (hP.preimage measurable_subtypeVal) hOn
  dsimp only at h
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [←hW',←ENNReal.ofReal_pow hW.le,←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  congr 2 <;> ring

end YauGap.Rotation
