module
public import YauGap.Rotation.AngularScaleGeometryFixedSurface

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge

/-- The literal local real supremum over all positive radii bounded by
b r. In particular this is not a supremum over a selected finite net. -/
def angularScaleLocalSup (F:ℝ→ℝ)(d:ℝ):ℝ:=sSup (F '' Ioc 0 d)

theorem angularScaleLocalSup_spec (F:ℝ→ℝ){d B:ℝ}(hd:0<d)
    (hF:∀t,0<t→t≤d→0≤F t∧F t≤B):
    0≤angularScaleLocalSup F d∧angularScaleLocalSup F d≤B∧
      ∀t,0<t→t≤d→F t≤angularScaleLocalSup F d :=by
  let T:=F '' Ioc 0 d
  have hne:T.Nonempty:=⟨F d,⟨d,⟨hd,le_rfl⟩,rfl⟩⟩
  have hbd:BddAbove T:=⟨B,by rintro _ ⟨t,ht,rfl⟩;exact (hF t ht.1 ht.2).2⟩
  have hU:∀t,0<t→t≤d→F t≤angularScaleLocalSup F d:=by
    intro t ht hd'
    exact le_csSup hbd ⟨t,⟨ht,hd'⟩,rfl⟩
  exact ⟨(hF d hd le_rfl).1.trans (hU d hd le_rfl),
    csSup_le hne (by rintro _ ⟨t,ht,rfl⟩;exact (hF t ht.1 ht.2).2),hU⟩

theorem angularScaleLocalSup_le (F:ℝ→ℝ){d B:ℝ}(hd:0<d)
    (hF:∀t,0<t→t≤d→F t≤B):angularScaleLocalSup F d≤B:=by
  unfold angularScaleLocalSup
  exact csSup_le ⟨F d,⟨d,⟨hd,le_rfl⟩,rfl⟩⟩ (by rintro _ ⟨t,ht,rfl⟩;exact hF t ht.1 ht.2)

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem angularScaleSharpIntegral_nonneg (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    0≤angularScaleSharpIntegral μ ν w t η A N :=by
  rw [angularScaleSharpIntegral_pair μ ν w t hB η A N hA hN hAb hNu]
  exact integral_nonneg (fun p=>mul_nonneg (mul_nonneg (hAb p.1).1 (hAb p.2).1)
    (jointAngularReceiver_bounds (μ:=μ) (ν:=ν) w hB p.1 p.2 (hNu p.2) (hNu p.1)).1)

/-- Finiteness and domination of the actual angular supremum at each
fixed smooth surface and every local cutoff. The bound is allowed to
depend on this actual surface, as required by the absorption argument. -/
theorem angularScale_actualSup_spec (n:ℕ)(hn:2≤n):
    ∃ δ:ℝ,0<δ∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c),
    ∃ B:ℝ,0≤B∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ {d:ℝ},0<d→d<δ→(∀t,0<t→t≤d→MeasurableSet (shortRotationBall (LocalAmbient n) t))→
    let F:=fun t=>angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)
    0≤angularScaleLocalSup F d∧angularScaleLocalSup F d≤B∧∀t,0<t→t≤d→F t≤angularScaleLocalSup F d:=by
  obtain ⟨δ,hδ,hB⟩:=angularScale_fixed_surface_finite n hn
  refine ⟨δ,hδ,?_⟩
  intro M hM c hc
  obtain ⟨B,hBn,hE⟩:=hB hM hc
  refine ⟨B,hBn,?_⟩
  intro a w hw haw μ _ _ ν _ _ A hA hAb d hd hdδ hBall
  let m:=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  dsimp only
  apply angularScaleLocalSup_spec _ hd
  intro t ht htd
  have h0:=angularScaleSharpIntegral_nonneg μ ν w t (hBall t ht htd) m A _ hA hNm hAb hNu
  have hU:=hE a w hw haw (μ:=μ) (ν:=ν) A hA hAb ht (htd.trans_lt hdδ) (hBall t ht htd)
  exact ⟨h0,(ENNReal.ofReal_le_ofReal_iff hBn).mp hU⟩

end YauGap.Rotation
