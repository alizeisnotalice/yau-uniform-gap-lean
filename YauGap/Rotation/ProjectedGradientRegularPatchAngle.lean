module
public import YauGap.Rotation.ProjectedGradientRegularPatchPairSum
public import YauGap.Rotation.ExponentialCompactActualBundle

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function Finset
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "Sph" => RoundSphere n

theorem projectedRegular_borel_pair_eq {M U:Set V}(hM:Hypersurface M){c:Round n→Bool}(s:ℝ):
    projectedRegular_pairMass ((surfaceMeasure M).restrict U) ((surfaceMeasure M).restrict U)
      (projectedRegularBorelAngle M c) s=
    projectedRegular_pairMass ((surfaceMeasure M).restrict U) ((surfaceMeasure M).restrict U)
      (fun y z=>ENNReal.ofReal (projectedRegular_angle M c y z)) s:=by
  unfold projectedRegular_pairMass
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)] with y hy
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)] with z hz
  by_cases h:z∈ball y s
  · rw [indicator_of_mem h,indicator_of_mem h,projectedRegular_borelAngle_eq hy hz]
  · rw [indicator_of_notMem h,indicator_of_notMem h]

theorem projectedRegular_borel_normalpair_bound (n:ℕ)(hn:2≤n):
    ∃δ C:ℝ,0<δ∧0<C∧∀{M U:Set (LocalAmbient n)}(hM:Hypersurface M){c:Round n→Bool}
      (hc:GlobalSides (wall M) c)(hU:MeasurableSet U)
      (a:RoundSphere n)(w:LocalAmbient n),‖w‖=1→⟪a.val,w⟫_ℝ=0→
      ∀{μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
        {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
        (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
        (∀x:RoundSphere n,x.val∈U→A x=1)→
    ∀{d B s:ℝ},0<d→0≤B→0<s→4*s<δ→MeasurableSet (shortRotationBall (LocalAmbient n) (4*s))→
    (ENNReal.ofReal d*roundVolume n univ)^2*ENNReal.ofReal (angularScaleSharpIntegral μ ν w (4*s)
      (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c))≤ENNReal.ofReal B→
      projectedRegular_normalPair ((surfaceMeasure M).restrict U) ((surfaceMeasure M).restrict U) n
        (projectedRegularBorelAngle M c) s≤ENNReal.ofReal (C*B/d^2):=by
  obtain ⟨δ,C,hδ,hC,hEst⟩:=angularScale_ambient_pair_bound n hn
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  refine ⟨δ,C/W^2,hδ,by positivity,?_⟩
  intro M U hM c hc hU a w hw haw μ _ _ ν _ _ A hAm hAb hAu d B s hd hB hs hsδ hBall hSharp
  let η:Measure (LocalAmbient n):=(surfaceMeasure M).restrict U
  let F:=angularScaleSharpIntegral μ ν w (4*s) (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)
  have hEst':projectedRegular_pairMass η η (projectedRegularBorelAngle M c) s≤ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal F:=by
    rw [projectedRegular_borel_pair_eq hM]
    exact hEst hM hc a w hw haw (μ:=μ) (ν:=ν) A hAm hAb U hU hAu η η le_rfl le_rfl hs hsδ hBall
  have hv:ENNReal.ofReal d*roundVolume n univ=ENNReal.ofReal (d*W):=by
    have h:ENNReal.ofReal W=roundVolume n univ:=ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [ENNReal.ofReal_mul hd.le,h]
  have hsW:0<d*W:=mul_pos hd hW
  rw [hv,←ENNReal.ofReal_pow hsW.le] at hSharp
  have hB':ENNReal.ofReal F≤ENNReal.ofReal (B/(d*W)^2):=by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hsW)).ne' ENNReal.ofReal_ne_top).mp
    refine hSharp.trans_eq ?_
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hsW.ne']
  unfold projectedRegular_normalPair
  calc
    _≤ENNReal.ofReal (1/s^(n+1))*(ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal F):=mul_le_mul_right hEst' _
    _=ENNReal.ofReal C*ENNReal.ofReal F:=by rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)];congr 2;field_simp [hs.ne']
    _≤ENNReal.ofReal C*ENNReal.ofReal (B/(d*W)^2):=mul_le_mul_right hB' _
    _=_:=by rw [←ENNReal.ofReal_mul hC.le];congr 1;field_simp [hd.ne',hW.ne'] <;> ring

end YauGap.Rotation
