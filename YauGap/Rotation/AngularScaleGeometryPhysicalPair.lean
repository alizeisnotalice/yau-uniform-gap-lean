module
public import YauGap.Rotation.AngularScaleGeometryPairs
public import YauGap.Rotation.ProjectedGradientRegularAngle
public import YauGap.Rotation.ProjectedGradientRegularAngularSchur
public import YauGap.Rotation.ExponentialPoissonChargeMass

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem angularScale_physical_angle_eq {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (y x:S) (hy:(y:V)∈M) (hx:(x:V)∈M):
    ENNReal.ofReal (projectedRegular_angle M c y x)^2=
      angularScaleSineSq (physicalSurfaceNormal M c) y x := by
  rw [←ENNReal.ofReal_pow (projectedRegular_angle_nonneg y.val x.val),projectedRegular_angle_sq hM hc hy hx]
  unfold angularScaleSineSq physicalSurfaceNormal
  rw [if_pos hy,if_pos hx]
  have hTY:⟪y.val,outwardSphereNormal M c y⟫_ℝ=0:=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hy).2.2.1
  have hTX:⟪x.val,outwardSphereNormal M c x⟫_ℝ=0:=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hx).2.2.1
  rw [←root_wedge_transport_inner y x hTY hTX,real_inner_comm]

theorem angularScale_physical_pair_chord_le_J {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (P:Set S)(hP:MeasurableSet P) (s:ℝ)(hs:0<s):
    let m:=(sphericalSurfaceMeasure M).restrict P
    projectedRegular_pairMass m m (fun y x=>ENNReal.ofReal (projectedRegular_angle M c y x)) s≤
      ENNReal.ofReal ((2*s)^n)*angularScaleJ_sq (sphericalSurfaceMeasure M) P (physicalSurfaceNormal M c) (2*s) :=by
  dsimp only
  let m:=(sphericalSurfaceMeasure M).restrict P
  let N:=physicalSurfaceNormal M c
  have hSupp:∀ᵐ y:S∂m,(y:V)∈M:=ae_restrict_of_ae (sphericalSurfaceMeasure_ae hM)
  unfold projectedRegular_pairMass angularScaleJ_sq
  change (∫⁻ y,∫⁻ x,(ball y s).indicator (fun x=>ENNReal.ofReal (projectedRegular_angle M c y x)^2) x∂m∂m)≤_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show (2*s)^n*(1/(2*s)^n)=1 by field_simp [hs.ne'],ENNReal.ofReal_one,one_mul]
  apply lintegral_mono_ae
  filter_upwards [hSupp] with y hy
  apply lintegral_mono_ae
  filter_upwards [hSupp] with x hx
  by_cases hxB:x∈ball y s
  · rw [indicator_of_mem hxB,angularScale_physical_angle_eq hM hc y x hy hx]
    have hd:sphericalRotationDistance y x<2*s:=
      (rotationDistance_le_two_chord y x).trans_lt (mul_lt_mul_of_pos_left (by rw [dist_comm];exact mem_ball.mp hxB) (by norm_num))
    have hdx:x∈{z:S|sphericalRotationDistance y z<2*s}:=hd
    rw [indicator_of_mem hdx]
  · rw [indicator_of_notMem hxB];exact zero_le

/-- Exact physical normal angle and chord pair needed by the regular
Hessian jump estimate, with the original sharp Haar angular quantity.
The loss in radius is the actual chord/geodesic comparison. -/
theorem angularScale_physical_pair_bound (n:ℕ)(hn:2≤n):
    ∃ δ C:ℝ,0<δ∧0<C∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
      (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:RoundSphere n→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→
    ∀ {s:ℝ},0<s→4*s<δ→MeasurableSet (shortRotationBall (LocalAmbient n) (4*s))→
    ∀ P:Set (RoundSphere n),MeasurableSet P→(∀x∈P,A x=1)→
      let m:=(sphericalSurfaceMeasure M).restrict P
      projectedRegular_pairMass m m (fun y x=>ENNReal.ofReal (projectedRegular_angle M c y x)) s≤
        ENNReal.ofReal (C*s^(n+1))*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w (4*s) (sphericalSurfaceMeasure M) A (physicalSurfaceNormal M c)) :=by
  obtain ⟨δ,C,hδ,hC,hJ⟩:=angularScale_J_bound n hn
  refine ⟨δ,C*(2:ℝ)^(n+1),hδ,by positivity,?_⟩
  intro M hM c hc a w hw haw μ _ _ ν _ _ A hA hAb s hs hsδ hBall P hP hUnit
  let η:=sphericalSurfaceMeasure M
  haveI:IsFiniteMeasure η:=sphericalSurfaceMeasure_finite hM
  let N:=physicalSurfaceNormal M c
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hTan:∀ᵐ y:(RoundSphere n)∂η,⟪y.val,N y⟫_ℝ=0:=physicalSurfaceNormal_tangent_ae hM hc
  have h2:2*(2*s)=4*s:=by ring
  have hh:=hJ a w hw haw (μ:=μ) (ν:=ν) η A N hA hNm hAb hNu hTan
    (by positivity : 0<2*s) (h2 ▸ hsδ) (h2 ▸ hBall) P hP hUnit
  dsimp only
  refine (angularScale_physical_pair_chord_le_J hM hc P hP s hs).trans ?_
  rw [h2] at hh
  refine (mul_le_mul_right hh _).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  congr 1
  rw [mul_pow,pow_succ (2:ℝ),pow_succ s]
  ring

end YauGap.Rotation
