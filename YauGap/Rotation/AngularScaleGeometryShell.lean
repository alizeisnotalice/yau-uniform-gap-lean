module
public import YauGap.Rotation.AngularScaleGeometryWeighted
public import YauGap.Rotation.AngularScaleGeometryShellScalar
public import YauGap.Rotation.ProjectedGradientRegularBallBudget

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge
set_option maxHeartbeats 4000000

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def angularScaleGeoKernel (n:ℕ) (r:ℝ) (y x:RoundSphere n):ℝ≥0∞ :=
  rootWedgeMetricTruncated n r (sphericalRotationDistance y x) (0:ℝ)

def angularScaleGeoAnnulus (n:ℕ) (r:ℝ) (y x:RoundSphere n):ℝ≥0∞ :=
  rootWedgeMetricAnnulus n r (sphericalRotationDistance y x) (0:ℝ)

theorem angularScaleGeoAnnulus_measurable (n:ℕ) (r:ℝ):
    Measurable (Function.uncurry (angularScaleGeoAnnulus n r)):=by
  have hD:Continuous (fun p:RoundSphere n×RoundSphere n=>sphericalRotationDistance p.1 p.2):=
    Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
  exact (root_wedge_metric_annulus_measurable (X:=ℝ) n r).comp (hD.measurable.prodMk measurable_const)

theorem angularScaleGeoAnnulus_eq (n:ℕ) (r:ℝ) (y x:RoundSphere n):
    angularScaleGeoAnnulus n r y x=
      if r/2≤sphericalRotationDistance y x ∧ sphericalRotationDistance y x<r then
        ENNReal.ofReal (1/(sphericalRotationDistance y x)^n) else 0 := by
  unfold angularScaleGeoAnnulus rootWedgeMetricAnnulus
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤sphericalRotationDistance y x from Real.arccos_nonneg _)]

theorem angularScaleGeoKernel_eq (n:ℕ) (r:ℝ) (y x:RoundSphere n):
    angularScaleGeoKernel n r y x=
      if 0<sphericalRotationDistance y x ∧ sphericalRotationDistance y x<r then
        ENNReal.ofReal (1/(sphericalRotationDistance y x)^n) else 0 := by
  unfold angularScaleGeoKernel rootWedgeMetricTruncated
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤sphericalRotationDistance y x from Real.arccos_nonneg _)]

theorem angularScaleGeoAnnulus_chord_dom (n:ℕ) {r:ℝ} (hr:0<r) (y x:RoundSphere n):
    angularScaleGeoAnnulus n r y x≤(ball y r).indicator (fun _=>ENNReal.ofReal ((2:ℝ)^n/r^n)) x:=by
  have hK:=root_wedge_metric_annulus_size (X:=ℝ) n hr (sphericalRotationDistance y x) 0
  by_cases hx:x∈ball y r
  · rw [indicator_of_mem hx]
    exact hK
  · rw [indicator_of_notMem hx]
    have hFar:¬sphericalRotationDistance y x<r:=by
      intro hl
      exact hx (mem_ball.mpr (by
        have hD:=projectedRegular_chord_le_rotationDistance y x
        rw [dist_comm] at hD
        exact hD.trans_lt hl))
    simp [angularScaleGeoAnnulus_eq,hFar]

/-- Actual geodesic annular Schur for an arbitrary nonnegative edge
weight, bounded by one, and a genuine angular square. Both input and
output measures are the actual A-weighted area in its application. -/
theorem angularScale_shell_weighted_sq (η:Measure S)[SFinite η]
    {h κ:ℝ} (hh:0<h) (hκ:0≤κ) (hRow:∀y,η (ball y h)≤ENNReal.ofReal (κ*h^n))
    (W Θ:S→S→ℝ≥0∞) (hW:Measurable (Function.uncurry W)) (hΘ:Measurable (Function.uncurry Θ))
    (hW1:∀y x,W y x≤1):
    (∫⁻ y,(∫⁻ x,angularScaleGeoAnnulus n h y x*W y x*(Θ y x)^(1/2:ℝ)∂η)^2∂η)≤
      ENNReal.ofReal (((2:ℝ)^n)^2*κ/h^n)*
        (∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<h}).indicator
          (fun x=>W y x*Θ y x) x∂η∂η) := by
  let K:=angularScaleGeoAnnulus n h
  let D:=ENNReal.ofReal ((2:ℝ)^n/h^n)
  let B:=ENNReal.ofReal ((2:ℝ)^n*κ)
  have hK:=angularScaleGeoAnnulus_measurable n h
  have hRowK(y:S):(∫⁻ x,K y x*W y x∂η)≤B:=by
    calc
      _≤∫⁻ x,K y x∂η:=lintegral_mono (fun x=>mul_le_of_le_one_right' (hW1 y x))
      _≤∫⁻ x,(ball y h).indicator (fun _=>D) x∂η:=lintegral_mono (angularScaleGeoAnnulus_chord_dom n hh y)
      _=D*η (ball y h):=lintegral_indicator_const measurableSet_ball _
      _≤D*ENNReal.ofReal (κ*h^n):=mul_le_mul_right (hRow y) _
      _=B:=by dsimp [B,D];rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hh.ne']
  let E (y x:S):=({z:S|sphericalRotationDistance y z<h}).indicator (fun x=>W y x*Θ y x) x
  have hDom(y x:S): K y x*W y x*Θ y x≤D*E y x:=by
    dsimp only [E]
    by_cases hx:x∈{z:S|sphericalRotationDistance y z<h}
    · rw [indicator_of_mem hx, mul_assoc]
      exact mul_le_mul_left (root_wedge_metric_annulus_size (X:=ℝ) n hh _ _) _
    · rw [indicator_of_notMem hx]
      have hl:¬sphericalRotationDistance y x<h:=hx
      simp [K,angularScaleGeoAnnulus_eq,hl]
  have hD:Continuous (fun p:S×S=>sphericalRotationDistance p.1 p.2):=
    Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
  have hJoint:Measurable (fun p:S×S=>({x:S|sphericalRotationDistance p.1 x<h}).indicator
      (fun x=>W p.1 x*Θ p.1 x) p.2):=by
    change Measurable (fun p:S×S=>({p:S×S|sphericalRotationDistance p.1 p.2<h}).indicator
      (fun p=>W p.1 p.2*Θ p.1 p.2) p)
    exact (hW.mul hΘ).indicator (measurableSet_lt hD.measurable measurable_const)
  have hE:Measurable (uncurry E):=hJoint
  refine (angularScale_shell_scalar_double η K W Θ E hK hW hΘ hE B D hRowK hDom).trans_eq ?_
  dsimp [B,D,E]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end YauGap.Rotation
