module
public import YauGap.Rotation.AngularScaleGeometryPairs
public import YauGap.Rotation.RootWedgeSchur

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {X:Type*} [MeasurableSpace X]

def angularScaleWeightedMeasure (η:Measure X) (A:X→ℝ):Measure X :=
  η.withDensity (fun x=>ENNReal.ofReal (A x))

theorem angularScaleWeightedMeasure_le (η:Measure X) (A:X→ℝ) (hA:∀x,A x≤1) :
    angularScaleWeightedMeasure η A≤η := by
  unfold angularScaleWeightedMeasure
  calc
    _≤η.withDensity (fun _=>1):=withDensity_mono (ae_of_all _ fun x=>by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hA x))
    _=η:=by simp

/-- Actual weighted source and receiver measure identity. This is
the exact product A(y)A(x), not a replacement by the unweighted
area or by a single cutoff. -/
theorem angularScaleWeighted_pair (η:Measure X)[SFinite η] (A:X→ℝ) (hA:Measurable A)
    (hA0:∀x,0≤A x) (F:X→X→ℝ≥0∞) (hF:Measurable (Function.uncurry F)) :
    (∫⁻ y,∫⁻ x,F y x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A)=
      ∫⁻ y,∫⁻ x,ENNReal.ofReal (A y*A x)*F y x∂η∂η := by
  let a:=fun x=>ENNReal.ofReal (A x)
  have ha:Measurable a:=hA.ennreal_ofReal
  have hInner(y:X):(∫⁻ x,F y x∂angularScaleWeightedMeasure η A)=∫⁻ x,a x*F y x∂η:=by
    unfold angularScaleWeightedMeasure
    have hFy:Measurable (F y):=hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_withDensity_eq_lintegral_mul _ ha hFy
  simp_rw [hInner]
  have hm:Measurable (fun y=>∫⁻ x,a x*F y x∂η):=((ha.comp measurable_snd).mul hF).lintegral_prod_right'
  unfold angularScaleWeightedMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ ha hm]
  apply lintegral_congr
  intro y
  have hmY:Measurable (fun x=>a x*F y x):=ha.mul (hF.comp (measurable_const.prodMk measurable_id))
  change a y*(∫⁻ x,a x*F y x∂η)=_
  rw [←lintegral_const_mul _ hmY]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul (hA0 y)]
  dsimp [a]
  ring

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem angularScale_edgePair_weighted (η:Measure S)[SFinite η] (A:S→ℝ) (N:S→V)
    (hA:Measurable A) (hN:Measurable N) (hA0:∀x,0≤A x) (t:ℝ):
    angularScaleEdgePair η A N t=
      ∫⁻ y,∫⁻ x,ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
        angularScaleSineSq N y x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A := by
  have hF:Measurable (fun p:S×S=>ENNReal.ofReal (edgeWeight n (sphericalRotationDistance p.1 p.2/t))*
      angularScaleSineSq N p.1 p.2):=(angularScaleEdge_measurable n t).mul (angularScaleSineSq_measurable N hN)
  let F (y x:S):=ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*angularScaleSineSq N y x
  change _=(∫⁻ y,∫⁻ x,F y x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A)
  rw [angularScaleWeighted_pair η A hA hA0 F (show Measurable (uncurry F) from hF)]
  dsimp only [F]
  unfold angularScaleEdgePair angularScaleWeight
  simp only [mul_assoc]

theorem angularScale_geoPair_weighted (η:Measure S)[SFinite η] (A:S→ℝ) (N:S→V)
    (hA:Measurable A) (hN:Measurable N) (hA0:∀x,0≤A x) (s:ℝ):
    angularScaleGeoPair η A N s=
      ∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
        (fun x=>angularScaleSineSq N y x) x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A := by
  let F:=fun (y x:S)=>({z:S|sphericalRotationDistance y z<s}).indicator
        (fun z=>angularScaleSineSq N y z) x
  have hD:Continuous (fun p:S×S=>sphericalRotationDistance p.1 p.2):=
    Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
  have hF:Measurable (Function.uncurry F):=(angularScaleSineSq_measurable N hN).indicator
    (measurableSet_lt hD.measurable measurable_const)
  change _=(∫⁻ y,∫⁻ x,F y x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A)
  rw [angularScaleWeighted_pair η A hA hA0 F hF]
  unfold angularScaleGeoPair angularScaleWeight
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  dsimp only [F]
  by_cases hx:x∈{z:S|sphericalRotationDistance y z<s}
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

end YauGap.Rotation
