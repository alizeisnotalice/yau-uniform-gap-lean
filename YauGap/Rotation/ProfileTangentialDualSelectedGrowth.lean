module
public import YauGap.Rotation.ProfileTangentialDualTraceSequence

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem profileWeighted_ball_physical {M:Set V}(hM:Hypersurface M)
    (A:V→ℝ)(hA:Measurable A){d κ t:ℝ}(hd:0<d)(hκ:0≤κ)
    (hGrowth:∀x s,0<s→s≤t→((ENNReal.ofReal d•surfaceMeasure M).withDensity (fun y=>ENNReal.ofReal (A y))) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ∀x:S,∀s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun y:S=>A y.val) (ball x s)≤
      ENNReal.ofReal ((κ/(d*(roundVolume n).real univ))*s^n):=by
  intro x s hs hst
  let W:=roundVolume n univ
  have hW:W≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<W.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hWfin:W≠⊤:=measure_ne_top _ _
  have hWpos:0<W.toReal:=roundVolume_mass_pos n
  have h:=angularScale_weighted_surface_lintegral hM A hA ((ball x.val s).indicator (fun _=>(1:ℝ≥0∞)))
  have he:(fun y:S=>(ball x.val s).indicator (fun _=>(1:ℝ≥0∞)) y.val)=(ball x s).indicator (fun _=>(1:ℝ≥0∞)):=by
    funext y
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy,indicator_of_mem (show y.val∈ball x.val s from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show y.val∉ball x.val s from hy)]
  have hLeft:(∫⁻ y:S,(ball x.val s).indicator (fun _=>(1:ℝ≥0∞)) y.val∂angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val))=
      ∫⁻ y:S,(ball x s).indicator (fun _=>(1:ℝ≥0∞)) y∂angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val):=lintegral_congr (fun y=>congrFun he y)
  rw [hLeft,lintegral_indicator measurableSet_ball,lintegral_indicator measurableSet_ball,lintegral_const,lintegral_const,one_mul,one_mul,
    Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,univ_inter] at h
  rw [h]
  have hG:=hGrowth x.val s hs hst
  rw [withDensity_smul_measure,Measure.smul_apply] at hG
  have hE:ENNReal.ofReal d*ENNReal.ofReal ((κ/d)*s^n)=ENNReal.ofReal (κ*s^n):=by
    rw [←ENNReal.ofReal_mul hd.le];congr 1;field_simp [hd.ne']
  rw [←hE] at hG
  have hh:((surfaceMeasure M).withDensity (fun y=>ENNReal.ofReal (A y))) (ball x.val s)≤ENNReal.ofReal ((κ/d)*s^n):=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp hG
  refine (mul_le_mul' le_rfl hh).trans_eq ?_
  change W⁻¹*ENNReal.ofReal ((κ/d)*s^n)=_
  rw [←ENNReal.ofReal_toReal hWfin,←ENNReal.ofReal_inv_of_pos hWpos]
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hWpos.le)]
  congr 1
  change W.toReal⁻¹*(κ/d*s^n)=κ/(d*W.toReal)*s^n
  field_simp [hd.ne',hWpos.ne'] <;> ring

end YauGap.Rotation
