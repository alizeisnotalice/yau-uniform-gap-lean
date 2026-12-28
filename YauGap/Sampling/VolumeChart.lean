module

public import YauGap.Sampling.VolumeRadial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- For a smooth Euclidean-chart function, integrate the segment formula
from one point over a centered ball and obtain the Riesz bound with the
correct codimension-one kernel. -/
theorem lintegral_centered_abs_deviation_le_riesz (ν : Measure E)
    [IsAddHaarMeasure ν] [SFinite ν] {R : ℝ} (hR : 0 < R)
    (hm : 0 < Module.finrank ℝ E) (z : E → ℝ) (hz : ContDiff ℝ 1 z) :
    (∫⁻ x in ball (0 : E) R, ENNReal.ofReal |z x - z 0| ∂ν) ≤
      ENNReal.ofReal (R ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        (∫⁻ v in ball (0 : E) R, ENNReal.ofReal ((‖v‖ ^ (Module.finrank ℝ E - 1))⁻¹) *
          ENNReal.ofReal ‖fderiv ℝ z v‖ ∂ν) := by
  let F (v : E) := ENNReal.ofReal ‖fderiv ℝ z v‖
  have hFc : Continuous (fun v => ‖fderiv ℝ z v‖) := (hz.continuous_fderiv (by norm_num)).norm
  have hF : Measurable F := hFc.measurable.ennreal_ofReal
  have hstep (v : E) :
      ENNReal.ofReal |z v - z 0| ≤
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖v‖ * F (t • v) := by
    let G (t : ℝ) := ‖fderiv ℝ z (t • v)‖
    have hGc : Continuous G := hFc.comp (continuous_id.smul continuous_const)
    have hGI : IntegrableOn G (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (hGc.intervalIntegrable 0 1)
    have hconvert : ENNReal.ofReal (∫ t in (0 : ℝ)..1, G t) =
        ∫⁻ t in Ioo (0 : ℝ) 1, F (t • v) := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hGI
        (Eventually.of_forall (fun _ => norm_nonneg _))
    have hline : |z v - z 0| ≤ ‖v‖ * ∫ t in (0 : ℝ)..1, G t := by
      simpa [G, AffineMap.lineMap_apply_module', sub_zero, add_zero] using
        abs_sub_le_volume_segment_gradient z hz (0 : E) v
    have hFv : Measurable (fun t : ℝ => F (t • v)) :=
      hF.comp (continuous_id.smul continuous_const).measurable
    rw [lintegral_const_mul _ hFv]
    exact (ENNReal.ofReal_le_ofReal hline).trans_eq (by
      rw [ENNReal.ofReal_mul (norm_nonneg _), hconvert])
  have hK : Measurable (Function.uncurry (fun v : E => fun t : ℝ => ENNReal.ofReal ‖v‖ * F (t • v))) :=
    (continuous_norm.measurable.comp measurable_fst).ennreal_ofReal.mul
      (hF.comp (measurable_snd.smul measurable_fst))
  calc
    (∫⁻ x in ball (0 : E) R, ENNReal.ofReal |z x - z 0| ∂ν) ≤
        ∫⁻ x in ball (0 : E) R, (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖x‖ * F (t • x)) ∂ν :=
      lintegral_mono hstep
    _ = ∫⁻ t in Ioo (0 : ℝ) 1,
          (∫⁻ x in ball (0 : E) R, ENNReal.ofReal ‖x‖ * F (t • x) ∂ν) :=
      lintegral_lintegral_swap hK.aemeasurable
    _ ≤ _ := lintegral_weighted_segments_le_riesz ν hR hm F hF

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translate a restricted Haar integral on a ball to a ball centered at
the origin, without changing its normalization. -/
theorem setLIntegral_ball_translate (ν : Measure E) [IsAddHaarMeasure ν]
    (y : E) (R : ℝ) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v in ball y R, f v ∂ν) = ∫⁻ v in ball (0 : E) R, f (y + v) ∂ν := by
  classical
  let F := (ball y R).indicator f
  have hF : Measurable F := hf.indicator measurableSet_ball
  have hpoint (v : E) : F (y + v) = (ball (0 : E) R).indicator (fun u => f (y + u)) v := by
    have hdist : dist (y + v) y = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    simp only [F, indicator_apply, mem_ball, hdist, dist_zero_right]
  calc
    (∫⁻ v in ball y R, f v ∂ν) = ∫⁻ v, F v ∂ν :=
      (lintegral_indicator measurableSet_ball f).symm
    _ = ∫⁻ v, F v ∂Measure.map (fun v => y + v) ν := by rw [map_add_left_eq_self ν y]
    _ = ∫⁻ v, F (y + v) ∂ν := lintegral_map hF (measurable_const_add y)
    _ = _ := by simp_rw [hpoint, lintegral_indicator measurableSet_ball]

/-- Riesz bound for the deviation from an arbitrary point lying in the
original averaging ball. Its proof is a translated integrated segment
argument on the doubled comparison ball. -/
theorem lintegral_abs_deviation_near_center_le_riesz (ν : Measure E)
    [IsAddHaarMeasure ν] [SFinite ν] {R : ℝ} (hR : 0 < R)
    (hm : 0 < Module.finrank ℝ E) (z : E → ℝ) (hz : ContDiff ℝ 1 z)
    (x y : E) (hy : y ∈ ball x R) :
    (∫⁻ v in ball x R, ENNReal.ofReal |z v - z y| ∂ν) ≤
      ENNReal.ofReal ((2 * R) ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        (∫⁻ v in ball y (2 * R), ENNReal.ofReal ((dist v y ^ (Module.finrank ℝ E - 1))⁻¹) *
          ENNReal.ofReal ‖fderiv ℝ z v‖ ∂ν) := by
  let z' (v : E) := z (y + v)
  have hz' : ContDiff ℝ 1 z' := hz.comp_const_add
  have hsub : ball x R ⊆ ball y (2 * R) := by
    apply ball_subset_ball'
    rw [dist_comm x y]
    linarith [mem_ball.1 hy]
  have habs : Measurable (fun v => ENNReal.ofReal |z v - z y|) :=
    (continuous_abs.comp (hz.continuous.sub continuous_const)).measurable.ennreal_ofReal
  have hgrad : Measurable (fun v =>
      ENNReal.ofReal ((dist v y ^ (Module.finrank ℝ E - 1))⁻¹) *
        ENNReal.ofReal ‖fderiv ℝ z v‖) :=
    (((measurable_id.dist measurable_const).pow_const _).inv.ennreal_ofReal).mul
      ((hz.continuous_fderiv (by norm_num)).norm.measurable.ennreal_ofReal)
  calc
    (∫⁻ v in ball x R, ENNReal.ofReal |z v - z y| ∂ν) ≤
        ∫⁻ v in ball y (2 * R), ENNReal.ofReal |z v - z y| ∂ν := lintegral_mono_set hsub
    _ = ∫⁻ v in ball (0 : E) (2 * R), ENNReal.ofReal |z' v - z' 0| ∂ν := by
      rw [setLIntegral_ball_translate ν y (2 * R) _ habs]
      simp only [z', add_zero]
    _ ≤ ENNReal.ofReal ((2 * R) ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        (∫⁻ v in ball (0 : E) (2 * R), ENNReal.ofReal ((‖v‖ ^ (Module.finrank ℝ E - 1))⁻¹) *
          ENNReal.ofReal ‖fderiv ℝ z' v‖ ∂ν) :=
      lintegral_centered_abs_deviation_le_riesz ν (by positivity) hm z' hz'
    _ = _ := by
      rw [setLIntegral_ball_translate ν y (2 * R) _ hgrad]
      simp only [z', fderiv_comp_add_left, dist_eq_norm, add_sub_cancel_left]

end YauGap.Sampling
