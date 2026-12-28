module

public import YauGap.Rotation.ExponentialSharpApprox
public import YauGap.Rotation.ExponentialAngularGauge

@[expose] public noncomputable section

open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology
open YauGap.Geometry YauGap.Hodge

namespace YauGap.Rotation

namespace SharpShortHaarApprox

set_option maxHeartbeats 1000000
variable {n:ℕ} {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))} {t:ℝ}
variable [IsProbabilityMeasure μ]
variable (P : @SharpShortHaarApprox n μ t)
local notation "V" => LocalAmbient n
local notation "G" => orthogonalStabilizer (0:V)

/-- Actual restriction of the ambient smooth density to the group. -/
def groupDensity (i:ℕ) (U:G) : ℝ := P.density i (stabilizerValue (0:V) U)

theorem groupDensity_measurable (i:ℕ) : Measurable (groupDensity (n:=n) P i) :=
  ((P.density_smooth i).continuous.comp (isometry_stabilizerValue (0:V)).continuous).measurable

/-- True smooth probability law on the actual group. -/
def probability (i:ℕ) : Measure G :=
  μ.withDensity (fun U=>ENNReal.ofReal (groupDensity (n:=n) P i U))

theorem probability_isProbability (i:ℕ) : IsProbabilityMeasure (probability (n:=n) P i) := by
  constructor
  rw [probability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI : Integrable (groupDensity (n:=n) P i) μ :=
    (integrable_const (((μ (shortRotationBall V t)).toReal)⁻¹)).mono'
      (groupDensity_measurable (n:=n) P i).aestronglyMeasurable
      (ae_of_all _ fun U=>by change ‖P.density i (stabilizerValue (0:V) U)‖≤_; rw [Real.norm_eq_abs,abs_of_nonneg (P.density_nonneg i _)];exact P.density_bound i _)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun U=>P.density_nonneg i _)]
  change ENNReal.ofReal (∫ U:G,P.density i (stabilizerValue (0:V) U) ∂μ)=1
  rw [P.density_mass i,ENNReal.ofReal_one]

/-- DCT on *any* measure and arbitrary measurable map to the actual
orthogonal group, with a genuine integrable real test. No fiber
transversality, boundary-null, or absolute-continuity premise. -/
theorem integral_comp_limit {X:Type*} [MeasurableSpace X] (ν:Measure X)
    (R:X→G) (hR:Measurable R) (f:X→ℝ) (hf:Integrable f ν) :
    Tendsto (fun i=>∫ x,groupDensity (n:=n) P i (R x)*f x∂ν) atTop
      (𝓝 (∫ x,sharpShortHaarDensity (n:=n) μ t (R x)*f x∂ν)) := by
  let C : ℝ := ((μ (shortRotationBall V t)).toReal)⁻¹
  apply tendsto_integral_of_dominated_convergence (fun x=>C*‖f x‖)
  · exact fun i=>(((groupDensity_measurable (n:=n) P i).comp hR).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · exact hf.norm.const_mul C
  · exact fun i=>ae_of_all _ fun x=>by
      rw [norm_mul,Real.norm_eq_abs]
      change |P.density i (stabilizerValue (0:V) (R x))| * ‖f x‖≤C*‖f x‖
      rw [abs_of_nonneg (P.density_nonneg i _)]
      exact mul_le_mul_of_nonneg_right (P.density_bound i _) (norm_nonneg _)
  · exact ae_of_all _ fun x=>(P.density_limit (R x)).mul_const _

/-- Fixed-fiber pointwise dominated convergence, including all boundary
rotations of the sharp short ball. -/
theorem bounded_integral_comp_limit {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (R:X→G) (hR:Measurable R) (f:X→ℝ) (hf:Measurable f)
    (C:ℝ) (hC:∀x,‖f x‖≤C) :
    Tendsto (fun i=>∫ x,groupDensity (n:=n) P i (R x)*f x∂ν) atTop
      (𝓝 (∫ x,sharpShortHaarDensity (n:=n) μ t (R x)*f x∂ν)) :=
  integral_comp_limit (n:=n) P ν R hR f ((integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC))

include P in
theorem sharp_density_integral (f:G→ℝ) :
    (∫ U,sharpShortHaarDensity (n:=n) μ t U*f U∂μ)=∫ U,f U ∂shortHaarProbability (n:=n) μ t := by
  let B := shortRotationBall V t
  have h : (fun U=>sharpShortHaarDensity (n:=n) μ t U*f U)=B.indicator (fun U=>((μ B).toReal)⁻¹*f U) := by
    funext U
    change B.indicator (fun _=>((μ B).toReal)⁻¹) U*f U=_
    by_cases hU:U∈B
    · rw [indicator_of_mem hU,indicator_of_mem hU]
    · rw [indicator_of_notMem hU,indicator_of_notMem hU,zero_mul]
  rw [h,integral_indicator P.ball_measurable,integral_const_mul,shortHaarProbability,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]

theorem integral_shortHaar_limit (f:G→ℝ) (hf:Integrable f μ) :
    Tendsto (fun i=>∫ U,groupDensity (n:=n) P i U*f U∂μ) atTop
      (𝓝 (∫ U,f U∂shortHaarProbability (n:=n) μ t)) := by
  rw [←sharp_density_integral (n:=n) P f]
  exact integral_comp_limit (n:=n) P μ id measurable_id f hf

/-- Arbitrary actual gauged fibers have their own measure. The limit
uses pointwise density convergence before fiber integration. -/
theorem gauge_rotation_integral_limit
    (a:RoundSphere n) (w:V) (y x:RoundSphere n)
    (ν:Measure (orthogonalStabilizer (a:V))) [IsFiniteMeasure ν]
    (f:orthogonalStabilizer (a:V)→ℝ) (hf:Measurable f)
    (C:ℝ) (hC:∀U,‖f U‖≤C) :
    Tendsto (fun i=>∫ U,groupDensity (n:=n) P i (gaugeRotation a w y x U)*f U∂ν) atTop
      (𝓝 (∫ U,sharpShortHaarDensity (n:=n) μ t (gaugeRotation a w y x U)*f U∂ν)) := by
  have hPair : Measurable (fun U:orthogonalStabilizer (a:V)=>((y,x),U)) := measurable_const.prodMk measurable_id
  have hR : Measurable (gaugeRotation a w y x) := by
    simpa only [Function.comp_def] using (gaugeRotation_measurable a w).comp hPair
  exact bounded_integral_comp_limit (n:=n) P ν _ hR f hf C hC

end SharpShortHaarApprox

end YauGap.Rotation
