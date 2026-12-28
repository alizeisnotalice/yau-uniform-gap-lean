module
public import YauGap.Rotation.ExponentialGreenAverageProduct
public import YauGap.Rotation.ExponentialRadialProfile

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure Real
open YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation
set_option maxHeartbeats 1000000

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)

/-- Genuine normalized restriction of ambient Haar to the exact short ball. -/
def shortHaarProbability (μ:Measure G) (t:ℝ):Measure G:=
  (μ (shortRotationBall V t))⁻¹ • μ.restrict (shortRotationBall V t)

theorem sphericalShortHaarKernel_measurable (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t)) :
    Measurable (sphericalShortHaarKernel μ ν v t) := by
  have h := measurable_shortHaarKernel_radius (v:=v) μ ν hB
  have he: sphericalShortHaarKernel μ ν v t=
    fun x:S=>shortHaarKernel μ ν v t (sphericalRotationDistance y x):=by
    funext x
    exact sphericalShortHaarKernel_eq_radialProfile y x hv hyv hB μ ν
  rw [he]
  exact h.comp (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable

/-- The actual positive short Haar law, lifted to equality of measures so that
signed Bochner integrals are received as well. -/
theorem shortHaarProbability_map (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0):
    (shortHaarProbability μ t).map (rotationEvaluation y)=
      Measure.withDensity ρ (fun x=>ENNReal.ofReal (sphericalShortHaarKernel μ ν v t x)):=by
  let a:=sphericalShortHaarKernel μ ν v t
  have ham:Measurable a:=sphericalShortHaarKernel_measurable y hv hyv (μ:=μ) (ν:=ν) hB
  ext s hs
  let f:S→ℝ≥0∞:=s.indicator 1
  have hf:Measurable f:=measurable_const.indicator hs
  have H: (∫⁻ x,f x ∂(shortHaarProbability μ t).map (rotationEvaluation y))=
      ∫⁻ x,f x∂(Measure.withDensity ρ (fun x=>ENNReal.ofReal (a x))):=by
    rw [lintegral_map hf (measurable_rotationEvaluation y),shortHaarProbability,
      lintegral_smul_measure,smul_eq_mul]
    rw [mul_comm,←div_eq_mul_inv,lintegral_sphericalShortHaarKernel y hv hyv (ν:=ν) hB hBt hf]
    rw [lintegral_withDensity_eq_lintegral_mul _ ham.ennreal_ofReal hf]
    exact lintegral_congr fun x=>mul_comm _ _
  simpa only [f,lintegral_indicator_one hs] using H

/-- Signed integration against the genuinely normalized short Haar ball. -/
theorem integral_shortHaar_density (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0) {f:S→ℝ} (hf:Measurable f):
    (∫ z,sphericalShortHaarKernel μ ν v t z*f z∂ρ)=
      ∫ U,f (rotationEvaluation y U)∂shortHaarProbability μ t:=by
  let a:=sphericalShortHaarKernel μ ν v t
  have ham:Measurable a:=sphericalShortHaarKernel_measurable y hv hyv (μ:=μ) (ν:=ν) hB
  have ha0(z:S):0≤a z:=by unfold a sphericalShortHaarKernel;positivity
  have he:=shortHaarProbability_map y hv hyv (μ:=μ) (ν:=ν) hB hBt
  let m:=shortHaarProbability μ t
  have hmap : (∫ z,f z ∂Measure.map (rotationEvaluation y) m)=
      ∫ U,f (rotationEvaluation y U) ∂m:=
    integral_map (μ:=m) (measurable_rotationEvaluation y).aemeasurable hf.aestronglyMeasurable
  have he' : Measure.map (rotationEvaluation y) m=Measure.withDensity ρ (fun z=>ENNReal.ofReal (a z)):=he
  rw [he'] at hmap
  have hden : (∫ z,f z ∂Measure.withDensity ρ (fun z=>ENNReal.ofReal (a z)))=
      ∫ z,a z*f z∂ρ:=by
    rw [integral_withDensity_eq_integral_toReal_smul ham.ennreal_ofReal
      (ae_of_all _ fun z=>ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change (ENNReal.ofReal (a z)).toReal • f z = a z*f z
      rw [ENNReal.toReal_ofReal (ha0 z),smul_eq_mul]
  change (∫ z,a z*f z∂ρ)=∫ U,f (rotationEvaluation y U)∂m
  exact hden.symm.trans hmap

theorem sphereGlobalGreenAverage_eq_shortHaar (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0) (x:S):
    sphereGlobalGreenAverage (sphericalShortHaarKernel μ ν v t) x=
      ∫ U,sphereGlobalGreenKernel (rotationEvaluation y U) x∂shortHaarProbability μ t:=by
  have hm:Measurable (fun z:S=>sphereGlobalGreenKernel z x):=
    (sphericalGlobalGreen_measurable n).comp
      (Real.continuous_arccos.comp (continuous_subtypeVal.inner continuous_const)).measurable
  unfold sphereGlobalGreenAverage
  exact integral_shortHaar_density y hv hyv (μ:=μ) (ν:=ν) hB hBt (f:=fun z:S=>sphereGlobalGreenKernel z x) hm

theorem sphericalShortHaarKernel_mass (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall V t))
    (hBt:μ (shortRotationBall V t)≠0) :
    (∫ x:S,sphericalShortHaarKernel μ ν v t x∂ρ)=1 := by
  let a:=sphericalShortHaarKernel μ ν v t
  have ham:Measurable a:=sphericalShortHaarKernel_measurable y hv hyv (μ:=μ) (ν:=ν) hB
  have ha0(z:S):0≤a z:=by unfold a sphericalShortHaarKernel;positivity
  have h := lintegral_sphericalShortHaarKernel y hv hyv (ν:=ν) hB hBt (f:=fun _=>1) measurable_const
  simp only [setLIntegral_const,one_mul] at h
  rw [ENNReal.div_self hBt (measure_ne_top _ _)] at h
  have hI:Integrable a ρ:=by
    refine ⟨ham.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ ha0),←h]
    exact ENNReal.one_lt_top
  have H:=ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ ha0)
  rw [←h] at H
  have H' := congrArg ENNReal.toReal H
  simpa only [ENNReal.toReal_ofReal (integral_nonneg ha0),ENNReal.toReal_one] using H'


end YauGap.Rotation
