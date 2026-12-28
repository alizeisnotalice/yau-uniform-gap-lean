module
public import YauGap.Limit.ActualRotationOscillationDiscrepancy
public import YauGap.Rotation.ExponentialRotationEnergy

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

/-- Actual short Haar mismatch probability as a real function of the
original ambient center. On the physical sphere this is exactly the
literal rotation pushforward on the continuous sphere representative. -/
def actualRotationMismatch (μ:Measure G)(t η:ℝ)(w f:V→ℝ)(y:V):ℝ:=
  (shortHaarProbability μ t).real {U|η < |w (stabilizerValue 0 U y)-f y|}

theorem actualRotationMismatch_nonneg (μ:Measure G)(t η:ℝ)(w f:V→ℝ)(y:V):
    0≤actualRotationMismatch μ t η w f y:=ENNReal.toReal_nonneg

theorem actualRotationMismatch_le_one (μ:Measure G)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    (η:ℝ)(w f:V→ℝ)(y:V):
    actualRotationMismatch μ t η w f y≤1:=by
  letI:IsProbabilityMeasure (shortHaarProbability μ t):=shortHaarProbability_isProbability μ hB hBt
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp[Measure.real])

theorem actualRotationMismatch_measurable (μ:Measure G)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    (η:ℝ){w f:V→ℝ}(hw:Measurable w)(hf:Measurable f):
    Measurable (actualRotationMismatch μ t η w f):=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let A:Set (V×G):={p|η < |w (stabilizerValue 0 p.2 p.1)-f p.1|}
  have hEval:Continuous (fun p:V×G=>stabilizerValue 0 p.2 p.1):=
    ((isometry_stabilizerValue (0:V)).continuous.comp continuous_snd).clm_apply continuous_fst
  have hA:MeasurableSet A:=measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hw.comp hEval.measurable).sub (hf.comp measurable_fst)))
  have hP:Measurable (fun y:V=>∫⁻ U,A.indicator (fun _=> (1:ℝ≥0∞)) (y,U)∂m):=
    (measurable_const.indicator hA).lintegral_prod_right'
  have he:actualRotationMismatch μ t η w f=
    fun y:V=>(∫⁻ U,A.indicator (fun _=> (1:ℝ≥0∞)) (y,U)∂m).toReal:=by
      funext y
      have hEvalY:Measurable (fun U:G=>stabilizerValue 0 U y):=
        ((isometry_stabilizerValue (0:V)).continuous.clm_apply continuous_const).measurable
      have hh:Measurable (fun U:G=>w (stabilizerValue 0 U y)-f y):=
        (hw.comp hEvalY).sub measurable_const
      have hS:MeasurableSet {U:G|η < |w (stabilizerValue 0 U y)-f y|}:=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hh)
      unfold actualRotationMismatch Measure.real
      change (m {U:G|η < |w (stabilizerValue 0 U y)-f y|}).toReal=_
      rw[←lintegral_indicator_one hS]
      rfl
  rw[he]
  exact hP.ennreal_toReal

/-- The ambient version is exactly the pushforward short Haar mismatch
on the sphere, not a new surrogate kernel. -/
theorem actualRotationMismatch_sphere (μ:Measure G){t:ℝ}
    (η:ℝ){w f:V→ℝ}(hw:Measurable w)(y:S):
    actualRotationMismatch μ t η w f y.val=
      ((shortHaarProbability μ t).map (rotationEvaluation y)).real
        {z:S|η < |w z.val-f y.val|}:=by
  have hh:Measurable (fun z:S=>w z.val-f y.val):=(hw.comp measurable_subtypeVal).sub measurable_const
  have hm:MeasurableSet {z:S|η < |w z.val-f y.val|}:=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hh)
  unfold actualRotationMismatch Measure.real
  rw[Measure.map_apply (measurable_rotationEvaluation y) hm]
  congr 1

/-- Pointwise quantitative oscillation implication with the genuine
short Haar probability. Constants are uniform in the chosen scales
and arbitrary w and actual trace value f(y); c₁ precedes ε. -/
theorem actual_oscillation_mismatch_probability (hn:2≤n){K ρ₀ L:ℝ}
    (hK:1≤K)(hρ₀:0<ρ₀)(hL:0≤L):
    ∃c₁ b₀ δ:ℝ,0<c₁∧0<b₀∧0<δ∧∀ε:ℝ,0<ε→
      ∃p:ℝ,0<p∧
      ∀{μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
        {w f:V→ℝ}(hw:Measurable w)(y:S){d r b:ℝ},
      0 < d → 0 < r → d ≤ K*r → r ≤ K*d → 0 < b → b ≤ b₀ → b*r<δ →
      MeasurableSet (shortRotationBall V (b*r))→μ (shortRotationBall V (b*r))≠0→
      (∀u∈ball y.val (ρ₀*d)∩unitSphere n,∀v∈ball y.val (ρ₀*d)∩unitSphere n,
        |w u-w v|≤(2*L/d)*dist u v)→
      (∃u∈unitSphere n,∃v∈unitSphere n,
        u∈ball y.val (c₁*b*d)∧v∈ball y.val (c₁*b*d)∧ε*b<w u-w v)→
      p≤actualRotationMismatch μ (b*r) (ε*b/4) w f y.val:=by
  obtain ⟨δ,c,hδ,hc,hHaar⟩:=actual_shortHaar_nearBall_lower (n:=n) hn
  obtain ⟨c₁,b₀,hc₁,hb₀,hDisc⟩:=actual_oscillation_discrepancy_ball hK hρ₀ hL
  refine ⟨c₁,b₀,δ,hc₁,hb₀,hδ,?_⟩
  intro ε hε
  obtain ⟨α,hα,hα8,hBall⟩:=hDisc ε hε
  refine ⟨c*α^(n+1),by positivity,?_⟩
  intro μ _ _ _ w f hw y d r b hd hr hdKr hrKd hb hbb hbrδ hB hBt hLip hOsc
  obtain ⟨z,hz,hSub⟩:=hBall w y (f y.val) hd hr hdKr hrKd hb hbb hLip hOsc
  let m:=shortHaarProbability μ (b*r)
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  letI:IsFiniteMeasure (m.map (rotationEvaluation y)):=Measure.isFiniteMeasure_map _ _
  have hLower:=hHaar (μ:=μ) y z (mul_pos hb hr) hbrδ hα hα8 hz hB hBt
  have hSet:projectedGradientBall z (α*(b*r))⊆
      {a:S|ε*b/4 < |w a.val-f y.val|}:=by
    simpa only[mul_assoc] using hSub
  have hMass:=hLower.trans (measure_mono hSet)
  rw[actualRotationMismatch_sphere μ (ε*b/4) hw y]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hMass

end YauGap.Limit
