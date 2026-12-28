module

public import YauGap.Rotation.ProjectorVariableActualSmoothing
public import YauGap.Rotation.ProjectorVariableActualProduct

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Probability smoothing converges uniformly on the unit sphere for any
continuous ambient data, including first derivatives. -/
theorem projectorVariable_average_uniform {W:Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {m:Measure V} [IsProbabilityMeasure m]
    (hm:∀ᵐ z∂m,z∈closedBall (0:V) 1) {f:V → W} (hf:Continuous f)
    {s:ℕ → ℝ} (hs0:∀i,0≤s i) (hs:Tendsto s atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ i in atTop,∀q∈unitSphere n,‖projectorAverageTranslations m (s i) f q-f q‖≤ε := by
  intro ε hε
  obtain ⟨δ,hδ,hU⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:V) 2).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  have hS : ∀ᶠ i in atTop,s i<min 1 δ:=hs.eventually (Iio_mem_nhds (lt_min zero_lt_one hδ))
  filter_upwards [hS] with i hi q hq
  have hq1:‖q‖=1:=hq
  have hPt:∀ᵐ z∂m,‖f (q+s i•z)-f q‖≤ε:=by
    filter_upwards [hm] with z hz
    have hz1:‖z‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have hsn:‖s i•z‖≤s i:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs0 i)];exact mul_le_of_le_one_right (hs0 i) hz1
    have hMem:q+s i•z∈closedBall (0:V) 2:=by
      rw [mem_closedBall,dist_zero_right]
      have h:=norm_add_le q (s i•z)
      linarith only [h,hq1,hsn,lt_of_lt_of_le hi (min_le_left _ _)]
    have hqMem:q∈closedBall (0:V) 2:=by rw [mem_closedBall,dist_zero_right,hq1];norm_num
    have hdist:dist (q+s i•z) q<δ:=by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact hsn.trans_lt (hi.trans_le (min_le_right _ _))
    exact le_of_lt (by simpa only [dist_eq_norm] using hU (q+s i•z) hMem q hqMem hdist)
  have hF:Integrable (fun z=>f (q+s i•z)) m:=by
    have ha:Continuous (fun z:V=>q+s i•z):=continuous_const.add ((continuous_const (y:=s i)).smul continuous_id)
    have hC:Continuous (fun z=>f (q+s i•z)):=hf.comp ha
    rw [←Measure.restrict_eq_self_of_ae_mem hm]
    exact hC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hEq:projectorAverageTranslations m (s i) f q-f q=
      ∫ z,f (q+s i•z)-f q∂m:=by
    rw [integral_sub hF (integrable_const _),integral_const]
    simp only [projectorAverageTranslations,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [hEq]
  exact (norm_integral_le_of_norm_le (integrable_const ε) hPt).trans_eq (by simp)

/-- Genuine globally smooth approximation of C¹ ambient fields, with
uniform C¹ convergence on the physical sphere. No approximation of the
surface charge or its measure is involved. -/
theorem projectorVariable_C1_approximation {Y:V → V} (hY:ContDiff ℝ 1 Y) :
    ∃ Z:ℕ → V → V,(∀i,ContDiff ℝ ∞ (Z i)) ∧
    (∀ε>0,∀ᶠ i in atTop,∀q∈unitSphere n,‖Z i q-Y q‖≤ε) ∧
    (∀ε>0,∀ᶠ i in atTop,∀q∈unitSphere n,‖fderiv ℝ (Z i) q-fderiv ℝ Y q‖≤ε) := by
  let β:ContDiffBump (0:V):=⟨2,3,by norm_num,by norm_num⟩
  let Y₀ q:=β q•Y q
  have hY₀:ContDiff ℝ 1 Y₀:=((β.contDiff : ContDiff ℝ ∞ (β:V → ℝ)).of_le (by simp)).smul hY
  have hYC:HasCompactSupport Y₀:=by
    apply β.hasCompactSupport.mono
    intro q hq
    by_contra hn
    exact (mem_support.mp hq) (by simp [Y₀,notMem_support.mp hn])
  have hY₁(q:V)(hq:q∈unitSphere n):Y₀=ᶠ[𝓝 q] Y:=by
    have hq1:‖q‖=1:=hq
    have hball:q∈ball (0:V) 2:=by rw [mem_ball,dist_zero_right,hq1];norm_num
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    simp only [Y₀,β.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
  let b:=projectorSmoothingBump V
  let φ:=b.normed volume
  let m:Measure V:=volume.withDensity (ENNReal.ofReal ∘ φ)
  have hm:IsProbabilityMeasure m:=⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ q,ENNReal.ofReal (φ q))=1
    rw [←ofReal_integral_eq_lintegral_ofReal b.integrable_normed
      (Eventually.of_forall b.nonneg_normed),b.integral_normed,ENNReal.ofReal_one]⟩
  letI:=hm
  have hSupp:Function.support φ⊆closedBall (0:V) 1:=by rw [b.support_normed_eq];exact ball_subset_closedBall
  have hmem:∀ᵐ z∂m,z∈closedBall (0:V) 1:=by
    rw [ae_iff]
    change volume.withDensity (ENNReal.ofReal ∘ φ) (closedBall (0:V) 1)ᶜ=0
    rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz':φ z=0:=Function.notMem_support.mp fun h=>hz (hSupp h)
    simp only [Function.comp_apply,hz',ENNReal.ofReal_zero,Pi.zero_apply]
  let s (i:ℕ):ℝ:=((i:ℝ)+1)⁻¹
  have hs0 (i:ℕ):0<s i:=by dsimp [s];positivity
  have hs:Tendsto s atTop (𝓝 0):=by simpa only [s,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  let Z i:=projectorLocalConvolution φ (s i) Y₀
  have hEq i : Z i=projectorAverageTranslations m (s i) Y₀:=funext fun q=>
    projectorLocalConvolution_eq_averageTranslations b.continuous_normed.measurable b.nonneg_normed b.normed_neg hSupp (hs0 i) Y₀ q
  have hZ i:ContDiff ℝ ∞ (Z i):=(projectorVariable_localConvolution_smooth_support b.contDiff_normed hSupp (hs0 i)
    hY₀.continuous hYC).1
  have hF:=projectorVariable_average_uniform hmem hY₀.continuous (fun i=>(hs0 i).le) hs
  have hD:=projectorVariable_average_uniform hmem (hY₀.continuous_fderiv (by norm_num)) (fun i=>(hs0 i).le) hs
  refine ⟨Z,hZ,?_,?_⟩
  · intro ε hε
    filter_upwards [hF ε hε] with i hi q hq
    rw [hEq,←(hY₁ q hq).self_of_nhds]
    exact hi q hq
  · intro ε hε
    filter_upwards [hD ε hε] with i hi q hq
    rw [hEq,(hasFDerivAt_projectorAverageTranslations hmem (s i) hY₀ q).fderiv,←(hY₁ q hq).fderiv_eq]
    exact hi q hq

end YauGap.Rotation
