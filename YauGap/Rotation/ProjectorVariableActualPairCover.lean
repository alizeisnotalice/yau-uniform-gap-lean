module

public import YauGap.Rotation.ProjectorVariableActualCoverOverlap
public import YauGap.Rotation.ProjectorVariableActualVariance
public import YauGap.Limit.PhysicalCoverBudgets

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual pair costs of the spatial subpatches of a fixed original
neighborhood are controlled by its original short-pair integral, with
the genuine overlap bound and no count of balls. -/
theorem projectorVariable_pair_cover {F:Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (P:V→F) (hP:Measurable P) (hPnorm:∀q,‖P q‖≤1)
    (μ:Measure V) [IsFiniteMeasure μ] (I:Finset V) (S:Set V) (hS:MeasurableSet S)
    {r:ℝ} (hr:0<r) (hL:∀x∈I,closedBall x (8*r)⊆S)
    (N:ℕ) (hN:∀q,(I.filter fun x=>q∈closedBall x (8*r)).card≤N) :
    (∑x∈I,∫q in closedBall x (8*r),∫y in closedBall x (8*r),‖P q-P y‖^2∂μ∂μ)≤
      (N:ℝ)*(∫q in S,∫y in S,({y:V|dist q y≤16*r}).indicator (fun y=>‖P q-P y‖^2) y∂μ∂μ) := by
  let K (q y:V):ℝ:=‖P q-P y‖^2
  let A q:=∫ y in S,({y:V|dist q y≤16*r}).indicator (K q) y∂μ
  have hK:Measurable (Function.uncurry K):=((hP.comp measurable_fst).sub (hP.comp measurable_snd)).norm.pow_const 2
  have hKbd q y:K q y≤4:=by
    have h:‖P q-P y‖≤2:=(norm_sub_le _ _).trans (by linarith only [hPnorm q,hPnorm y])
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hK₀ q y:0≤K q y:=sq_nonneg _
  have hSet:MeasurableSet {p:V×V|dist p.1 p.2≤16*r}:=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hAmeas:Measurable A:=(hK.indicator hSet).stronglyMeasurable.integral_prod_right'.measurable
  have hA₀ q:0≤A q:=integral_nonneg fun y=>indicator_nonneg (fun y _=>hK₀ q y) y
  have hAint:Integrable A μ:=by
    have hI:Integrable (fun _ : V=>4*(μ S).toReal) μ:=integrable_const _
    apply hI.mono' hAmeas.aestronglyMeasurable
    filter_upwards [] with q
    rw [Real.norm_of_nonneg (hA₀ q)]
    have hKq:Integrable (fun y=>({y:V|dist q y≤16*r}).indicator (K q) y) (μ.restrict S):=by
      have hh:Integrable (fun _ :V=>(4:ℝ)) (μ.restrict S):=integrable_const _
      apply hh.mono' (((hK.comp (measurable_const.prodMk measurable_id)).indicator
        (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)).aestronglyMeasurable)
      filter_upwards [] with y
      change ‖({y:V|dist q y≤16*r}).indicator (K q) y‖≤4
      rw [Real.norm_of_nonneg (indicator_nonneg (fun y _=>hK₀ q y) y)]
      by_cases hy:dist q y≤16*r
      · rw [indicator_of_mem hy];exact hKbd q y
      · rw [indicator_of_notMem hy];norm_num
    have hKqBound y:({y:V|dist q y≤16*r}).indicator (K q) y≤4:=by
      by_cases hy:dist q y≤16*r
      · rw [indicator_of_mem hy];exact hKbd q y
      · rw [indicator_of_notMem hy];norm_num
    exact (integral_mono hKq (integrable_const 4) hKqBound).trans_eq (by rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];ring)
  have hLocal x (hx:x∈I):
      (∫q in closedBall x (8*r),∫y in closedBall x (8*r),K q y∂μ∂μ)≤∫q in closedBall x (8*r),A q∂μ:=by
    have hRowM:Measurable (fun q=>∫y in closedBall x (8*r),K q y∂μ):=hK.stronglyMeasurable.integral_prod_right'.measurable
    have hRowI:Integrable (fun q=>∫y in closedBall x (8*r),K q y∂μ) (μ.restrict (closedBall x (8*r))):=by
      apply (integrable_const (4*(μ (closedBall x (8*r))).toReal)).mono' hRowM.aestronglyMeasurable
      filter_upwards [] with q
      rw [Real.norm_of_nonneg (integral_nonneg (hK₀ q))]
      have hki:Integrable (K q) (μ.restrict (closedBall x (8*r))):=by
        apply (integrable_const (4:ℝ)).mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        filter_upwards [] with y
        change ‖K q y‖≤4
        rw [Real.norm_of_nonneg (hK₀ q y)]
        exact hKbd q y
      exact (integral_mono hki (integrable_const 4) (hKbd q)).trans_eq (by rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];ring)
    apply integral_mono_ae hRowI hAint.integrableOn
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with q hq
    have hEq: (∫y in closedBall x (8*r),K q y∂μ)=
        ∫y in closedBall x (8*r),({y:V|dist q y≤16*r}).indicator (K q) y∂μ:=by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro y hy
      symm;apply indicator_of_mem
      change dist q y≤16*r
      have hh:=dist_triangle q x y
      rw [dist_comm x y] at hh
      linarith only [hh,mem_closedBall.mp hq,mem_closedBall.mp hy]
    rw [hEq]
    apply setIntegral_mono_set
    · apply (integrable_const (4:ℝ)).mono' (((hK.comp (measurable_const.prodMk measurable_id)).indicator
        (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)).aestronglyMeasurable)
      filter_upwards [] with y
      change ‖({y:V|dist q y≤16*r}).indicator (K q) y‖≤4
      rw [Real.norm_of_nonneg (indicator_nonneg (fun y _=>hK₀ q y) y)]
      by_cases hy:dist q y≤16*r
      · rw [indicator_of_mem hy];exact hKbd q y
      · rw [indicator_of_notMem hy];norm_num
    · exact Eventually.of_forall fun y=>indicator_nonneg (fun y _=>hK₀ q y) y
    · exact Eventually.of_forall (hL x hx)
  have hN' :∀ᵐ q∂μ.restrict S,∑x∈I,(closedBall x (8*r)).indicator (fun _=>(1:ℝ)) q≤(N:ℝ):=by
    filter_upwards [] with q
    simp only [indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hN q
  refine (Finset.sum_le_sum hLocal).trans ?_
  have h:=sum_setIntegral_le_of_ae_overlap I (μ.restrict S) (fun x=>closedBall x (8*r)) A (N:ℝ)
    (fun _ _=>isClosed_closedBall.measurableSet) hAint.integrableOn (Eventually.of_forall hA₀) hN'
  convert h using 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [Measure.restrict_restrict_of_subset (hL x hx)]

end YauGap.Rotation
