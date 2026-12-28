module
public import YauGap.Rotation.IncrementScalarTestIntegrated
public import YauGap.Rotation.IncrementWeakTensorHS

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 1800000

theorem incrementTensorColumn_opNorm_le (v:V):‖actualTensorColumnCLM v‖≤‖v‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  let T:=incrementTensorInverse A
  have he:actualTensorColumnCLM v A=T v:=by rw [←incrementTensorInverse_coords A,actualTensorColumnCLM_coords]
  rw [he]
  exact (T.le_opNorm _).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((increment_operator_le_HS T).trans_eq (congrArg norm (incrementTensorInverse_coords A))) (norm_nonneg _))

/-- Actual smooth first-order inverse tests have both a small volume
value budget and a dimension-only H¹ budget. Their physical local
trace at h=t has the exact κt loss, uniformly over the dual test. -/
theorem increment_test_trace (n:ℕ):
    ∃ C:ℝ,0<C∧∀{U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
      {t κ K E:ℝ},0<t→t≤1/8→0≤κ→0≤K→0≤E→
      (∀x∈U,closedBall x (3*t)⊆O)→
      (∀q∈U,∀s,0<s→s≤6*t→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ {b:LocalAmbient n→ℝ}(hb:ContDiff ℝ ∞ b)(v:LocalAmbient n),‖v‖≤1→
      (∫q,‖roundGradient b q‖^2∂sphereVolume n)≤K*t^2*E→
      (∫q,‖b q‖^2∂sphereVolume n)≤K*t^2*E→
      ‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2≤4*E→
      let φ:=incrementScalarDivTest b v
      (∫q,‖φ q‖^2∂sphereVolume n)≤C*(1+K)*t^2*E ∧
      (∫q,‖roundGradient φ q‖^2∂sphereVolume n)≤C*(1+K)*E ∧
      (∫q in U,‖roundGradient b q‖^2∂μ)≤C*(1+K)*κ*t*E ∧
      (∫q in U,‖φ q‖^2∂μ)≤C*(1+K)*κ*t*E:=by
  obtain ⟨D,hD,hScalar⟩:=angularScale_trace_global_scalar_real n
  obtain ⟨B,hB,hVector⟩:=angularScale_trace_global_covariant_real n
  let L:ℝ:=20*(1+(n:ℝ)^2+((n:ℝ)-1)^2)
  let C:ℝ:=(1+L)*(1+B+2*D)
  have hL:0<L:=by dsimp[L];positivity
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro U O hU hO hUS μ _ t κ K E ht hts hκ hK hE hSub hGrow b hb v hv hA hB0 hJ
  dsimp only
  let φ:=incrementScalarDivTest b v
  have hφ:=increment_scalarDivTest_smooth hb v
  obtain ⟨hVal,hGrad⟩:=increment_scalarDivTest_integrated hb v hv
  have hv0:‖actualTensorColumnCLM v‖≤1:=(incrementTensorColumn_opNorm_le v).trans hv
  have hv1:‖actualTensorColumnCLM v‖^2≤1:=by nlinarith only [hv0,norm_nonneg (actualTensorColumnCLM v)]
  have hJ0:0≤‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2:=sq_nonneg _
  have hSmall:t^2≤1:=by nlinarith only [ht.le,hts]
  have hKE:0≤K*E:=mul_nonneg hK hE
  have hKTE:K*t^2*E≤K*E:=by
    nlinarith only [mul_nonneg hKE (sub_nonneg.mpr hSmall)]
  have hV: (∫q,‖φ q‖^2∂sphereVolume n)≤L*(1+K)*t^2*E:=by
    refine hVal.trans ?_
    have hV0:=add_le_add hA (mul_le_mul_of_nonneg_left hB0 (sq_nonneg ((n:ℝ)-1)))
    have hh:=mul_le_mul_of_nonneg_left hV0 (by norm_num: (0:ℝ)≤2)
    refine hh.trans ?_
    dsimp[L]
    have h0:0≤t^2*E:=mul_nonneg (sq_nonneg _) hE
    have h1:0≤K*t^2*E:=by positivity
    nlinarith only [h0,h1,mul_nonneg (sq_nonneg (n:ℝ)) h0,mul_nonneg (sq_nonneg ((n:ℝ)-1)) h0,
      mul_nonneg (sq_nonneg (n:ℝ)) h1,mul_nonneg (sq_nonneg ((n:ℝ)-1)) h1]
  have hG:(∫q,‖roundGradient φ q‖^2∂sphereVolume n)≤L*(1+K)*E:=by
    refine hGrad.trans ?_
    have hj:‖actualTensorColumnCLM v‖^2*‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2≤4*E:=
      (mul_le_of_le_one_left hJ0 hv1).trans hJ
    have ha:=mul_le_mul_of_nonneg_left (hA.trans hKTE) (sq_nonneg (n:ℝ))
    have hb0:=mul_le_mul_of_nonneg_left (hB0.trans hKTE) (by positivity:0≤4*((n:ℝ)-1)^2)
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hj ha) hb0) (by norm_num: (0:ℝ)≤3)).trans ?_
    dsimp[L]
    nlinarith only [hE,hKE,mul_nonneg (sq_nonneg (n:ℝ)) hE,mul_nonneg (sq_nonneg ((n:ℝ)-1)) hE,
      mul_nonneg (sq_nonneg (n:ℝ)) hKE,mul_nonneg (sq_nonneg ((n:ℝ)-1)) hKE]
  have hY:=smooth_gradient_contDiff hb
  obtain ⟨hiY,hiD⟩:=angularScale_trace_volume_integrable hY
  have hEq(q:LocalAmbient n)(hq:‖q‖=1):radialTangentField (gradient b) q=roundGradient b q:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  have hS:∀ᵐ q:LocalAmbient n∂sphereVolume n,‖q‖=1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  have hEY:(∫q,‖radialTangentField (gradient b) q‖^2∂sphereVolume n)=
      ∫q,‖roundGradient b q‖^2∂sphereVolume n:=
    integral_congr_ae (hS.mono fun q hq=>by change ‖radialTangentField (gradient b) q‖^2=‖roundGradient b q‖^2;rw [hEq q hq])
  have hED:(∫q,covariantEnergy (gradient b) q∂sphereVolume n)≤4*E:=by
    have h:= (increment_gradientJet_components hb).2.trans hJ
    have he:(fun q:LocalAmbient n=>‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2)=covariantEnergy (gradient b):=by
      funext q
      rw [covariantCoordinates_norm_sq,covariantEnergy]
    rw [he] at h
    exact h
  have hT:=hVector hU hO hUS μ ht hts hκ hSub hGrow hY
  have hTY:(∫q in U,‖roundGradient b q‖^2∂μ)≤
      (B*κ/t)*(K*t^2*E)+(B*κ*t)*(4*E):=by
    have hEqU:(∫q in U,‖roundGradient b q‖^2∂μ)=∫q in U,‖radialTangentField (gradient b) q‖^2∂μ:=
      setIntegral_congr_fun hU fun q hq=>by change ‖roundGradient b q‖^2=‖radialTangentField (gradient b) q‖^2; rw [hEq q (hUS hq)]
    rw [hEqU]
    refine hT.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · exact (setIntegral_le_integral hiY (ae_of_all _ fun _=>sq_nonneg _)).trans (hEY.trans_le hA)
    · exact (setIntegral_le_integral hiD (ae_of_all _ fun _=>tensorNormSquared_nonneg _)).trans hED
  have hTφ:=hScalar hU hO hUS μ ht hts hκ hSub hGrow (hφ.of_le (by simp))
  have hQ:(∫q in U,‖φ q‖^2∂μ)≤
      (D*κ/t)*(L*(1+K)*t^2*E)+(D*κ*t)*(L*(1+K)*E):=by
    apply hTφ.trans
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · exact (setIntegral_le_integral (increment_smooth_integrable (hφ.continuous.norm.pow 2)) (ae_of_all _ fun _=>sq_nonneg _)).trans hV
    · have hI:Integrable (fun q:LocalAmbient n=>‖sphereVolumeGradient φ q‖^2) (sphereVolume n):=
        increment_smooth_integrable ((continuous_sphereVolumeGradient φ (hφ.of_le (by simp))).norm.pow 2)
      exact (setIntegral_le_integral hI (ae_of_all _ fun _=>sq_nonneg _)).trans (by
        change (∫q,‖roundGradient φ q‖^2∂sphereVolume n)≤_
        exact hG)
  have hLC:L≤C:=by
    dsimp[C]
    have h0:0≤(1+L)*(B+2*D):=by positivity
    nlinarith only [h0]
  refine ⟨hV.trans (by gcongr),hG.trans (by gcongr),hTY.trans ?_,hQ.trans ?_⟩
  · have h1:(B*κ/t)*(K*t^2*E)+(B*κ*t)*(4*E)=B*(K+4)*κ*t*E:=by field_simp <;> ring
    rw [h1]
    have hBC:B*(K+4)≤C*(1+K):=by
      dsimp[C,L]
      have h0:0≤B*K:=mul_nonneg hB.le hK
      have h1:0≤D*K:=mul_nonneg hD.le hK
      have h2:0≤(1+(n:ℝ)^2+((n:ℝ)-1)^2)*((1+B+2*D)*(1+K)):=by positivity
      have h3:0≤((n:ℝ)^2+((n:ℝ)-1)^2)*((1+B+2*D)*(1+K)):=by positivity
      nlinarith only [hB.le,hD.le,hK,h0,h1,h3]
    gcongr
  · have h1:(D*κ/t)*(L*(1+K)*t^2*E)+(D*κ*t)*(L*(1+K)*E)=
      2*D*L*(1+K)*κ*t*E:=by field_simp <;> ring
    rw [h1]
    have hDC:2*D*L≤C:=by
      dsimp[C]
      have h0:0≤L*(1+B):=by positivity
      nlinarith only [h0,hB.le,hD.le]
    gcongr

end YauGap.Rotation
