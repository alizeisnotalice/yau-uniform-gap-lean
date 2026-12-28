module
public import YauGap.Rotation.AngularGlobalLipSchur
public import YauGap.Rotation.ProfileTangentialDualLipExact
public import YauGap.Rotation.ProjectedGradientRegularAngle
public import YauGap.Rotation.IncrementWeightedCauchy

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 2000000

theorem angularGlobal_intrinsic_projected {M:Set V}(hM:Hypersurface M){x:V}(hx:x∈M)(f:V→ℝ):
    surfaceTangent M x (intrinsicTraceGradient M f x)=intrinsicTraceGradient M f x:=by
  obtain ⟨U,X,hX,v,hv,rfl⟩:=hM.2.2.2.1 x hx
  rw [intrinsicTraceGradient_eq_chart hX hv,surfaceTangent_eq_chart hX hv]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨chartGradCoeffs X (f∘X) v,rfl⟩

theorem angularGlobal_measure_growth_unscale {M P:Set V}{c κ t:ℝ}(hc:0<c)
    (hRow:∀ x s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ∀ x s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal ((κ/c)*s^n):=by
  intro x s hs ht
  have h:=hRow x s hs ht
  rw [Measure.restrict_smul,Measure.smul_apply] at h
  have he:ENNReal.ofReal c*ENNReal.ofReal ((κ/c)*s^n)=ENNReal.ofReal (κ*s^n):=by
    rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne'] <;> ring
  rw [←he] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h

/-- Physical tangential contribution for an arbitrary Lipschitz charge's
literal intrinsic derivative, without a smooth representative assumption. -/
theorem angularGlobal_lip_tangent_pair {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContinuousOn G M)(hGm:Measurable G)
    {d:V→V}(hd:Measurable d){D₀:ℝ}(hD₀:0≤D₀)(hdB:∀ᵐ y∂surfaceMeasure M,‖d y‖≤D₀)
    (hdt:∀x∈M,surfaceTangent M x (d x)=d x)
    (hP:MeasurableSet P)
    (hSupport:∀ᵐ y∂surfaceMeasure M,y∉P→G y=0∧d y=0)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let μ:=ENNReal.ofReal c•surfaceMeasure M
    let E:=(∫y,‖G y‖^2∂μ)+(∫y,‖d y‖^2∂μ)
    let T:=fun x=>c•surfaceTangent M x (actualCompactLipTangent M weight t k G d x)
    Integrable (fun x=>⟪d x,T x⟫_ℝ) μ ∧
    |∫x,⟪d x,T x⟫_ℝ∂μ|≤
      Real.sqrt 2 * ((3*(n:ℝ)+3)*2*(2:ℝ)^(n-1)+3*4*(2:ℝ)^(n-1))*D*κ*t*E:=by
  dsimp only
  let μ:Measure V:=ENNReal.ofReal c•surfaceMeasure M
  let ν:=μ.restrict P
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  let T₀(x:V):V:=c•actualCompactLipTangent M weight t k G d x
  let Z:=profileZeroPrimalScaled M P c weight t k G
  let F:=profileFullPrimalScaled M P c weight t k d
  have hMμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hSupp:∀ᵐ y∂μ,y∉P→G y=0∧d y=0:=Measure.ae_smul_measure hSupport _
  have hR₀:=angularGlobal_measure_growth_unscale hc hRow
  have hEq:T₀=ᵐ[ν]fun x=>Z x-F x:=by
    filter_upwards [ae_restrict_of_ae hMμ] with x hx
    have h:=actualCompactLipTangent_exact_signed hM hn hw ht htπ hD (div_nonneg hκ hc.le)
      hI hK x (hM.2.2.1 x hx) hG hd hD₀ hdB hP hSupport (fun s hs hst=>hR₀ x s hs (hst.trans (by linarith)))
    dsimp [T₀,Z,F,profileZeroPrimalScaled,profileFullPrimalScaled]
    rw [h,smul_sub]
    simp only [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le]
  obtain ⟨hZi,hZb⟩:=profileZeroPrimalScaled_schur_real hM hn hc hw ht htπ hD hκ hκ hI hK
    hG (fun x s hs hst=>hRow x s hs (hst.trans (by linarith))) (fun x s hs hst=>hRow x s hs (hst.trans (by linarith)))
  obtain ⟨hFi,hFb⟩:=profileFullPrimalScaled_schur_bounded hM hn hc hw ht htπ hD hκ hκ hI hK hd ⟨D₀,hD₀,hdB⟩ hRow hRow
  have hZm:=profileZeroPrimalScaled_measurable hM (P:=P) (c:=c) hw ht htπ hI hG
  have hFm:=profileFullPrimalScaled_measurable_bounded hM (P:=P) (c:=c) hw ht htπ hI hd
  have hTm:AEStronglyMeasurable T₀ ν:=(hZm.sub hFm).aestronglyMeasurable.congr hEq.symm
  have hTi:Integrable (fun x=>‖T₀ x‖^2) ν:=by
    apply ((hZi.add hFi).const_mul 2).mono' (hTm.norm.pow 2)
    filter_upwards [hEq] with x hx
    change ‖‖T₀ x‖^2‖≤2*(‖Z x‖^2+‖F x‖^2)
    rw [Real.norm_of_nonneg (sq_nonneg _),hx]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    change _≤2*(‖Z x‖^2+‖F x‖^2)
    nlinarith only [sq_nonneg (‖Z x‖-‖F x‖)]
  have hGint:Integrable (fun x=>‖G x‖^2) μ:=
    (surface_integrable_of_continuousOn hM (hG.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top
  have hdi:Integrable (fun x=>‖d x‖^2) μ:=by
    apply (integrable_const (D₀^2)).mono' (hd.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [Measure.ae_smul_measure hdB (ENNReal.ofReal c)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hGpart:(∫x,‖G x‖^2∂ν)≤∫x,‖G x‖^2∂μ:=setIntegral_le_integral hGint (ae_of_all _ fun _=>sq_nonneg _)
  have hdpart:(∫x,‖d x‖^2∂ν)≤∫x,‖d x‖^2∂μ:=setIntegral_le_integral hdi (ae_of_all _ fun _=>sq_nonneg _)
  let B₁:ℝ:=(3*(n:ℝ)+3)*2*(2:ℝ)^(n-1)*D*κ*t
  let B₂:ℝ:=3*4*(2:ℝ)^(n-1)*D*κ*t
  let E:ℝ:=(∫y,‖G y‖^2∂μ)+(∫y,‖d y‖^2∂μ)
  have hE:0≤E:=add_nonneg (integral_nonneg fun _=>sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
  have hTbound:(∫x,‖T₀ x‖^2∂ν)≤(Real.sqrt 2*(B₁+B₂))^2*E:=by
    calc
      _≤∫x,2*(‖Z x‖^2+‖F x‖^2)∂ν:=by
        apply integral_mono_ae hTi ((hZi.add hFi).const_mul 2)
        filter_upwards [hEq] with x hx
        change ‖T₀ x‖^2≤2*(‖Z x‖^2+‖F x‖^2)
        rw [hx]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        nlinarith only [sq_nonneg (‖Z x‖-‖F x‖)]
      _=2*((∫x,‖Z x‖^2∂ν)+(∫x,‖F x‖^2∂ν)):=by rw [integral_const_mul,integral_add hZi hFi]
      _≤2*(B₁^2*(∫x,‖G x‖^2∂μ)+B₂^2*(∫x,‖d x‖^2∂μ)):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · refine hZb.trans ?_
          convert mul_le_mul_of_nonneg_left hGpart (sq_nonneg B₁) using 1 <;> dsimp[B₁] <;> ring
        · refine hFb.trans ?_
          convert mul_le_mul_of_nonneg_left hdpart (sq_nonneg B₂) using 1 <;> dsimp[B₂] <;> ring
      _≤_:=by
        change 2*(B₁^2*(∫x,‖G x‖^2∂μ)+B₂^2*(∫x,‖d x‖^2∂μ))≤_
        rw [show (Real.sqrt 2*(B₁+B₂))^2=2*(B₁+B₂)^2 by
          rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]]
        have hG0:0≤∫x,‖G x‖^2∂μ:=integral_nonneg fun _=>sq_nonneg _
        have hd0:0≤∫x,‖d x‖^2∂μ:=integral_nonneg fun _=>sq_nonneg _
        have h1:0≤B₁:=by dsimp[B₁];positivity
        have h2:0≤B₂:=by dsimp[B₂];positivity
        dsimp[E]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
        calc
          _≤(B₁+B₂)^2*(∫x,‖G x‖^2∂μ)+(B₁+B₂)^2*(∫x,‖d x‖^2∂μ):=
            add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 (le_add_of_nonneg_right h2) 2) hG0)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 (le_add_of_nonneg_left h1) 2) hd0)
          _=_:=by simp only [Real.norm_eq_abs];ring
  have hdp:MemLp d 2 ν:=(memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr hdi.restrict
  have hTp:MemLp T₀ 2 ν:=(memLp_two_iff_integrable_sq_norm hTm).mpr hTi
  have hPair:=increment_memLp_inner_integrable hdp hTp
  let T(x:V):V:=c•surfaceTangent M x (actualCompactLipTangent M weight t k G d x)
  have hePair:(fun x=>⟪d x,T x⟫_ℝ)=ᵐ[μ](fun x=>⟪d x,T₀ x⟫_ℝ):=by
    filter_upwards [hMμ] with x hx
    rw [real_inner_smul_right,real_inner_smul_right,←projectedRegular_surfaceTangent_self_adjoint hM hx,hdt x hx]
  have hRes:(∫x,⟪d x,T₀ x⟫_ℝ∂μ)=∫x,⟪d x,T₀ x⟫_ℝ∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [hSupp] with x hx hxP
    rw [(hx hxP).2,inner_zero_left]
  have hFullInt:Integrable (fun x=>⟪d x,T₀ x⟫_ℝ) μ:=by
    apply (integrable_indicator_iff hP).2 hPair |>.congr
    filter_upwards [hSupp] with x hx
    by_cases h:x∈P
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h,(hx h).2]
  refine ⟨hFullInt.congr hePair.symm,?_⟩
  rw [integral_congr_ae hePair,hRes]
  have hCauchy:=increment_majorized_inner (p:=d) (q:=T₀) hdp.norm hTp.norm (C:=1) (by norm_num)
    (ae_of_all _ fun x=>by simp only [one_mul,abs_norm,le_refl])
  rw [one_mul] at hCauchy
  have hdE:(∫x,‖d x‖^2∂ν)≤E:=hdpart.trans (le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _))
  have hB:0≤Real.sqrt 2*(B₁+B₂):=by dsimp[B₁,B₂];positivity
  have hTs:Real.sqrt (∫x,‖T₀ x‖^2∂ν)≤(Real.sqrt 2*(B₁+B₂))*Real.sqrt E:=by
    refine (Real.sqrt_le_sqrt hTbound).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB]
  refine hCauchy.trans ((mul_le_mul (Real.sqrt_le_sqrt hdE) hTs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [←mul_assoc,mul_comm (Real.sqrt E),mul_assoc,Real.mul_self_sqrt hE]
  dsimp[B₁,B₂,E]
  ring

end YauGap.Rotation
