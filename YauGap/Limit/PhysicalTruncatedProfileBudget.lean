module
public import YauGap.Limit.PhysicalProfileBudget
@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation YauGap.Normal
variable {n:ℕ}
/-- Literal §6.4 profile cost controlled by the actual value-band
surface energy, spherical bulk-band gradient and 3/2 tail. -/
theorem PhysicalNormalSequence.profileCost_le_truncated_bands (P:PhysicalNormalSequence n)
    {D:ℝ}(hD:0≤D)(hDeriv:∀v,|deriv physicalBandProfile v|≤D)(i:ℕ):
    P.profileCost physicalBandProfile i ≤
      D^2*(P.σ i*(∫ q in {q|(P.B i).value q.val∈Icc (1/4:ℝ) 4},
        ‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘(P.B i).chambers) q.val‖^2
          ∂samplingSphereVolume (F:=E (n+2)) (n+1)))+
      16*(∫ q in {q|1/4≤|P.f i q|},|P.f i q|^(3/2:ℝ)∂P.area i)+
      D^2*(∫ q in {q|P.f i q∈Icc (1/4:ℝ) 4},‖surfaceGradient (P.M i) (P.f i) q‖^2∂P.area i):=by
  let ζ:=physicalBandProfile
  let S:=sphere (0:E (n+2)) 1
  let ν:=samplingSphereVolume (F:=E (n+2)) (n+1)
  let μ:=volumeSphereTraceMeasure (P.M i) (ENNReal.ofReal (P.κ i))
  let B:Bool→E (n+2)→ℝ:=(P.B i).chambers
  let Z:Bool→E (n+2)→ℝ:=fun s=>ζ∘B s
  let U: Set S:={q|(P.B i).value q.val∈Icc (1/4:ℝ) 4}
  let F: Set (E (n+2)):={q|P.f i q∈Icc (1/4:ℝ) 4}
  letI:IsFiniteMeasure (P.area i):=P.area_finite i
  have hZ (s:Bool):ContDiff ℝ ∞ (Z s):=physicalBandProfile_smooth.comp ((P.B i).smooth s)
  have hU:MeasurableSet U:=isClosed_Icc.measurableSet.preimage
    ((P.B i).measurable_value.comp measurable_subtypeVal)
  have hF:MeasurableSet F:=isClosed_Icc.measurableSet.preimage (P.hf i).continuous.measurable
  have hBulk:
      (∫ q:S,‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘Z) q.val‖^2∂ν)≤
        D^2*(∫ q in U,‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘B) q.val‖^2∂ν):=by
    rw[←integral_const_mul,←integral_indicator hU]
    have hI:=integrable_glued_roundGradient_sq_subtype (P.hM i) (P.hc i) Z hZ
    have hJ:=(integrable_glued_roundGradient_sq_subtype (P.hM i) (P.hc i) B (P.B i).smooth
      ).const_mul (D^2)
    apply integral_mono hI (hJ.indicator hU)
    intro q
    change ‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘Z) q.val‖^2≤_
    rw[show Z=(fun s=>ζ∘B s) by rfl,glued_profile_roundGradient B (P.B i).smooth ζ physicalBandProfile_smooth,norm_smul,Real.norm_eq_abs,mul_pow]
    by_cases hq:q∈U
    · rw[indicator_of_mem hq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hDeriv _) _) (sq_nonneg _)
    · have hz:deriv ζ (glueSphereRegions (P.M i) (P.c i) B q.val)=0:=physicalBandProfile_deriv_zero hq
      rw[indicator_of_notMem hq,hz,abs_zero,zero_pow (by norm_num:2≠0),zero_mul]
  have hAreaAE:∀ᵐ q ∂P.area i,q∈P.M i:=
    Measure.ae_smul_measure (ae_restrict_mem (P.hM i).1.measurableSet) _
  have hGrad:
      (∫ q,‖surfaceGradient (P.M i) (Z true) q‖^2∂P.area i)≤
        D^2*(∫ q in F,‖surfaceGradient (P.M i) (P.f i) q‖^2∂P.area i):=by
    rw[←integral_const_mul,←integral_indicator hF]
    have hI:Integrable (fun q=>‖surfaceGradient (P.M i) (Z true) q‖^2) (P.area i):=
      (integrable_surfaceGradient_sq (P.hM i) ((hZ true).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
    have hJ:Integrable (fun q=>D^2*‖surfaceGradient (P.M i) (P.f i) q‖^2) (P.area i):=
      ((integrable_surfaceGradient_sq (P.hM i) ((P.hf i).of_le (by simp))).smul_measure
        ENNReal.ofReal_ne_top).const_mul _
    have hSame:EqOn (Z true) (ζ∘P.f i) (P.M i):=fun q hq=>
      congrArg ζ ((P.B i).eqOn_chambers true hq)
    have hGradEq:=surfaceGradient_congr (P.hM i).2.2.2.1 ((hZ true).differentiable (by simp))
      ((physicalBandProfile_smooth.comp (P.hf i)).differentiable (by simp)) hSame
    apply integral_mono_ae hI (hJ.indicator hF)
    filter_upwards[hAreaAE] with q hq
    rw[hGradEq hq,surfaceGradient_volume_comp_scalar ζ (P.f i) q
      (physicalBandProfile_smooth.differentiable (by simp) _) ((P.hf i).differentiable (by simp) _),
      norm_smul,Real.norm_eq_abs,mul_pow]
    by_cases hqF:q∈F
    · rw[indicator_of_mem hqF]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hDeriv _) _) (sq_nonneg _)
    · have hz:deriv ζ (P.f i q)=0:=physicalBandProfile_deriv_zero hqF
      rw[indicator_of_notMem hqF,hz,abs_zero,zero_pow (by norm_num:2≠0),zero_mul]
  have hMass:
      (∫ q:S,(glueSphereRegions (P.M i) (P.c i) Z q.val)^2∂μ)≤
        16*(∫ q in {q|1/4≤|P.f i q|},|P.f i q|^(3/2:ℝ)∂P.area i):=by
    have hMap:μ.map Subtype.val=P.area i:=map_volumeSphereTraceMeasure (P.hM i) _
    let e:=MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet :
      MeasurableSet S)
    have hIE:=e.integral_map (μ:=μ) (g:=fun q:E (n+2)=>(glueSphereRegions (P.M i) (P.c i) Z q)^2)
    rw[hMap] at hIE
    rw[←hIE]
    have hTrace:(fun q=>(glueSphereRegions (P.M i) (P.c i) Z q)^2)=ᵐ[P.area i]
        (fun q=>ζ (P.f i q)^2):=by
      filter_upwards[hAreaAE] with q hq
      rw[P.profile_glue ζ i q,(P.B i).eqOn_value hq]
    let A:Set (E (n+2)):={q|1/4≤|P.f i q|}
    have hAmeas:MeasurableSet A:=measurableSet_le measurable_const (P.hf i).continuous.abs.measurable
    rw[integral_congr_ae hTrace,←integral_const_mul,←integral_indicator hAmeas]
    have hA:Integrable (fun q=>ζ (P.f i q)^2) (P.area i):=
      (surface_integrable_of_continuousOn (P.hM i) ((physicalBandProfile_smooth.continuous.comp
        (P.hf i).continuous).pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
    have hB:Integrable (fun q=>|P.f i q|^(3/2:ℝ)) (P.area i):=
      (surface_integrable_of_continuousOn (P.hM i) ((P.hf i).continuous.abs.rpow_const
        (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
    apply integral_mono hA ((hB.const_mul _).indicator hAmeas)
    intro q
    by_cases hq:q∈A
    · rw[indicator_of_mem hq]
      exact physicalBandProfile_sq_le _
    · rw[indicator_of_notMem hq]
      have hf:P.f i q∉Icc (1/4:ℝ) 4:=by
        intro H
        apply hq
        change 1/4≤|P.f i q|
        rw[abs_of_nonneg (by linarith[H.1])]
        exact H.1
      have hzero:ζ (P.f i q)=0:=image_eq_zero_of_notMem_tsupport (fun h=>hf (physicalBandProfile_tsupport h))
      change ζ (P.f i q)^2≤0
      rw[hzero,zero_pow (by norm_num:2≠0)]
  have hBulk' := mul_le_mul_of_nonneg_left hBulk (P.hσ i).le
  change P.σ i*(∫ q:S,‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘Z) q.val‖^2∂ν)+
      (∫ q:S,(glueSphereRegions (P.M i) (P.c i) Z q.val)^2∂μ)+
      (∫ q,‖surfaceGradient (P.M i) (Z true) q‖^2∂P.area i)≤_
  exact (add_le_add (add_le_add hBulk' hMass) hGrad).trans_eq (by ring)

end YauGap.Limit
