module

public import YauGap.Limit.PhysicalRetainedRadius
public import YauGap.Normal.Monotone
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation YauGap.Normal

/-- A concrete fixed smooth positive-band profile, one on [1/2,3],
with support strictly contained in a larger positive compact band. -/
def physicalBandBump : ContDiffBump (7/4:ℝ):=
  ⟨5/4,3/2,by norm_num,by norm_num⟩

def physicalBandProfile : ℝ→ℝ:=physicalBandBump

theorem physicalBandProfile_smooth:ContDiff ℝ ∞ physicalBandProfile:=physicalBandBump.contDiff

theorem physicalBandProfile_one {v:ℝ}(hv:v∈Icc (1/2:ℝ) 3):physicalBandProfile v=1:=by
  apply physicalBandBump.one_of_mem_closedBall
  rw[mem_closedBall,Real.dist_eq]
  change |v-7/4|≤5/4
  exact abs_le.mpr ⟨by linarith[hv.1],by linarith[hv.2]⟩

theorem physicalBandProfile_range (v:ℝ):physicalBandProfile v∈Icc (0:ℝ) 1:=
  ⟨physicalBandBump.nonneg,physicalBandBump.le_one⟩

theorem physicalBandProfile_tsupport:
    tsupport physicalBandProfile⊆Icc (1/4:ℝ) 4:=by
  change tsupport (physicalBandBump:ℝ→ℝ)⊆_
  rw[physicalBandBump.tsupport_eq]
  intro v hv
  rw[mem_closedBall,Real.dist_eq] at hv
  change |v-7/4|≤3/2 at hv
  obtain ⟨hl,hu⟩:=abs_le.mp hv
  exact ⟨by linarith,by linarith⟩

theorem physicalBandProfile_deriv_zero {v:ℝ}(hv:v∉Icc (1/4:ℝ) 4):
    deriv physicalBandProfile v=0:=
  deriv_of_notMem_tsupport (fun h=>hv (physicalBandProfile_tsupport h))

theorem physicalBandProfile_sq_le (v:ℝ):
    physicalBandProfile v^2≤16*|v|^(3/2:ℝ):=by
  by_cases hv:v∈Icc (1/4:ℝ) 4
  · have hV:0≤v:=by linarith[hv.1]
    have hA:(1/4:ℝ)^(3/2:ℝ)≤v^(3/2:ℝ):=
      Real.rpow_le_rpow (by norm_num) hv.1 (by norm_num)
    have hB:(1/4:ℝ)^(3/2:ℝ)=1/8:=by
      rw[show (3/2:ℝ)=3*(1/2) by ring,Real.rpow_mul (by norm_num : (0:ℝ)≤1/4)]
      rw[←Real.sqrt_eq_rpow,←Real.sqrt_sq (show 0≤(1/8:ℝ) by norm_num)]
      norm_num
    rw[abs_of_nonneg hV,hB] at *
    have hP:=physicalBandProfile_range v
    nlinarith [hP.1,hP.2,mul_nonneg hP.1 (sub_nonneg.mpr hP.2)]
  · have hZ:physicalBandProfile v=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hv (physicalBandProfile_tsupport h))
    rw[hZ,zero_pow (by norm_num:2≠0)]
    positivity

theorem physicalBandProfile_deriv_bound:
    ∃D:ℝ,0≤D∧∀v,|deriv physicalBandProfile v|≤D:=by
  have hC:Continuous (deriv physicalBandProfile):=
    (physicalBandProfile_smooth.of_le (by simp) : ContDiff ℝ 1 physicalBandProfile).continuous_deriv (by norm_num)
  have hK:HasCompactSupport physicalBandProfile:=physicalBandBump.hasCompactSupport
  obtain ⟨D,hD⟩:=((hK.deriv).image hC.abs).bddAbove
  refine ⟨max D 0,le_max_right _ _,fun v=>?_⟩
  by_cases hv:v∈tsupport (deriv physicalBandProfile)
  · exact (hD ⟨v,hv,rfl⟩).trans (le_max_left _ _)
  · rw[image_eq_zero_of_notMem_tsupport hv,abs_zero]
    exact le_max_right _ _

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Actual smooth chamber squared gradients are integrable on the
actual spherical volume, including their common trace interface. -/
theorem integrable_glued_roundGradient_sq (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s)):
    Integrable (fun q=>‖glueSphereRegions M c (roundGradient∘B) q‖^2) (sphereVolume n):=by
  rw[←sphereVolume_eq_twoSided hM]
  have H:=integrableOn_glueSphereRegions
    (B:=fun s q=>‖roundGradient (B s) q‖^2) hM hc
    (fun s q _=>((contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt
      ).continuousAt.norm.pow 2).continuousWithinAt)
  apply H.congr_fun _ (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  intro q hq
  unfold glueSphereRegions
  by_cases h:q∈region M c false<;>simp[h]

theorem integrable_glued_roundGradient_sq_subtype (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s)):
    Integrable (fun q:sphere (0:E (n+2)) 1=>‖glueSphereRegions M c (roundGradient∘B) q.val‖^2)
      (samplingSphereVolume (n+1)):=by
  let e:=MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet :
    MeasurableSet (sphere (0:E (n+2)) 1))
  change Integrable ((fun q:E (n+2)=>‖glueSphereRegions M c (roundGradient∘B) q‖^2) ∘ Subtype.val) _
  apply e.integrable_map_iff.mp
  rw[map_samplingSphereVolume,←Spectral.bessel_trace_sphere_volume_eq]
  exact integrable_glued_roundGradient_sq hM hc B hB

/-- Profile derivative is the real one-sided spherical gradient chain
rule, also valid at points assigned to either branch. -/
theorem glued_profile_roundGradient (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))
    (ζ:ℝ→ℝ)(hζ:ContDiff ℝ ∞ ζ)(q:E (n+2)):
    glueSphereRegions M c (roundGradient∘(fun s=>ζ∘B s)) q=
      deriv ζ (glueSphereRegions M c B q) • glueSphereRegions M c (roundGradient∘B) q:=by
  unfold glueSphereRegions
  by_cases h:q∈region M c false
  · simp only[piecewise_eq_of_mem _ _ _ h,Function.comp_apply]
    exact roundGradient_comp (hζ.differentiable (by simp)) ((hB false).differentiable (by simp)) q
  · simp only[piecewise_eq_of_notMem _ _ _ h,Function.comp_apply]
    exact roundGradient_comp (hζ.differentiable (by simp)) ((hB true).differentiable (by simp)) q

/-- Literal §6.4 profile cost controlled by the actual value-band
surface energy, spherical bulk-band gradient and 3/2 tail. -/
theorem PhysicalNormalSequence.profileCost_le_bands (P:PhysicalNormalSequence n)
    {D:ℝ}(hD:0≤D)(hDeriv:∀v,|deriv physicalBandProfile v|≤D)(i:ℕ):
    P.profileCost physicalBandProfile i ≤
      D^2*(P.σ i*(∫ q in {q|(P.B i).value q.val∈Icc (1/4:ℝ) 4},
        ‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘(P.B i).chambers) q.val‖^2
          ∂samplingSphereVolume (F:=E (n+2)) (n+1)))+
      16*(∫ q,|P.f i q|^(3/2:ℝ)∂P.area i)+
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
        16*(∫ q,|P.f i q|^(3/2:ℝ)∂P.area i):=by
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
    rw[integral_congr_ae hTrace,←integral_const_mul]
    have hA:Integrable (fun q=>ζ (P.f i q)^2) (P.area i):=
      (surface_integrable_of_continuousOn (P.hM i) ((physicalBandProfile_smooth.continuous.comp
        (P.hf i).continuous).pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
    have hB:Integrable (fun q=>|P.f i q|^(3/2:ℝ)) (P.area i):=
      (surface_integrable_of_continuousOn (P.hM i) ((P.hf i).continuous.abs.rpow_const
        (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
    exact integral_mono hA (hB.const_mul _) (fun q=>physicalBandProfile_sq_le _)
  have hBulk' := mul_le_mul_of_nonneg_left hBulk (P.hσ i).le
  change P.σ i*(∫ q:S,‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘Z) q.val‖^2∂ν)+
      (∫ q:S,(glueSphereRegions (P.M i) (P.c i) Z q.val)^2∂μ)+
      (∫ q,‖surfaceGradient (P.M i) (Z true) q‖^2∂P.area i)≤_
  exact (add_le_add (add_le_add hBulk' hMass) hGrad).trans_eq (by ring)

end YauGap.Limit
