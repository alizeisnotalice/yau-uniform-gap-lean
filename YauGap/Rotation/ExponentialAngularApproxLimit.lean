module
public import YauGap.Rotation.ExponentialAngularChargeContinuity
public import YauGap.Rotation.ProjectorSmoothing
public import YauGap.Limit.ActualPoissonCanonicalTensor

@[expose] public noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem sharpAngular_signed_pair (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    (w:V)(t:ℝ)(hB:MeasurableSet (shortRotationBall V t))(m:Measure S)[IsFiniteMeasure m]
    {b:S→ℝ}{N:S→V}(hb:Measurable b)(hN:Measurable N)
    {C:ℝ}(hC:0≤C)(hbB:∀x,‖b x‖≤C)(hNu:∀x,‖N x‖=1):
    angularScaleSharpIntegral μ ν w t m b N=
      boundedChargePair m (fun p:S×S=>jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)) b b:=by
  have hI:=angularPairCharge_integrable w m m ν hb hb hN hN hC hbB hbB hNu hNu
  have hD:Measurable (sharpShortHaarDensity (n:=n) μ t):=measurable_const.indicator hB
  have hDcomp:Measurable (fun p:AngularPairDomain a=>sharpShortHaarDensity (n:=n) μ t
      (gaugeRotation a w p.1.1 p.1.2 p.2)):=hD.comp (gaugeRotation_measurable a w)
  have hBound(U:G):‖sharpShortHaarDensity (n:=n) μ t U‖≤((μ (shortRotationBall V t)).toReal)⁻¹:=by
    unfold sharpShortHaarDensity
    by_cases hu:U∈shortRotationBall V t
    · rw [indicator_of_mem hu,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    · rw [indicator_of_notMem hu,norm_zero]
      exact inv_nonneg.mpr ENNReal.toReal_nonneg
  have hProd:Integrable (fun p:AngularPairDomain a=>sharpShortHaarDensity (n:=n) μ t
      (gaugeRotation a w p.1.1 p.1.2 p.2)*angularPairCharge (a:=a) w b b N N p) ((m.prod m).prod ν):=
    hI.bdd_mul hDcomp.aestronglyMeasurable (ae_of_all _ fun p=>hBound _)
  unfold angularScaleSharpIntegral boundedChargePair
  rw [integral_prod _ hProd]
  exact integral_congr_ae (ae_of_all _ fun p=>angularScaleSharpFiber_eq μ ν w t b N p.1 p.2)

section Lp
variable {X:Type*} [MeasurableSpace X] {m:Measure X}[IsFiniteMeasure m]
theorem strongLp_two_norm_integral {u:ℕ→Lp ℝ 2 m}{v:Lp ℝ 2 m}
    (hu:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>∫x,‖u j x-v x‖∂m) atTop (𝓝 0):=by
  have hN(j:ℕ):(∫x,‖u j x-v x‖∂m)≤Real.sqrt (m.real univ)*‖u j-v‖:=by
    have hmem:MemLp (⇑(u j-v)) 2 m:=Lp.memLp _
    have hm:MemLp (fun x=>u j x-v x) 2 m:=MemLp.ae_eq (Lp.coeFn_sub (u j) v) hmem
    have hCS:=integral_norm_le_sqrt_measure_mul_sqrt_energy (m:=m) hm
    have hS:(∫x,‖u j x-v x‖^2∂m)=‖u j-v‖^2:=by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (u j) v] with x hx
      rw [hx,Pi.sub_apply,real_inner_self_eq_norm_sq]
    rw [hS,Real.sqrt_sq (norm_nonneg _)] at hCS
    exact hCS
  have hT:Tendsto (fun j=>Real.sqrt (m.real univ)*‖u j-v‖) atTop (𝓝 0):=by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hu.sub (show Tendsto (fun _:ℕ=>v) atTop (𝓝 v) from tendsto_const_nhds)).norm.const_mul (Real.sqrt (m.real univ))
  exact squeeze_zero (fun _=>integral_nonneg fun _=>norm_nonneg _) hN hT
end Lp

/-- Passage of the complete true sharp angular charge integral along actual
strong physical L² charge approximants. No uniform sup-norm of the approximants
is required. At each fixed t the actual joint Haar fiber is a bounded kernel. -/
theorem actualPoissonAngular_charge_limit {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)
    {d:ℝ}(F:ℕ→YauGap.Limit.ActualSmoothPoissonCharge M c d)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)
    (hconv:Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)))
    (μ:Measure G) {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    (w:V)(t:ℝ)(hB:MeasurableSet (shortRotationBall V t)):
    let m:=sphericalSurfaceMeasure M
    let N:=physicalSurfaceNormal M c
    Tendsto (fun j=>angularScaleSharpIntegral μ ν w t m (fun x:S=>(F j).b x) N) atTop
      (𝓝 (angularScaleSharpIntegral μ ν w t m (fun x:S=>b x) N)):=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  let N:=physicalSurfaceNormal M c
  let K(p:S×S):ℝ:=jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  have hKm:Measurable K:=angularScaleJoint_measurable μ ν w t hB N hNm
  let C:=((μ (shortRotationBall V t)).toReal)⁻¹
  have hC:0≤C:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hKB(p:S×S):‖K p‖≤C:=by
    have h:=jointAngularReceiver_bounds (μ:=μ) (ν:=ν) w hB p.1 p.2 (hNu p.2) (hNu p.1)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  let b₀(x:S):ℝ:=b x
  let bF(j:ℕ)(x:S):ℝ:=(F j).b x
  have bC:Continuous b₀:=hb.continuous.comp continuous_subtypeVal
  have bFC(j:ℕ):Continuous (bF j):=(F j).hb.continuous.comp continuous_subtypeVal
  have hEq₁(j:ℕ):angularScaleSharpIntegral μ ν w t m (bF j) N=boundedChargePair m K (bF j) (bF j):=by
    obtain ⟨B,hB₀,hBf⟩:=continuous_sphere_bounded (bFC j)
    exact sharpAngular_signed_pair μ ν w t hB m (bFC j).measurable hNm hB₀ hBf hNu
  have hEq₂:angularScaleSharpIntegral μ ν w t m b₀ N=boundedChargePair m K b₀ b₀:=by
    obtain ⟨B,hB₀,hBf⟩:=continuous_sphere_bounded bC
    exact sharpAngular_signed_pair μ ν w t hB m bC.measurable hNm hB₀ hBf hNu
  change Tendsto (fun j=>angularScaleSharpIntegral μ ν w t m (bF j) N) atTop (𝓝 (angularScaleSharpIntegral μ ν w t m b₀ N))
  simp_rw [hEq₁,hEq₂]
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hLp:YauGap.Limit.normalizedSurfaceL2 hM (surfaceL2 hM b hb.continuous)=ᵐ[m] b₀:=
    (YauGap.Limit.normalizedSurfaceL2_ae hM _).trans
      (YauGap.Limit.normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
        (surfaceL2_ae hM b hb.continuous))
  have hLpF(j:ℕ):YauGap.Limit.normalizedSurfaceL2 hM ((F j).bL2 hM)=ᵐ[m] bF j:=
    (F j).bNormalized_ae hM
  have ht:=((YauGap.Limit.normalizedSurfaceL2_continuous (H:=ℝ) hM).tendsto _).comp hconv
  have hNorm:=strongLp_two_norm_integral ht
  have hNormeq(j:ℕ):(∫x,‖YauGap.Limit.normalizedSurfaceL2 hM ((F j).bL2 hM) x-
      YauGap.Limit.normalizedSurfaceL2 hM (surfaceL2 hM b hb.continuous) x‖∂m)=
      ∫x,‖bF j x-b₀ x‖∂m:=integral_congr_ae (by
        filter_upwards [hLp,hLpF j] with x h₁ h₂;rw [h₁,h₂])
  have hNorm':Tendsto (fun j=>∫x,‖bF j x-b₀ x‖∂m) atTop (𝓝 0):=
    hNorm.congr hNormeq
  exact boundedChargePair_tendsto hKm hC hKB
    (fun j=>(bFC j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (bC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hNorm'

end YauGap.Rotation
