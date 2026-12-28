module
public import YauGap.Rotation.ContactTraceLocal

/-! Exact area transfer from one genuine chart to ambient surface
integrals for the intrinsic weighted-distance weak inequality. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O:Set (E n)} {X:E n→E (n+2)} {R:Set (E (n+2))}

def weightedLogDistance (M:Set (E (n+2))) (v:E (n+2)→ℝ) (L:ℝ) (x:E (n+2)):ℝ:=
  Real.log (Contacts.distance M v L x)

def contactSurfaceFlux (M:Set (E (n+2))) (u ψ:E (n+2)→ℝ) (x:E (n+2)):ℝ:=
  ⟪intrinsicTraceGradient M u x,intrinsicTraceGradient M ψ x⟫_ℝ

def contactSurfaceRHS (M:Set (E (n+2))) (u ψ:E (n+2)→ℝ) (L C₃:ℝ) (x:E (n+2)):ℝ:=
  ψ x*(1+2*L*C₃-Contacts.contactCoercivity n L*‖intrinsicTraceGradient M u x‖^2)

theorem intrinsicTraceGradient_off_support (hM:Hypersurface M) {ψ:E (n+2)→ℝ} {x:E (n+2)}
    (hx:x∉tsupport ψ) : intrinsicTraceGradient M ψ x=0 := by
  by_cases hm:x∈M
  · obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hm
    rw [intrinsicTraceGradient_eq_chart hX ha]
    have h0:ψ=ᶠ[𝓝 (X a)]fun _=>0:=notMem_tsupport_iff_eventuallyEq.mp hx
    have hEq:(ψ∘X)=ᶠ[𝓝 a](fun _=>0):=
      ((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).continuousAt.tendsto.eventually h0)
    have hD:fderiv ℝ (ψ∘X) a=0:=hEq.fderiv_eq.trans (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) (x:=a)).fderiv
    simp [chartGradAlong,chartGradCoeffs,hD,Matrix.mulVec,dotProduct]
  · exact intrinsicTraceGradient_zero_off hm

theorem pullTest_tsupport_preimage (hX:Patch M O X) {ψ:E (n+2)→ℝ}
    (hs:tsupport (Green.pullTest O X ψ)⊆O):
    ∀ a∈tsupport (Green.pullTest O X ψ),X a∈M∩tsupport ψ := by
  intro a ha
  refine ⟨Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨a,hs ha,rfl⟩,?_⟩
  by_contra! hn
  have h0:ψ=ᶠ[𝓝 (X a)]fun _=>0:=notMem_tsupport_iff_eventuallyEq.mp hn
  have hEq:(ψ∘X)=ᶠ[𝓝 a](fun _=>0):=
    ((hX.2.1.contDiffAt (hX.1.mem_nhds (hs ha))).continuousAt.tendsto.eventually h0)
  exact (notMem_tsupport_iff_eventuallyEq.mpr ((Green.pullTest_eventually hX (hs ha) ψ).trans hEq)) ha

theorem chart_preimage_open (hX:Patch M O X) (hR:IsOpen R) :
    IsOpen (O∩X ⁻¹' R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hxO,hxR⟩
  exact inter_mem (hX.1.mem_nhds hxO)
      ((hX.2.1.contDiffAt (hX.1.mem_nhds hxO)).continuousAt.tendsto (hR.mem_nhds hxR))

theorem surface_integrable_chart_iff (hX:Patch M O X) {f:E (n+2)→ℝ} (hf:Measurable f) :
    IntegrableOn f (X '' O) (surfaceMeasure M) ↔
      IntegrableOn (fun x=>Area.jacobian X x*f (X x)) O := by
  rw [IntegrableOn,Area.surfaceMeasure_chart hX hX.1.measurableSet (Subset.rfl:O⊆O)]
  rw [integrable_map_measure hf.aestronglyMeasurable (Area.aemeasurable_chart (Area.regular_of_patch hX) hX.1.measurableSet (Subset.rfl:O⊆O))]
  unfold Area.chartMeasure
  have hJ:AEMeasurable (fun x=>ENNReal.ofReal (Area.jacobian X x)) (volume.restrict O):=
    (Area.continuousOn_jacobian (Area.regular_of_patch hX)).aemeasurable hX.1.measurableSet |>.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hJ (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,Area.jacobian,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul,IntegrableOn]

theorem contactGlobal_singleChart (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hX:Patch M' O X) (hR:IsOpen R)
    (hD:∀ a∈M'∩R,0<Contacts.distance M v L a)
    (hContacts:∀ x∈M'∩R,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    {ψ:E (n+2)→ℝ} {Kψ:ℝ≥0} (hψ:LipschitzWith Kψ ψ)
    (hs:M'∩tsupport ψ⊆X '' O) (hSR:M'∩tsupport ψ⊆R) (hψ0:∀ x,0≤ψ x) :
    let U:=weightedLogDistance M v L
    Integrable (contactSurfaceFlux M' U ψ) (surfaceMeasure M') ∧
    Integrable (contactSurfaceRHS M' U ψ L C₃) (surfaceMeasure M') ∧
    -(∫ x,contactSurfaceFlux M' U ψ x ∂surfaceMeasure M')≤
        ∫ x,contactSurfaceRHS M' U ψ L C₃ x ∂surfaceMeasure M' := by
  let U:=weightedLogDistance M v L
  let W:=O∩X ⁻¹' R
  let f:=Green.pullTest O X ψ
  let u:=contactChartLog M v L X
  let P:=contactSurfaceFlux M' U ψ
  let Q:=contactSurfaceRHS M' U ψ L C₃
  obtain ⟨hc,hSO⟩:=Green.pullTest_compact hX hM'.1 hs
  obtain ⟨K,hf⟩:=pullTest_lipschitz hX hψ hc hSO
  have hSW:tsupport f⊆W:=fun a ha=>⟨hSO ha,hSR (pullTest_tsupport_preimage hX hSO a ha)⟩
  have hW:IsOpen W:=chart_preimage_open hX hR
  have hD' (a:E n) (ha:a∈W):0<Contacts.distance M v L (X a):=
    hD _ ⟨Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨a,ha.1,rfl⟩,ha.2⟩
  have hContact' (a:E n) (ha:a∈W):∃ y∈M,1/4<v y ∧
       Contacts.distance M v L (X a)=Contacts.cost v L (X a) y ∧ dist (X a) y≤1:=
    hContacts _ ⟨Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨a,ha.1,rfl⟩,ha.2⟩
  have hf0:∀ a,0≤f a:=fun a=>by
    by_cases h:a∈O
    · change 0≤O.indicator (ψ∘X) a
      rw [indicator_of_mem h]
      exact hψ0 (X a)
    · rw [show f a=0 from indicator_of_notMem h _]
  have H:=contactChartWeak_lipschitz hM hM' hn hv hBounds hne hL hC hSmooth hLap hX inter_subset_left hW
    hD' hContact' hf hc hSW hf0
  have hLoc:=contactChartLog_locallyLipschitz hM.1 hv hne hL.le hX (show W⊆O from inter_subset_left) hD'
  obtain ⟨Ku,g,hg,he⟩:=locallyLipschitz_compact_extension hW hLoc hc.isCompact hSW
  have hF:=chartFlux_integrable_lipschitz hX hf hc hSO hg
  have hE:=chartWeightedEnergy_integrable hX hf.continuous hc hSO hg
  have hT:Integrable (fun x=>f x*Area.jacobian X x):=by
    apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx:x∈tsupport f
    · exact hf.continuous.continuousAt.mul (Green.smooth_jacobian hX (hSO hx)).continuousAt
    · have hh:∀ᶠ y in 𝓝 x,y∉tsupport f:=(isClosed_tsupport f).isOpen_compl.mem_nhds hx
      have hEq:(fun x=>f x*Area.jacobian X x)=ᶠ[𝓝 x](fun _=>0):=hh.mono fun y hy=>by
        have hz:f y=0:=notMem_support.mp fun h=>hy (subset_tsupport _ h)
        simp [hz]
      exact continuousAt_const.congr_of_eventuallyEq hEq
  have hRHS:Integrable (contactChartRHS X g f L C₃):=by
    have hEq:contactChartRHS X g f L C₃=(fun x=>(1+2*L*C₃)*(f x*Area.jacobian X x))-
        (fun x=>Contacts.contactCoercivity n L*(f x*Area.jacobian X x*Contacts.contactGradientSq X x g)):=by
      funext x
      unfold contactChartRHS
      change _=(1+2*L*C₃)*(f x*Area.jacobian X x)-Contacts.contactCoercivity n L*(f x*Area.jacobian X x*Contacts.contactGradientSq X x g)
      ring
    rw [hEq]
    exact (hT.const_mul _).sub (hE.const_mul _)
  have hF':Integrable (metricFlux (chartMetricDensity X) f u):=metricFlux_local_eq he ▸ hF
  have hR':Integrable (contactChartRHS X u f L C₃):=contactChartRHS_local_eq he L C₃ ▸ hRHS
  have heF (x:E n) (hx:x∈O):metricFlux (chartMetricDensity X) f u x=Area.jacobian X x*P (X x):=by
    have hd: fderiv ℝ f x=fderiv ℝ (ψ∘X) x:=(Green.pullTest_eventually hX hx ψ).fderiv_eq
    have hEq:metricFlux (chartMetricDensity X) f u x=metricFlux (chartMetricDensity X) (ψ∘X) (U∘X) x:=by
      unfold metricFlux coordD
      rw [hd]
      rfl
    rw [hEq]
    exact intrinsicTraceGradient_flux_chart hX hx
  have heQ (x:E n) (hx:x∈O):contactChartRHS X u f L C₃ x=Area.jacobian X x*Q (X x):=by
    have heψ:f x=ψ (X x):=indicator_of_mem hx _
    unfold contactChartRHS Q contactSurfaceRHS
    rw [heψ,intrinsicTraceGradient_sq_chart hX hx]
    rw [show u=U∘X from rfl]
    change _=_
    ring
  have hIn:Continuous (fun z:(E (n+2))×(E (n+2))=>⟪z.1,z.2⟫_ℝ):=continuous_fst.inner continuous_snd
  have hPm:Measurable P:=hIn.measurable.comp ((intrinsicTraceGradient_measurable hM' U).prodMk (intrinsicTraceGradient_measurable hM' ψ))
  have hQm:Measurable Q:=hψ.continuous.measurable.mul (measurable_const.sub
    (measurable_const.mul ((intrinsicTraceGradient_measurable hM' U).norm.pow_const 2)))
  have hPi:IntegrableOn P (X '' O) (surfaceMeasure M'):=(surface_integrable_chart_iff hX hPm).mpr
    ((hF'.integrableOn (s:=O)).congr_fun heF hX.1.measurableSet)
  have hQi:IntegrableOn Q (X '' O) (surfaceMeasure M'):=(surface_integrable_chart_iff hX hQm).mpr
    ((hR'.integrableOn (s:=O)).congr_fun heQ hX.1.measurableSet)
  have hP0:∀ᵐ x ∂surfaceMeasure M',x∉X '' O→P x=0:=by
    filter_upwards [ae_restrict_mem (μ:=μHE[n]) hM'.1.measurableSet] with x hx hm
    have hxt:x∉tsupport ψ:=fun ht=>hm (hs ⟨hx,ht⟩)
    simp [P,contactSurfaceFlux,intrinsicTraceGradient_off_support hM' hxt]
  have hQ0:∀ᵐ x ∂surfaceMeasure M',x∉X '' O→Q x=0:=by
    filter_upwards [ae_restrict_mem (μ:=μHE[n]) hM'.1.measurableSet] with x hx hm
    have hxt:x∉tsupport ψ:=fun ht=>hm (hs ⟨hx,ht⟩)
    have h0:ψ x=0:=notMem_support.mp fun h=>hxt (subset_tsupport _ h)
    simp [Q,contactSurfaceRHS,h0]
  have hF0 (x:E n) (hx:x∉O):metricFlux (chartMetricDensity X) f u x=0:=by
    have h0:fderiv ℝ f x=0:=fderiv_of_notMem_tsupport ℝ (fun h=>hx (hSO h))
    simp [metricFlux,coordD,h0]
  have hR0 (x:E n) (hx:x∉O):contactChartRHS X u f L C₃ x=0:=by
    have h0:f x=0:=indicator_of_notMem hx _
    simp [contactChartRHS,h0]
  refine ⟨hPi.integrable_of_ae_notMem_eq_zero hP0,hQi.integrable_of_ae_notMem_eq_zero hQ0,?_⟩
  change -(∫ x,P x ∂surfaceMeasure M')≤∫ x,Q x ∂surfaceMeasure M'
  rw [←setIntegral_eq_integral_of_ae_compl_eq_zero hP0,←setIntegral_eq_integral_of_ae_compl_eq_zero hQ0,
    Area.integral_surface_chart hX hX.1.measurableSet (Subset.rfl : O⊆O) hPi.aestronglyMeasurable,
    Area.integral_surface_chart hX hX.1.measurableSet (Subset.rfl : O⊆O) hQi.aestronglyMeasurable]
  have hFI:(∫ x in O,Real.sqrt (metric X x).det*P (X x))=∫ x,metricFlux (chartMetricDensity X) f u x:=by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
    apply setIntegral_congr_fun hX.1.measurableSet
    intro x hx
    exact (heF x hx).symm
  have hQI:(∫ x in O,Real.sqrt (metric X x).det*Q (X x))=∫ x,contactChartRHS X u f L C₃ x:=by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hR0]
    apply setIntegral_congr_fun hX.1.measurableSet
    intro x hx
    exact (heQ x hx).symm
  rw [hFI,hQI]
  exact H

end YauGap.Rotation
