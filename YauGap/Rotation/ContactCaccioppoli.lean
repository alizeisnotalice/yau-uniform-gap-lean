module
public import YauGap.Rotation.ContactMetricYoung

/-! Actual Caccioppoli estimate with the true weighted distance, actual
weak chart derivative and induced area Jacobian. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O W:Set (E n)} {X:E n→E (n+2)} {u η:E n→ℝ} {Ku Kη:ℝ≥0}

theorem locallyLipschitz_compact_extension {f:E n→ℝ}
    (hW:IsOpen W) (hf:LocallyLipschitzOn W f) {K:Set (E n)}
    (hK:IsCompact K) (hs:K⊆W) :
    ∃ C:ℝ≥0,∃ g:E n→ℝ,LipschitzWith C g ∧ ∀ x∈K,g=ᶠ[𝓝 x]f := by
  obtain ⟨δ,hδ,hδW⟩:=hK.exists_cthickening_subset_open hW hs
  obtain ⟨C,hC⟩:=(hf.mono hδW).exists_lipschitzOnWith_of_compact (hK.cthickening (r:=δ))
  obtain ⟨g,hg,he⟩:=hC.extend_real
  refine ⟨C,g,hg,?_⟩
  intro x hx
  have H:∀ᶠ y in 𝓝 x,y∈ball x δ:=ball_mem_nhds x hδ
  exact H.mono fun y hy=>(he (mem_cthickening_of_dist_le y x δ K hx hy.le)).symm

theorem lipschitz_square_compact (hη:LipschitzWith Kη η) (hc:HasCompactSupport η) :
    ∃ C:ℝ≥0,LipschitzWith C (fun x=>η x^2) := by
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hη.continuous
  let b:ℝ≥0:=⟨max 0 B,le_max_left _ _⟩
  have hb (x:E n):‖η x‖≤(b:ℝ):=(hB x).trans (le_max_right _ _)
  refine ⟨2*b*Kη,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  rw [dist_eq_norm,show η x^2-η y^2=(η x-η y)*(η x+η y) by ring,norm_mul]
  have hxy:‖η x-η y‖≤(Kη:ℝ)*dist x y:=by rw [dist_eq_norm];exact hη.norm_sub_le _ _
  have hsum:‖η x+η y‖≤2*(b:ℝ):=(norm_add_le _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by ring))
  refine (mul_le_mul hxy hsum (norm_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem chartFlux_integrable_lipschitz (hX:Patch M' O X)
    (hη:LipschitzWith Kη η) (hc:HasCompactSupport η) (hs:tsupport η⊆O)
    (hu:LipschitzWith Ku u) :
    Integrable (metricFlux (chartMetricDensity X) η u) := by
  let K:=tsupport η
  let g (i j:Fin n) (x:E n):ℝ:=K.indicator (fun y=>chartMetricDensity X y i j*coordD u y j) x
  have hi (i j:Fin n):Integrable (g i j):=compact_metric_coefficient_integrable hc.isCompact
    (fun i j x hx=>(chartMetricDensity_smoothAt hX (hs hx) i j).continuousAt.continuousWithinAt) hu i j
  have ht:Integrable (fun x=>∑ j,∑ i,coordD η x i*g i j x) :=
    integrable_finsetSum _ fun j _=>integrable_finsetSum _ fun i _=>
      lipschitz_fderiv_mul_integrable hη (hi i j) _
  convert ht using 1
  funext x
  by_cases hx:x∈K
  · simp only [metricFlux,g,indicator_of_mem hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · have hD:fderiv ℝ η x=0:=fderiv_of_notMem_tsupport ℝ hx
    simp [metricFlux,coordD,hD,g,indicator_of_notMem hx]

theorem chartWeightedEnergy_integrable (hX:Patch M' O X) {ψ:E n→ℝ}
    (hψ:Continuous ψ) (hc:HasCompactSupport ψ) (hs:tsupport ψ⊆O)
    (hu:LipschitzWith Ku u) :
    Integrable (fun x=>ψ x*Area.jacobian X x*Contacts.contactGradientSq X x u) := by
  let K:=tsupport ψ
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hψ
  have hE:=chartEnergy_density_integrableOn hX hc.isCompact hs hu
  have hI:Integrable (K.indicator (fun x=>Area.jacobian X x*Contacts.contactGradientSq X x u)):=
    (integrable_indicator_iff hc.isCompact.measurableSet).mpr hE
  have H:=hI.bdd_mul hψ.aestronglyMeasurable (ae_of_all _ hB)
  convert H using 1
  funext x
  by_cases hx:x∈K
  · simp [indicator_of_mem hx,mul_assoc]
  · have hz:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
    simp [hz]

theorem chartBareEnergy_integrable (hX:Patch M' O X)
    (hη:LipschitzWith Kη η) (hc:HasCompactSupport η) (hs:tsupport η⊆O) :
    Integrable (fun x=>Area.jacobian X x*Contacts.contactGradientSq X x η) := by
  have hE:=chartEnergy_density_integrableOn hX hc.isCompact hs hη
  have hI:Integrable ((tsupport η).indicator (fun x=>Area.jacobian X x*Contacts.contactGradientSq X x η)):=
    (integrable_indicator_iff hc.isCompact.measurableSet).mpr hE
  convert hI using 1
  funext x
  by_cases hx:x∈tsupport η
  · simp [indicator_of_mem hx]
  · have hD:fderiv ℝ η x=0:=fderiv_of_notMem_tsupport ℝ hx
    simp [indicator_of_notMem hx,Contacts.contactGradientSq,hD]

theorem contactChartCaccioppoli (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hX:Patch M' O X) (hWO:W⊆O) (hW:IsOpen W)
    (hD:∀ a∈W,0<Contacts.distance M v L (X a))
    (hContacts:∀ x∈W,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L (X x)=Contacts.cost v L (X x) y ∧ dist (X x) y≤1)
    (hη:LipschitzWith Kη η) (hc:HasCompactSupport η)
    (hs:tsupport η⊆W) :
    let U:=contactChartLog M v L X
    let c:=Contacts.contactCoercivity n L
    (∫ x,η x^2*Area.jacobian X x*Contacts.contactGradientSq X x U)≤
      (2*(1+2*L*C₃)/c)*(∫ x,η x^2*Area.jacobian X x)+
        (4/c^2)*(∫ x,Area.jacobian X x*Contacts.contactGradientSq X x η) := by
  let U:=contactChartLog M v L X
  let c:=Contacts.contactCoercivity n L
  let C:=1+2*L*C₃
  have hcp:0<c:=Contacts.contactCoercivity_pos (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')) hL
  let ψ (x:E n):ℝ:=η x^2
  obtain ⟨Kψ,hψ⟩:=lipschitz_square_compact hη hc
  have hψc:HasCompactSupport ψ:=by
    have hsub:tsupport ψ⊆tsupport η:=closure_mono (fun x hx=>mem_support.mpr (fun h=>hx (by simp [ψ,h])))
    exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  have hψS:tsupport ψ⊆tsupport η:=closure_mono (fun x hx=>mem_support.mpr (fun h=>hx (by simp [ψ,h])))
  have H:=contactChartWeak_lipschitz hM hM' hn hv hBounds hne hL hC hSmooth hLap hX hWO hW hD hContacts
    hψ hψc (hψS.trans hs) (fun x=>sq_nonneg (η x))
  have hLoc:=contactChartLog_locallyLipschitz hM.1 hv hne hL.le hX hWO hD
  obtain ⟨Kg,g,hg,he⟩:=locallyLipschitz_compact_extension hW hLoc hc.isCompact hs
  have heψ:∀ x∈tsupport ψ,g=ᶠ[𝓝 x]U:=fun x hx=>he x (hψS hx)
  change -(∫ x,metricFlux (chartMetricDensity X) ψ U x)≤∫ x,contactChartRHS X U ψ L C₃ x at H
  rw [←metricFlux_local_eq heψ,←contactChartRHS_local_eq heψ L C₃] at H
  let E₀ (x:E n):ℝ:=ψ x*Area.jacobian X x*Contacts.contactGradientSq X x g
  let T (x:E n):ℝ:=ψ x*Area.jacobian X x
  let V₀ (x:E n):ℝ:=Area.jacobian X x*Contacts.contactGradientSq X x η
  have hE:Integrable E₀:=chartWeightedEnergy_integrable hX hψ.continuous hψc (hψS.trans (hs.trans hWO)) hg
  have hT:Integrable T:=by
    -- Smoothness of the volume coefficient is only needed in O.  Compact
    -- cutoff times the continuous coefficient is continuous globally.
    have hcT:HasCompactSupport T:=hψc.mul_right
    apply Continuous.integrable_of_hasCompactSupport _ hcT
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx:x∈tsupport ψ
    · exact hψ.continuous.continuousAt.mul
        (Green.smooth_jacobian hX (hWO (hs (hψS hx)))).continuousAt
    · have h0:∀ᶠ y in 𝓝 x,y∉tsupport ψ:=(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
      have hEq:T=ᶠ[𝓝 x](fun _=>0):=h0.mono fun y hy=>by
        have hz:ψ y=0:=notMem_support.mp fun h=>hy (subset_tsupport _ h)
        simp [T,hz]
      exact continuousAt_const.congr_of_eventuallyEq hEq
  have hV:Integrable V₀:=chartBareEnergy_integrable hX hη hc (hs.trans hWO)
  have hF:Integrable (metricFlux (chartMetricDensity X) ψ g):=
    chartFlux_integrable_lipschitz hX hψ hψc (hψS.trans (hs.trans hWO)) hg
  have hPoint:∀ᵐ x ∂volume,metricFlux (chartMetricDensity X) ψ g x≤c/2*E₀ x+2/c*V₀ x:=by
    filter_upwards [hη.ae_differentiableAt (μ:=volume)] with x hx
    by_cases h:x∈tsupport η
    · exact chartFlux_square_young hX (hWO (hs h)) hx hcp
    · have h0:η x=0:=notMem_support.mp fun h'=>h (subset_tsupport _ h')
      have hD:fderiv ℝ η x=0:=fderiv_of_notMem_tsupport ℝ h
      have hDψ:fderiv ℝ ψ x=0:=fderiv_of_notMem_tsupport ℝ (fun h'=>h (hψS h'))
      simp [metricFlux,coordD,hDψ,ψ,E₀,V₀,h0,hD,Contacts.contactGradientSq]
  have hY:=integral_mono_ae hF ((hE.const_mul (c/2)).add (hV.const_mul (2/c))) hPoint
  change (∫ x,metricFlux (chartMetricDensity X) ψ g x)≤∫ x,c/2*E₀ x+2/c*V₀ x at hY
  rw [integral_add (hE.const_mul _) (hV.const_mul _),integral_const_mul,integral_const_mul] at hY
  have heR:contactChartRHS X g ψ L C₃=fun x=>C*T x-c*E₀ x:=by
    funext x
    unfold contactChartRHS C T c E₀
    ring
  rw [heR,integral_sub (hT.const_mul C) (hE.const_mul c),integral_const_mul,integral_const_mul] at H
  have hAbs:c/2*(∫ x,E₀ x)≤C*(∫ x,T x)+2/c*(∫ x,V₀ x):=by linarith only [H,hY]
  have hFin:(∫ x,E₀ x)≤(2*C/c)*(∫ x,T x)+(4/c^2)*(∫ x,V₀ x):=by
    apply (mul_le_mul_iff_left₀ (show 0<c/2 by positivity)).mp
    calc
      _≤C*(∫ x,T x)+2/c*(∫ x,V₀ x):=by simpa only [mul_comm] using hAbs
      _=((2*C/c)*(∫ x,T x)+(4/c^2)*(∫ x,V₀ x))*(c/2):=by
        field_simp [hcp.ne']
        <;> ring
  have hEnergy:E₀=fun x=>η x^2*Area.jacobian X x*Contacts.contactGradientSq X x U:=by
    funext x
    by_cases hx:x∈tsupport η
    · unfold E₀ Contacts.contactGradientSq ψ
      rw [(he x hx).fderiv_eq]
    · have h0:η x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
      simp [E₀,ψ,h0]
  rw [hEnergy] at hFin
  exact hFin

end YauGap.Rotation
