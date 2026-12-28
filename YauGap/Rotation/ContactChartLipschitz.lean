module
public import YauGap.Rotation.ContactCutoffLimit

/-! The actual chart distribution admits all compactly supported
Lipschitz tests in the admissible open region. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O W:Set (E n)} {X:E n→E (n+2)} {u ψ:E n→ℝ} {Ku Kψ:ℝ≥0}

theorem contactChartLog_locallyLipschitz (hM:IsCompact M) (hv:ContinuousOn v M)
    (hne:(Contacts.competitors M v).Nonempty) (hL:0≤L)
    (hX:Patch M' O X) (hWO:W⊆O)
    (hD:∀ a∈W,0<Contacts.distance M v L (X a)) :
    LocallyLipschitzOn W (contactChartLog M v L X) := by
  intro a ha
  let d:=Contacts.distance M v L (X a)/2
  have hd:0<d:=div_pos (hD _ ha) (by norm_num)
  have hC:ContinuousAt (fun x=>Contacts.distance M v L (X x)) a:=
    (Contacts.continuous_distance hM hv hne hL).continuousAt.comp
       (hX.2.1.contDiffAt (hX.1.mem_nhds (hWO ha))).continuousAt
  have hNear:∀ᶠ x in 𝓝 a,d≤Contacts.distance M v L (X x):=
    (hC.tendsto.eventually (Ioi_mem_nhds (show d<Contacts.distance M v L (X a) by
      dsimp [d];linarith [hD a ha]))).mono fun x hx=>hx.le
  have hOpen:∀ᶠ x in 𝓝 a,x∈O:=hX.1.mem_nhds (hWO ha)
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp (hOpen.and hNear)
  have hCl:closedBall a (r/2)⊆ball a r:=closedBall_subset_ball (by linarith)
  obtain ⟨K,g,hg,he⟩:=logDistance_extension hM hv hne hL hd
      (hX.2.1.mono fun x hx=>(hB (hCl hx)).1) (fun x hx=>(hB (hCl hx)).2)
  refine ⟨K,closedBall a (r/2),nhdsWithin_le_nhds (closedBall_mem_nhds _ (by positivity)),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (Real.log (Contacts.distance M v L (X x))) (Real.log (Contacts.distance M v L (X y)))≤_
  have hx':g x=Real.log (Contacts.distance M v L (X x)):=he hx
  have hy':g y=Real.log (Contacts.distance M v L (X y)):=he hy
  rw [←hx',←hy']
  exact hg.dist_le_mul x y

theorem chartEnergy_density_integrableOn (hX:Patch M' O X) {K:Set (E n)}
    (hK:IsCompact K) (hKO:K⊆O) (hu:LipschitzWith Ku u) :
    IntegrableOn (fun x=>Area.jacobian X x*Contacts.contactGradientSq X x u) K := by
  have hA (i j:Fin n):ContinuousOn (fun x=>chartMetricDensity X x i j) K:=fun x hx=>
    (chartMetricDensity_smoothAt hX (hKO hx) i j).continuousAt.continuousWithinAt
  have hI (i j:Fin n):Integrable (K.indicator (fun x=>chartMetricDensity X x i j)):=
    (integrable_indicator_iff hK.measurableSet).mpr ((hA i j).integrableOn_compact hK)
  have hF (i j:Fin n):Integrable (fun x=>coordD u x i*(coordD u x j*K.indicator (fun x=>chartMetricDensity X x i j) x)):=
    lipschitz_fderiv_mul_integrable hu (lipschitz_fderiv_mul_integrable hu (hI i j) _) _
  rw [←integrable_indicator_iff hK.measurableSet]
  have hSum:Integrable (fun x=>∑ i:Fin n,∑ j:Fin n,coordD u x i*(coordD u x j*K.indicator (fun x=>chartMetricDensity X x i j) x)):=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hF i j
  convert hSum using 1
  funext x
  by_cases hx:x∈K
  · simp only [indicator_of_mem hx,Contacts.contactGradientSq,coordD,chartMetricDensity,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [indicator_of_notMem hx]

theorem chartRHS_density_integrableOn (hX:Patch M' O X) {K:Set (E n)}
    (hK:IsCompact K) (hKO:K⊆O) (hu:LipschitzWith Ku u) (L C₃:ℝ) :
    IntegrableOn (fun x=>Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*Contacts.contactGradientSq X x u)) K := by
  have hJ:ContinuousOn (Area.jacobian X) K:=fun x hx=>
    (Green.smooth_jacobian hX (hKO hx)).continuousAt.continuousWithinAt
  have hI:IntegrableOn (Area.jacobian X) K volume:=hJ.integrableOn_compact hK
  have hE:=chartEnergy_density_integrableOn hX hK hKO hu
  have he:(fun x=>Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*Contacts.contactGradientSq X x u))=
      (fun x=>Area.jacobian X x*(1+2*L*C₃))-(fun x=>Contacts.contactCoercivity n L*(Area.jacobian X x*Contacts.contactGradientSq X x u)):=by
    funext x
    change _=Area.jacobian X x*(1+2*L*C₃)-Contacts.contactCoercivity n L*(Area.jacobian X x*Contacts.contactGradientSq X x u)
    ring
  rw [he]
  exact (hI.mul_const _).sub (hE.const_mul _)

theorem contactChartWeak_lipschitz (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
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
    (hψ:LipschitzWith Kψ ψ) (hc:HasCompactSupport ψ)
    (hs:tsupport ψ⊆W) (hψ0:∀ x,0≤ψ x) :
    let U:=contactChartLog M v L X;
    -(∫ x,metricFlux (chartMetricDensity X) ψ U x)≤
          ∫ x,contactChartRHS X U ψ L C₃ x := by
  let U:=contactChartLog M v L X
  obtain ⟨δ,hδ,hδW⟩:=hc.isCompact.exists_cthickening_subset_open hW hs
  let q:=δ/2
  have hq:0<q:=by positivity
  let S:=cthickening δ (tsupport ψ)
  let K:=closedBall (0:E n) q+tsupport ψ
  have hK:IsCompact K:=(isCompact_closedBall _ _).add hc.isCompact
  have hS:IsCompact S:=hc.isCompact.cthickening
  have hin (x:E n) (hx:x∈K):ball x q⊆S:=by
    obtain ⟨z,hz,y,hy,rfl⟩:=hx
    intro p hp
    apply mem_cthickening_of_dist_le p y δ (tsupport ψ) hy
    have H:=dist_triangle p (z+y) y
    have hz':‖z‖≤q:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have hp':dist p (z+y)<q:=hp
    have hzy:dist (z+y) y=‖z‖:=by rw [dist_eq_norm,add_sub_cancel_right]
    rw [hzy] at H
    dsimp [q] at hz' hp'
    linarith only [H,hz',hp']
  have hKS:K⊆S:=fun x hx=>hin x hx (mem_ball_self hq)
  have hKW:K⊆W:=hKS.trans hδW
  have hLoc:LocallyLipschitzOn W U:=contactChartLog_locallyLipschitz hM.1 hv hne hL.le hX hWO hD
  obtain ⟨Ku,hLu⟩:=(hLoc.mono hδW).exists_lipschitzOnWith_of_compact hS
  obtain ⟨g,hg,hEq⟩:=hLu.extend_real
  have hLocalEq:∀ x∈K,g=ᶠ[𝓝 x]U:=by
    intro x hx
    have H:∀ᶠ z in 𝓝 x,z∈ball x q:=ball_mem_nhds x hq
    exact H.mono fun z hz=>(hEq (hin x hx hz)).symm
  have hψK:tsupport ψ⊆K:=fun x hx=>⟨0,mem_closedBall_self hq.le,x,hx,zero_add _⟩
  let b (x:E n):ℝ:=Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*Contacts.contactGradientSq X x g)
  have hB:IntegrableOn b K:=chartRHS_density_integrableOn hX hK (hKW.trans hWO) hg L C₃
  have hWeak:∀ φ:E n→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      tsupport φ⊆K→(∀ x,0≤φ x)→
      -(∫ x,metricFlux (chartMetricDensity X) φ g x)≤∫ x,φ x*b x := by
    intro φ hφ hφc hφK hφ0
    have he:∀ x∈tsupport φ,g=ᶠ[𝓝 x]U:=fun x hx=>hLocalEq x (hφK hx)
    have H:= (contactChartWeak_all hM hM' hn hv hBounds hne hL hC hSmooth hLap hX hWO hD hContacts
      hφ hφc (hφK.trans hKW) hφ0).2.2
    change -(∫ x,metricFlux (chartMetricDensity X) φ U x)≤∫ x,contactChartRHS X U φ L C₃ x at H
    rw [←metricFlux_local_eq he,←contactChartRHS_local_eq he L C₃] at H
    convert H using 1
    congr 1
    funext x
    unfold b contactChartRHS
    ring
  have H:=weakMetric_lipschitz_test hq hK
    (fun i j x hx=>(chartMetricDensity_smoothAt hX (hWO (hKW hx)) i j).continuousAt.continuousWithinAt)
    hg hB hψ hc hψ0 (Subset.rfl:closedBall 0 q+tsupport ψ⊆K) hWeak
  have he:∀ x∈tsupport ψ,g=ᶠ[𝓝 x]U:=fun x hx=>hLocalEq x (hψK hx)
  change -(∫ x,metricFlux (chartMetricDensity X) ψ U x)≤∫ x,contactChartRHS X U ψ L C₃ x
  rw [←metricFlux_local_eq he,←contactChartRHS_local_eq he L C₃]
  convert H using 1
  congr 1
  funext x
  unfold b contactChartRHS
  ring

end YauGap.Rotation
