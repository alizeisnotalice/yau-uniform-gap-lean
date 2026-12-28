module
public import YauGap.Rotation.ContactDistanceLocal

/-! Actual local chart distributional weighted-distance estimate,
obtained from honest upper supports at all actual interior contacts. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O:Set (E n)} {X:E n→E (n+2)} {u ψ:E n→ℝ} {K:ℝ≥0}

theorem chartMetricDensity_posDef (hX:Patch M' O X) {x:E n} (hx:x∈O) :
    (chartMetricDensity X x).PosDef :=
  (localGram_posDef (hX.2.2.1 x hx)).inv.smul (Area.jacobian_pos (Area.regular_of_patch hX) hx)

theorem chartMetricDensity_symm (hX:Patch M' O X) {x:E n} (hx:x∈O) :
    (chartMetricDensity X x)ᵀ=chartMetricDensity X x := by
  ext i j
  exact (by simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial] using
    (congrFun (congrFun (chartMetricDensity_posDef hX hx).isHermitian.eq i) j))

theorem chartMetricDensity_continuous (hX:Patch M' O X) {x:E n} (hx:x∈O) :
    ContinuousAt (chartMetricDensity X) x := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact (chartMetricDensity_smoothAt hX hx i j).continuousAt

theorem chartTrace_density (X:E n→E (n+2)) (F:E n→ℝ) (x:E n) :
    (∑ i,∑ j,chartMetricDensity X x i j*localSecond F x (coordinateVector i) (coordinateVector j)) =
      Area.jacobian X x*contract X x F := by
  unfold contract chartMetricDensity localSecond
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem coordD_vector_expand (u:E n→ℝ) (x w:E n) :
    fderiv ℝ u x w = ∑ j,coordD u x j*w j := by
  have H:=congrArg (fderiv ℝ u x) ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w)
  simpa only [_root_.map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr,coordD,mul_comm] using H.symm

theorem chartDrift_density (hX:Patch M' O X) {x:E n} (hx:x∈O) (u:E n→ℝ) :
    (∑ j,coordD u x j*∑ i,coordD (fun y=>chartMetricDensity X y i j) x i) =
      -Area.jacobian X x*fderiv ℝ u x (chartDrift X x) := by
  simp_rw [coordD,chartMetricDensity_derivative_column hX hx]
  rw [coordD_vector_expand]
  simp only [coordD,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem chart_contactEnergy_integrable {μ:Measure (E n)} [μ.IsAddHaarMeasure]
    (hX:Patch M' O X) (hψ:ContDiff ℝ ∞ ψ) (hs:tsupport ψ⊆O)
    (hc:HasCompactSupport ψ) (hu:LipschitzWith K u) :
    Integrable (fun x=>ψ x*Area.jacobian X x*Contacts.contactGradientSq X x u) μ := by
  have hI (i j:Fin n):Integrable (fun x=>ψ x*chartMetricDensity X x i j) μ :=
    (compactTest_mul_smooth hX.1 hψ hs (fun x hx=>chartMetricDensity_smoothAt hX hx i j)).continuous.integrable_of_hasCompactSupport hc.mul_right
  have hF (i j:Fin n):Integrable (fun x=>coordD u x i*(coordD u x j*(ψ x*chartMetricDensity X x i j))) μ:=
    lipschitz_fderiv_mul_integrable hu (lipschitz_fderiv_mul_integrable hu (hI i j) _) _
  have hSum:Integrable (fun x=>∑ i,∑ j,coordD u x i*(coordD u x j*(ψ x*chartMetricDensity X x i j))) μ:=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hF i j
  convert hSum using 1
  funext x
  unfold Contacts.contactGradientSq chartMetricDensity coordD
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Distributional inequality on a genuine chart neighborhood, with the
actual local Lipschitz extension agreeing with the logarithmic weighted
distance throughout that neighborhood. Constants depend only on the
original n,L,C₃, not on the chart. -/
theorem contactChartWeak (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hX:Patch M' O X) {a:E n} (ha:a∈O) (hDa:0<Contacts.distance M v L (X a)) :
    ∃ r>0,∃ K:ℝ≥0,∃ u:E n→ℝ,LipschitzWith K u ∧ closedBall a r⊆O ∧
      EqOn u (fun x=>Real.log (Contacts.distance M v L (X x))) (closedBall a r) ∧
      ∀ ψ:E n→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
        tsupport ψ⊆ball a (r/2)→(∀ x,0≤ψ x)→
        (∀ x∈tsupport ψ,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L (X x)=Contacts.cost v L (X x) y ∧ dist (X x) y≤1) →
        -(∫ x,metricFlux (chartMetricDensity X) ψ u x)≤
          ∫ x,ψ x*Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*
            Contacts.contactGradientSq X x u) := by
  let A:=chartMetricDensity X
  let δ:ℝ:=1/(4*((n:ℝ)+1))
  have hδ:0<δ:=by positivity
  have hδn:(n:ℝ)*δ≤1/2:=by
    dsimp [δ]
    rw [mul_one_div]
    apply (div_le_iff₀ (show 0<4*((n:ℝ)+1) by positivity)).2
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨P,hP,hNear⟩:=localMetric_near_identity A (chartMetricDensity_continuous hX ha)
      (chartMetricDensity_posDef hX ha) hδ
  let d:=Contacts.distance M v L (X a)/2
  have hd:0<d:=by positivity
  have hD:∀ᶠ x in 𝓝 a,d≤Contacts.distance M v L (X x):=by
    have H:ContinuousAt (fun x=>Contacts.distance M v L (X x)) a:=
      (Contacts.continuous_distance hM.1 hv hne hL.le).continuousAt.comp
        (hX.2.1.contDiffAt (hX.1.mem_nhds ha)).continuousAt
    exact (H.tendsto.eventually (Ioi_mem_nhds (show d<Contacts.distance M v L (X a) by dsimp [d];linarith))).mono fun x hx=>hx.le
  have hOpen:∀ᶠ x in 𝓝 a,x∈O:=hX.1.mem_nhds ha
  obtain ⟨R,hR,hBall⟩:=Metric.mem_nhds_iff.mp (hOpen.and (hD.and hNear))
  let r:=R/2
  have hr:0<r:=by positivity
  have hAll (x:E n) (hx:x∈closedBall a r):x∈O ∧ d≤Contacts.distance M v L (X x) ∧
      (∀ i,(1/2:ℝ)≤normalMetric P (A x) i i) ∧ (∀ i j,i≠j→|normalMetric P (A x) i j|≤δ) :=
    hBall (closedBall_subset_ball (by dsimp [r];linarith) hx)
  have hBO:closedBall a r⊆O:=fun x hx=>(hAll x hx).1
  have hBD:∀ x∈closedBall a r,d≤Contacts.distance M v L (X x):=fun x hx=>(hAll x hx).2.1
  obtain ⟨K,u,hu,hEq⟩:=logDistance_extension hM.1 hv hne hL.le hd (hX.2.1.mono hBO) hBD
  have hOne (i:PositiveDirectionIndex n):∃ B:ℝ,0≤B∧∀ x∈ball a (r/2),∀ h>0,
      centralDiff u h (metricDirections P i) x≤B :=
    fixedDistance_uniform_direction hM.1 hv hne hL.le hX hr hd hBO hBD hu hEq _
  choose B hB0 hB using hOne
  let BB:ℝ:=∑ i,B i
  refine ⟨r,hr,K,u,hu,hBO,hEq,?_⟩
  intro ψ hψ hc hS hψ0 hContacts
  have hSB:tsupport ψ⊆closedBall a r:=hS.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hSO:tsupport ψ⊆O:=hSB.trans hBO
  have hRHS:Integrable (fun x=>ψ x*(Area.jacobian X x*(1+2*L*C₃-
      Contacts.contactCoercivity n L*Contacts.contactGradientSq X x u))) := by
    have hI:Integrable (fun x=>ψ x*Area.jacobian X x):=
      (compactTest_mul_smooth hX.1 hψ hSO (fun x hx=>Green.smooth_jacobian hX hx)).continuous.integrable_of_hasCompactSupport hc.mul_right
    have hE:=chart_contactEnergy_integrable hX hψ hSO hc hu (μ:=volume)
    convert (hI.mul_const (1+2*L*C₃)).sub (hE.const_mul (Contacts.contactCoercivity n L)) using 1
    funext x
    change _ = (ψ x*Area.jacobian X x)*(1+2*L*C₃)-Contacts.contactCoercivity n L*(ψ x*Area.jacobian X x*Contacts.contactGradientSq X x u)
    ring
  have hUpper:∀ k:ℕ,∀ x∈tsupport ψ,∀ i,centralDiff u (contactStep k) (metricDirections P i) x≤BB:=by
    intro k x hx i
    exact (hB i x (hS hx) _ (contactStep_pos k)).trans (Finset.single_le_sum (fun j _=>hB0 j) (Finset.mem_univ i))
  have hTouch:∀ x∈tsupport ψ,DifferentiableAt ℝ u x →
      ∃ F:E n→ℝ,ContDiffAt ℝ 2 F x ∧ F x=u x ∧
        (∀ᶠ y in 𝓝 x,u y≤F y) ∧
        (∑ i,∑ j,A x i j*localSecond F x (coordinateVector i) (coordinateVector j)) +
          (∑ j,coordD u x j*∑ i,coordD (fun y=>A y i j) x i) ≤
        Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*Contacts.contactGradientSq X x u) := by
    intro x hx hdu
    obtain ⟨y,hy,hyr,hye,hyc⟩:=hContacts x hx
    obtain ⟨F,hF,he,hsup,hL⟩:=Contacts.weighted_distance_upper_support hM hM' hn v hv hBounds hL hC
      hSmooth hLap hX (hSO hx) hy hyr hye (hd.trans_le (hBD x (hSB hx))) hyc
    have heq:∀ᶠ z in 𝓝 x,u z=Real.log (Contacts.distance M v L (X z)) := by
      have hIn : x∈ball a r := (ball_subset_ball (by linarith)) (hS hx)
      have hh:∀ᶠ z in 𝓝 x,z∈ball a r:=isOpen_ball.mem_nhds hIn
      exact hh.mono fun z hz=>hEq (ball_subset_closedBall hz)
    have hsu:∀ᶠ z in 𝓝 x,u z≤F z:=by
      filter_upwards [heq,hsup] with z hz hsz
      rw [hz]
      exact hsz
    have hFe:F x=u x:=he.trans (heq.self_of_nhds.symm)
    have hFD:=upper_support_fderiv_eq hdu (hF.differentiableAt (by simp)) hFe hsu
    refine ⟨F,hF.of_le (by simp),hFe,hsu,?_⟩
    change (∑ i,∑ j,chartMetricDensity X x i j*localSecond F x (coordinateVector i) (coordinateVector j))+
       (∑ j,coordD u x j*∑ i,coordD (fun y=>chartMetricDensity X y i j) x i)≤_
    rw [chartTrace_density,chartDrift_density hX (hSO hx),←hFD]
    have heGrad:Contacts.contactGradientSq X x F=Contacts.contactGradientSq X x u:=by
      unfold Contacts.contactGradientSq
      rw [hFD]
    have H:=mul_le_mul_of_nonneg_left hL (Area.jacobian_pos (Area.regular_of_patch hX) (hSO hx)).le
    rw [heGrad] at H
    unfold chartDrift
    linarith only [H]
  have H:=weakMetricContactReceiver (μ:=volume) hX.1
      (fun x hx i j=>chartMetricDensity_smoothAt hX hx i j) hψ hSO hc hψ0 hu P hP
      (fun x hx=>chartMetricDensity_symm hX (hSO hx)) hδ.le
      (fun x hx=>⟨fun i=>hδn.trans ((hAll x (hSB hx)).2.2.1 i),(hAll x (hSB hx)).2.2.2⟩)
      hUpper hRHS hTouch
  convert H using 1
  congr 1
  funext x
  ring

end YauGap.Rotation
