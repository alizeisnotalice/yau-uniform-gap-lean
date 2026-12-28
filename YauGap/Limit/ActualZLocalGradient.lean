module
public import YauGap.Limit.PhysicalDensityCapGrowth
public import YauGap.Limit.SelectedCenterActual
public import YauGap.Sampling.LocalGreenLocalValueFinal
public import YauGap.Sampling.LocalPhysicalMixedHarnack

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

theorem actual_Z_local_positive_source (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {κ σ α:ℝ}(hκ:0<κ)(hσ:0<σ)(hα:0<α)
    {g z:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
    (Z:ActualChamberExtension hM hc z hz)
    (hP:surfaceL2 hM z hz.continuous=fullP hM (α*σ/κ) (surfaceL2 hM g hg.continuous))
    (U:Set (E (n+2)))(hG:EqOn g (fun _=>1) (M∩U)):
    localPositiveSourceDistribution (ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M))
      U Z.value (fun y=>(1-Z.value y)/α):=by
  intro φ hφ hSupp
  have hR:surfaceL2 hM (fun q=>g q-z q) (hg.sub hz).continuous=
      fullR hM (α*σ/κ) (surfaceL2 hM g hg.continuous):=by
    rw[surfaceL2_sub hM hg.continuous hz.continuous,hP]
    exact sub_eq_of_eq_add ((full_split hM _ _).symm.trans (add_comm _ _))
  have hPair:=Frequency.adjacent_smooth_normal_pair hM hκ (mul_pos hα hσ)
    (surfaceL2 hM g hg.continuous) hz (hg.sub hz) hP hR
  have hEq:=actual_normalPair_distribution_centered hM hc hz (hg.sub hz) Z hκ.le
    (mul_pos hα hσ) hPair hφ
  rw[hEq]
  have hScale:(∫y,((1-Z.value y)/α)*φ y∂(ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)))=
      σ⁻¹*(∫y,((1-Z.value y)/α)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M)):=by
    rw[integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hσ.le),smul_eq_mul]
  rw[hScale,mul_inv_rev]
  have he:(∫y,(g y-z y)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M))=
      (∫y,(1-Z.value y)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M)):=by
    apply integral_congr_ae
    filter_upwards[Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)
      (ENNReal.ofReal κ)] with y hy
    by_cases hs:y∈tsupport φ
    · rw[hG ⟨hy,hSupp ⟨hs,hM.2.2.1 y hy⟩⟩,Z.eqOn_value hy]
    · rw[image_eq_zero_of_notMem_tsupport hs,mul_zero,mul_zero]
  rw[he]
  have he':(∫y,((1-Z.value y)/α)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M))=
      α⁻¹*(∫y,(1-Z.value y)*φ y∂(ENNReal.ofReal κ•surfaceMeasure M)):=by
    rw[←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by ring
  rw[he']
  ring

/-- Literal §4.5 local Z gradient. A fixed physical radius fraction
τ determines an actual cap. In the local g=1 region the charge is
(1−Z)/1024. The first actual log-modulus estimate for Z gives the
charge modulus on the same inner cap, and the second true one-sided
gradient estimate then applies. No global area or gradient bound. -/
theorem uniform_actual_Z_local_gradient_allcaps (n:ℕ)(hn:2≤n){τ:ℝ}
    (hτ:0<τ)(hτ16:τ≤1/16):
    ∃C:ℝ,0<C∧∀ {δ₀:ℝ},0<δ₀→δ₀≤1→
      ∀{M:Set (E (n+2))}{c:Round n→Bool}
        (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
        {κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)
        {g z:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
        (Z:ActualChamberExtension hM hc z hz)
        (hP:surfaceL2 hM z hz.continuous=fullP hM (1024*σ/κ) (surfaceL2 hM g hg.continuous))
        (hRange:∀y∈unitSphere n,Z.value y∈Icc (0:ℝ) 1)
        (p:sphere (0:E (n+2)) 1)(U:Set (E (n+2))),
      let d:=physicalDensityRadius M κ σ δ₀ p.val
      let R:=τ*d
      closedBall p.val R∩unitSphere n⊆U→EqOn g (fun _=>1) (M∩U)→
      ∀s y,y∈region M c s→y∈ball p.val (R/8)→d*‖roundGradient (Z.chambers s) y‖≤C:=by
  obtain ⟨A,hA,hLog⟩:=localCapWhole_log_modulus (n:=n) hn
  obtain ⟨B,hB,hGradient⟩:=localCapWhole_gradient (n:=n) hn
  let G:=2*Real.exp ((n:ℝ)/4)*2^n*2^n*2^n
  let K₀:=1+G
  let T:=1+A*K₀
  let C:=B*T*K₀/τ
  have hG0:0<G:=by dsimp[G];positivity
  have hK₀:0<K₀:=by dsimp[K₀];positivity
  have hT:1≤T:=by dsimp[T];nlinarith[mul_nonneg hA.le hK₀.le]
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro δ₀ hδ₀ hδ₁ M c hM hc κ σ hκ hσ g z hg hz Z hP hRange p U d R hU hG
  letI:Nontrivial (localCapTangent (n:=n) p):=localCapTangent_nontrivial p
  obtain ⟨e,he,hD⟩:=physicalDensityRadius_positive hM (show 0<n by omega) κ hσ hδ₀ hδ₁
  have hd:0<d:=he.trans_le (hD p.val (mem_sphere_zero_iff_norm.mp p.property)).1
  have hd1:d≤1:=(hD p.val (mem_sphere_zero_iff_norm.mp p.property)).2.trans hδ₁
  have hR:0<R:=mul_pos hτ hd
  have hR16:16*R≤d:=by change 16*(τ*d)≤d;nlinarith[mul_le_mul_of_nonneg_right hτ16 hd.le]
  have hRsmall:R≤1/8:=by linarith
  let K:=G/d
  have hKR:1+K*R≤K₀:=by
    have heq:K*R=G*τ:=by dsimp[K,R];field_simp[hd.ne'] <;> ring
    rw[heq]
    dsimp[K₀]
    nlinarith[mul_le_mul_of_nonneg_left (show τ≤1 by linarith) hG0.le]
  let a:=ENNReal.ofReal σ⁻¹*ENNReal.ofReal κ
  let b:=fun y=>(1-Z.value y)/1024
  have ha:a≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hEq:=actual_Z_local_positive_source hM hc hκ hσ (by norm_num:(0:ℝ)<1024)
    hg hz Z hP U hG
  rw[smul_smul] at hEq
  have hb (y:E (n+2))(hy:y∈unitSphere n):|b y|≤1:=by
    have hh:=hRange y hy
    change |(1-Z.value y)/1024|≤1
    rw[abs_of_nonneg (div_nonneg (sub_nonneg.mpr hh.2) (by norm_num))] 
    linarith[hh.1,hh.2]
  have hZ (y:E (n+2))(hy:y∈unitSphere n):|Z.value y|≤1:=by
    rw[abs_of_nonneg (hRange y hy).1]
    exact (hRange y hy).2
  have hGrowth:=physicalDensity_full_cap_growth hM (show 0<n by omega) hκ.le hσ hδ₀ hδ₁ p hR hR16
  rw[smul_smul] at hGrowth
  let D:LocalChordCapData M c a p R K 1 Z.chambers b U:=
    ⟨hM,hc,ha,hR,hRsmall,by positivity,by norm_num,Z.smooth,Z.same_trace,
      Z.continuousOn_value,(continuousOn_const.sub Z.continuousOn_value).div_const _,hEq,hU,
      hGrowth,(fun y hy=>hb y hy.2),(fun y hy=>hZ y hy.2),(fun y hy=>hZ y hy.2)⟩
  let E:LocalChordCapData M c a p R K T Z.chambers b U:=
    ⟨D.hypersurface,D.sides,D.finiteScale,D.radiusPos,D.radiusSmall,D.growthNonneg,
      zero_le_one.trans hT,D.smooth,D.trace,D.valueContinuous,D.chargeContinuous,D.distribution,D.capInside,D.growth,
      (fun y hy=>(D.chargeBound y hy).trans hT),(fun y hy=>(D.valueBound y hy).trans hT),
      (fun y hy=>(D.rimBound y hy).trans hT)⟩
  intro s y hy hyr
  have hyS:y∈unitSphere n:=mem_sphere_zero_iff_norm.mp (region_subset M c s hy).1
  have hyCap:y∈localSphereCapSet p.val (R/8):=⟨hyr,hyS⟩
  have hMod:∀w∈ball y (R/8)∩M,0<dist w y→
      |b w-b y|≤T*(dist w y/R)*(1+Real.log (R/dist w y)):=by
    intro w hw hdwy
    have hw' : w∈localSphereCapSet p.val (R/4):=⟨mem_ball.mpr
      ((dist_triangle w y p.val).trans_lt (by linarith[mem_ball.mp hw.1,mem_ball.mp hyr])),hM.2.2.1 w hw.2⟩
    have hy':y∈localSphereCapSet p.val (R/4):=⟨(ball_subset_ball (by linarith[hR])) hyr,hyS⟩
    have h:=hLog D w y hw' hy' hdwy
    change |Z.value w-Z.value y|≤A*1*(1+K*R)*(dist w y/R)*(1+Real.log (R/dist w y)) at h
    have hPos:0≤Real.log (R/dist w y):=Real.log_nonneg (by apply (le_div_iff₀ hdwy).2; linarith[mem_ball.mp hw.1,hR])
    have hRpow:0≤(dist w y/R)*(1+Real.log (R/dist w y)):=by positivity
    have he:|b w-b y|=|Z.value w-Z.value y|/1024:=by
      change |(1-Z.value w)/1024-(1-Z.value y)/1024|=_
      rw[←sub_div,show 1-Z.value w-(1-Z.value y)=-(Z.value w-Z.value y) by ring,
        abs_div,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤1024)]
    rw[he]
    refine (div_le_self (abs_nonneg _) (by norm_num)).trans (h.trans ?_)
    have ht':A*1*(1+K*R)≤T:=by dsimp[T];nlinarith[mul_le_mul_of_nonneg_left hKR hA.le]
    have hmul:=mul_le_mul_of_nonneg_right ht' hRpow
    convert hmul using 1 <;> ring
  have hGrad:=hGradient E s y hy hyCap ((hb y hyS).trans hT) hMod
  change ‖roundGradient (Z.chambers s) y‖≤B*T*(1+K*R)/R at hGrad
  have hMul:=mul_le_mul_of_nonneg_left hGrad hd.le
  refine hMul.trans ?_
  have hEqMul:d*(B*T*(1+K*R)/R)=B*T*(1+K*R)/τ:=by dsimp[R];field_simp[hd.ne',hτ.ne'] <;> ring
  rw[hEqMul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKR (by positivity)) hτ.le


/-- Fixed-cap specialization of the uniform-cap estimate. -/
theorem uniform_actual_Z_local_gradient (n:ℕ)(hn:2≤n){τ δ₀:ℝ}
    (hτ:0<τ)(hτ16:τ≤1/16)(hδ₀:0<δ₀)(hδ₁:δ₀≤1):
    ∃C:ℝ,0<C∧
      ∀{M:Set (E (n+2))}{c:Round n→Bool}
        (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
        {κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)
        {g z:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
        (Z:ActualChamberExtension hM hc z hz)
        (hP:surfaceL2 hM z hz.continuous=fullP hM (1024*σ/κ) (surfaceL2 hM g hg.continuous))
        (hRange:∀y∈unitSphere n,Z.value y∈Icc (0:ℝ) 1)
        (p:sphere (0:E (n+2)) 1)(U:Set (E (n+2))),
      let d:=physicalDensityRadius M κ σ δ₀ p.val
      let R:=τ*d
      closedBall p.val R∩unitSphere n⊆U→EqOn g (fun _=>1) (M∩U)→
      ∀s y,y∈region M c s→y∈ball p.val (R/8)→d*‖roundGradient (Z.chambers s) y‖≤C:=by
  obtain ⟨C,hC,h⟩:=uniform_actual_Z_local_gradient_allcaps n hn hτ hτ16
  exact ⟨C,hC,h hδ₀ hδ₁⟩

end YauGap.Limit
