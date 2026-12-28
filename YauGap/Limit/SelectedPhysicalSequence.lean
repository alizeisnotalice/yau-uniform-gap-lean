module

public import YauGap.Limit.PhysicalNormalSequence

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation

/-- Actual §6.4–6.5: from the genuine upstream retained-set estimates on
one normal-related physical sequence, the finite Vitali cover, actual
weighted volume, local energy and exceptional prefix select a center on
that very sequence. The rescaled contradiction then uses the same fields.
The cap threshold is chosen uniformly before the sequence. -/
theorem no_retained_physical_normalPair_sequence {n:ℕ}(hn:0<n)
    {θ:ℝ}(hθ:0<θ)(hθsmall:20*θ≤1/4):
    ∃δ₀:ℝ,0<δ₀∧δ₀≤1/3 ∧ ∀δ:ℝ,0<δ→δ≤δ₀→
      ∀P:PhysicalNormalSequence n, RetainedPhysicalData P δ θ→False:=by
  classical
  obtain ⟨δ₀,C,hδ₀,hδsmall,hC,hPack⟩:=physical_packing_weight_bound n hn hθ hθsmall
  refine ⟨δ₀,hδ₀,hδsmall,?_⟩
  intro δ hδ hδle P T
  have hδ₁:δ≤1:=hδle.trans (hδsmall.trans (by norm_num))
  letI (i:ℕ):IsFiniteMeasure (P.area i):=P.area_finite i
  let d:=P.radius δ
  let w:=P.weight δ
  let energy:=P.localEnergy δ θ
  let D:=fun i x=>ball x (15*θ*d i x)
  let mass:=fun i x=>(P.area i).real (closedBall x (5*θ*d i x))
  let exc:=fun i x k=>(P.area i).real (T.Ebad i k∩D i x)
  let G:=fun i k=>(P.area i).real (T.Ebad i k)
  let L:ℝ:=(21*(physicalRadiusConstant n)^4)^(n+2)
  have hL:0≤L:=by
    have hK:=physicalRadiusConstant_ge_one n
    dsimp[L];positivity
  choose s hS hDisj hCover hRad hOverlap hMass using
    (fun i=>exists_physicalDensity_cover (P.hM i) hn (P.κ i) (P.hσ i) hδ hδ₁ hθ hθsmall
      (T.U i) (T.subsetSphere i))
  have hSmall (i:ℕ)(x:E (n+2))(hx:x∈s i):0<d i x∧d i x≤δ:=hRad i x hx
  have hw (i:ℕ)(x:E (n+2))(hx:x∈s i):0<w i x:=
    mul_pos (P.hσ i) (pow_pos (hSmall i x hx).1 _)
  have hO (i:ℕ)(q:E (n+2))(hq:q∈unitSphere n):
      ∑ x∈s i,(D i x).indicator (fun _=>(1:ℝ)) q≤L:=by
    refine (sum_le_sum (fun x hx=>?_)).trans (hOverlap i q hq)
    have hSub:D i x⊆ball x (20*θ*d i x):=
      ball_subset_ball (by nlinarith [mul_nonneg hθ.le (hSmall i x hx).1.le])
    by_cases h:q∈D i x
    · rw[indicator_of_mem h]
      have hqB:q∈ball x (20*θ*physicalDensityRadius (P.M i) (P.κ i) (P.σ i) δ x):=hSub h
      rw[indicator_of_mem hqB]
    · rw[indicator_of_notMem h]
      exact indicator_nonneg (fun _ _=>zero_le_one) _
  have hcost:∀ᶠ i in atTop,∑ x∈s i,w i x≤C*T.profileBound:=by
    filter_upwards[T.profileBudget] with i hi
    have hP:=hPack hδ hδle (P.hM i) (P.hc i) (P.κ i) (P.hσ i)
      (fun k=>T.ζ∘(P.B i).chambers k)
      (fun k=>T.smoothζ.comp ((P.B i).smooth k))
      (fun q hq=>congrArg T.ζ ((P.B i).same_trace hq))
      (s i) (fun x hx=>T.subsetSphere i (hS i hx)) (hDisj i)
    have hBand:∀x∈s i,∀y∈ball x (θ*d i x)∩unitSphere n,
        d i y<δ/4∧glueSphereRegions (P.M i) (P.c i) (fun k=>T.ζ∘(P.B i).chambers k) y=1:=by
      intro x hx y hy
      have hSub:ball x (θ*d i x)⊆ball x (20*θ*d i x):=
        ball_subset_ball (by nlinarith [mul_nonneg hθ.le (hSmall i x hx).1.le])
      obtain ⟨hdy,hV⟩:=T.band i x (hS i hx) y ⟨hSub hy.1,hy.2⟩
      exact ⟨hdy,(P.profile_glue T.ζ i y).trans (T.ζ_one _ hV)⟩
    exact (hP hBand).trans (mul_le_mul_of_nonneg_left hi hC)
  have hcover:∀ᶠ i in atTop,T.q≤∑ x∈s i,mass i x:=by
    filter_upwards[T.retainedMass] with i hi
    have hCov:T.U i⊆⋃ x∈s i,closedBall x (5*θ*d i x):=by
      intro y hy
      obtain ⟨x,hx⟩:=mem_iUnion.mp (hCover i hy)
      obtain ⟨hxS,hxy⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxS,ball_subset_closedBall hxy⟩⟩
    exact hi.trans (mass_le_sum_of_cover (s i) (P.area i) (T.U i) _ hCov)
  have hmass (i:ℕ)(x:E (n+2))(hx:x∈s i):mass i x≤w i x:=by
    have hSub:closedBall x (5*θ*d i x)⊆closedBall x (15*θ*d i x):=
      closedBall_subset_closedBall (by nlinarith [mul_nonneg hθ.le (hSmall i x hx).1.le])
    have hM:(P.area i) (closedBall x (5*θ*d i x))≤ENNReal.ofReal (w i x):=
      (measure_mono hSub).trans (hMass i x hx)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq (ENNReal.toReal_ofReal (hw i x hx).le)
  have hExc (i k:ℕ):∑ x∈s i,exc i x k≤L*G i k:=
    sum_inter_mass_le_of_ae_overlap (s i) (P.area i) (D i) (T.Ebad i k) L
      (fun _ _=>measurableSet_ball) (T.Ebad_meas i k)
      ((P.area_ae_sphere i).mono (fun q hq=>hO i q hq))
  have hEn (i:ℕ):∑ x∈s i,w i x*energy i x≤δ^2*L*(2*(P.κ i*thresholdForm (P.M i) (P.a i) (P.f i))):=by
    have H:=actual_local_hessian_weight_sum (P.A i) hn (s i) (d i) (P.hσ i) hδ (hSmall i) (hO i)
    rw[(P.A i).normalPair_hessianEnergy (P.B i) (P.hκ i) (P.hσ i) (P.pair i)] at H
    exact H
  have hEnZero:Tendsto (fun i=>∑ x∈s i,w i x*energy i x) atTop (𝓝 0):=by
    apply squeeze_zero (fun i=>sum_nonneg (fun x hx=>mul_nonneg (hw i x hx).le
      (P.localEnergy_nonneg δ θ i x (hSmall i x hx).1))) hEn
    simpa using (tendsto_const_nhds (x:=δ^2*L)).mul ((tendsto_const_nhds (x:=(2:ℝ))).mul T.reilly_zero)
  obtain ⟨N,I,p,m,B,hN,hm,hSel,hE⟩:=exists_selected_centers s w mass energy G exc T.majorant
    T.qpos (mul_nonneg hC T.profileBound_nonneg) (by norm_num:0≤(1:ℝ)) hL hw
    (fun i x hx=>P.localEnergy_nonneg δ θ i x (hSmall i x hx).1)
    (fun _ _ _ _=>ENNReal.toReal_nonneg) hcost hcover
    (Eventually.of_forall fun i x hx=>by simpa using hmass i x hx) hExc
    T.majorant_sum T.majorant_nonneg T.globalException hEnZero
  let r:ℕ→ℝ:=fun j=>d (j+I) (p j)
  have hIn (j:ℕ):p j∈T.U (j+I):=hS _ (hSel j).1
  have hp (j:ℕ):‖p j‖=1:=T.subsetSphere _ (hIn j)
  have hr (j:ℕ):0<r j:=(hSmall _ _ (hSel j).1).1
  have hTail:=tendsto_add_atTop_nat I
  have hr₀:Tendsto r atTop (𝓝 0):=
    squeeze_zero (fun j=>(hr j).le) (fun j=>T.radiusSmall _ _ (hIn j)) (T.rMax_zero.comp hTail)
  have hGA:∀ᶠ j in atTop,∀s q,q∈region (P.M (j+I)) (P.c (j+I)) s→
      q∈ball (p j) (15*θ*r j)→‖roundGradient ((P.A (j+I)).chambers s) q‖≤
        (T.L/(r j).toNNReal:ℝ≥0):=
    (hTail.eventually T.gradA).mono (fun j hj=>hj _ (hIn j))
  have hGB:∀ᶠ j in atTop,∀s q,q∈region (P.M (j+I)) (P.c (j+I)) s→
      q∈ball (p j) (15*θ*r j)→‖roundGradient ((P.B (j+I)).chambers s) q‖≤
        (T.L/(r j).toNNReal:ℝ≥0):=
    (hTail.eventually T.gradB).mono (fun j hj=>hj _ (hIn j))
  have hV:∀ᶠ j in atTop,∀q∈ball (p j) (15*θ*r j)∩unitSphere n,
      ‖(P.A (j+I)).value q‖≤T.R∧‖(P.B (j+I)).value q‖≤T.R∧1/2≤(P.B (j+I)).value q:=
    (hTail.eventually T.values).mono (fun j hj=>hj _ (hIn j))
  have hUpper (j:ℕ):P.area (j+I) (ball (p j) (15*θ*r j))≤ENNReal.ofReal (P.σ (j+I)*r j^(n-1)):=
    (measure_mono ball_subset_closedBall).trans (hMass _ _ (hSel j).1)
  have hLower (j:ℕ):ENNReal.ofReal m*ENNReal.ofReal (P.σ (j+I)*r j^(n-1))≤
      P.area (j+I) (closedBall (p j) (5*θ*r j)):=by
    rw[←ENNReal.ofReal_mul hm.le]
    exact (ENNReal.ofReal_le_ofReal (hSel j).2.1).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top (P.area (j+I)) _))
  let γ:ℝ:=(physicalRadiusConstant n)⁻¹
  have hK:0<physicalRadiusConstant n:=zero_lt_one.trans_le (physicalRadiusConstant_ge_one n)
  have hγ:0<γ:=inv_pos.mpr hK
  have hNear (j:ℕ)(q:E (n+2))(hq:q∈ball (p j) (15*θ*r j)∩unitSphere n):
      γ*r j≤d (j+I) q:=by
    have hdist:dist q (p j)≤r j/4:=by
      refine (mem_ball.mp hq.1).le.trans ?_
      have hsmall:15*θ≤1/4:=by linarith
      calc
        15*θ*r j≤(1/4)*r j:=mul_le_mul_of_nonneg_right hsmall (hr j).le
        _=r j/4:=by ring
    rw[show γ*r j=r j/physicalRadiusConstant n by dsimp[γ];ring]
    exact (physicalDensityRadius_near (P.hM (j+I)) hn (P.κ (j+I)) (P.hσ (j+I)) hδ hδ₁
      (hp j) hq.2 hdist).1
  have hBudget (j:ℕ):(∑ k∈range (N (j+I)),P.area (j+I) (T.Ebad (j+I) k∩ball (p j) (15*θ*r j)))
      ≤ENNReal.ofReal (max B 0)*ENNReal.ofReal (P.σ (j+I)*r j^(n-1)):=by
    have hwj:0<w (j+I) (p j):=hw _ _ (hSel j).1
    have hB:∑ k∈range (N (j+I)),exc (j+I) (p j) k≤(max B 0)*w (j+I) (p j):=
      ((div_le_iff₀ hwj).1 (hSel j).2.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hwj.le)
    rw[←ENNReal.ofReal_mul (le_max_right _ _)]
    -- Push each genuine finite measure into and out of its real mass.
    have hSum:(∑ k∈range (N (j+I)),P.area (j+I) (T.Ebad (j+I) k∩ball (p j) (15*θ*r j)))=
        ENNReal.ofReal (∑ k∈range (N (j+I)),exc (j+I) (p j) k):=by
      rw[ENNReal.ofReal_sum_of_nonneg (fun k _=>show 0≤exc (j+I) (p j) k from ENNReal.toReal_nonneg)]
      exact sum_congr rfl (fun k _=>(ENNReal.ofReal_toReal (measure_ne_top (P.area (j+I)) _)).symm)
    rw[hSum]
    exact ENNReal.ofReal_le_ofReal hB
  refine no_selected_normalPair_blowup hθ (by omega)
    (fun j=>P.M (j+I)) (fun j=>P.hM (j+I)) (fun j=>P.c (j+I)) (fun j=>P.hc (j+I))
    (fun j=>P.a (j+I)) (fun j=>P.f (j+I)) (fun j=>P.ha (j+I)) (fun j=>P.hf (j+I))
    (fun j=>P.A (j+I)) (fun j=>P.B (j+I))
    (fun j=>P.κ (j+I)) (fun j=>P.σ (j+I)) (fun j=>P.hκ (j+I)) (fun j=>P.hσ (j+I))
    (fun j=>P.pair (j+I)) p hp r hr hr₀ hGA hGB hV hE 1
    (Eventually.of_forall fun j=>by simpa only[PhysicalNormalSequence.area,one_mul,ENNReal.coe_one] using hUpper j)
    (ENNReal.ofReal m) (ENNReal.ofReal_pos.mpr hm)
    (Eventually.of_forall hLower) T.b T.ε T.hb T.hε T.b_zero T.ε_zero
    (fun j=>d (j+I)) T.c₁pos hγ (Eventually.of_forall hNear)
    (fun j=>T.Ebad (j+I)) (fun j k=>T.Ebad_meas (j+I) k) ?_
    (fun j=>N (j+I)) (hN.comp hTail) (ENNReal.ofReal (max B 0)) ENNReal.ofReal_ne_top
    (Eventually.of_forall hBudget)
  intro k
  exact (hTail.eventually (T.physical k)).mono (fun j hj=>hj _ (hIn j))

end YauGap.Limit
