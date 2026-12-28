module

public import YauGap.Rotation.ProjectorVariableActualRegroupBad
public import YauGap.Rotation.ProjectorVariableActualNestedEnergy
public import YauGap.Rotation.ProjectorVariableActualRegroupBudget
public import YauGap.Rotation.ProjectorVariableActualRegroupMean

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

set_option maxHeartbeats 3000000 in
/-- Removing a variable projector, for the same chosen physical charge
and arbitrary genuine supported smooth tests at the original finite
radii. The radii here are the fixed small multiple of the paper's
original radii used for its local smoothing and spatial cover.
All finite subcovers, smoothing budgets, means, bad cutoff/gradient
energy and the two ordered thresholds are constructed in the proof. -/
theorem selected_projectorVariable_actual_removal {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {ι:Type*}
    (I:ℕ → Finset ι) (Y:ℕ → ι → V → V) (hY:∀i k,ContDiff ℝ ∞ (Y i k))
    (U S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ) (a b:Fin (n+2))
    (N:ℕ) {K Pair Mass B F Comp:ℝ}
    (hK:0 ≤ K) (hPair:0 ≤ Pair) (hMass:0 ≤ Mass) (hB:0 ≤ B) (hF:0 ≤ F) (hComp:0 ≤ Comp)
    (hr:∀i k,k ∈ I i  →  0<r i k ∧ r i k ≤ 1/64)
    (hrMax:∀i k,k ∈ I i  →  r i k ≤ rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hS:∀i k,k ∈ I i  →  IsClosed (S i k))
    (hU:∀i k,k ∈ I i  →  U i k⊆unitSphere n)
    (hSupport:∀i k,k ∈ I i  →  ∀q ∈ unitSphere n,q ∉ U i k → radialTangentField (Y i k) q=0)
    (hEnlarge:∀i k,k ∈ I i  →  ∀x ∈ U i k,closedBall x (16*r i k)⊆S i k)
    (hN:∀i q,((I i).filter fun k=>q ∈ S i k).card ≤ N)
    (hCompare:∀i k,k ∈ I i  →  ∀l ∈ I i,∀q ∈ S i k∩S i l,r i k ≤ Comp*r i l)
    (hValue:∀i k,k ∈ I i  →  (∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n) ≤ K*(r i k)^2)
    (hJet:∀i k,k ∈ I i  →  (∫q,‖oneFormJetRep (Y i k) q‖^2∂sphereVolume n) ≤ K) :
    let Q:=P.filtered hn
    let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
    (∀i,∑ k ∈ I i,(∫q in S i k,∫y in S i k,({y:V|dist q y ≤ 16*r i k}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(r i k)^(n+1)) ≤ Pair)  → 
    (∀i k,k ∈ I i  →  ∀q ∈ S i k, q ∈ unitSphere n  →  ∀l,0<l  →  l ≤ 32*r i k  → 
      (Q.area i) (ball q l) ≤ ENNReal.ofReal (Mass*(P.σ i/r i k)*l^n))  → 
    (∀i q,q ∈ Q.M i  →  q ∈ ⋃k ∈ I i,S i k  →  |Q.f i q| ≤ B)  → 
    (∀i,(∫q in ⋃k ∈ I i,S i k,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) ≤ F)  → 
    (∀i k,k ∈ I i  →  ∀s q,q ∈ S i k  →  q ∈ region (Q.M i) (Q.c i) s  → 
      |(Q.B i).chambers s q| ≤ B ∧ ‖roundGradient ((Q.B i).chambers s) q‖ ≤ B/r i k)  → 
    Tendsto (fun i=>(∑k ∈ I i,(∫q,PMat i q (a,b)*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  intro Q PMat hPairSum hGrowth hFval hFgrad hMult
  obtain ⟨C,hC,hPrep⟩:=projectorVariable_actual_radius_prep n
  let N₀:ℕ:=45^(n+2)
  let E:ℝ:=(N:ℝ)*(N₀:ℝ)*F
  let T:ℝ:=2*C*Mass*K
  let d i:=surfaceGradient (Q.M i) (Q.f i)
  let p i q:=PMat i q (a,b)
  have hE:0 ≤ E:=by dsimp [E];positivity
  have hT:0 ≤ T:=by dsimp [T];positivity
  let target i:=(∑k ∈ I i,(∫q,p i q*⟪d i q,radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/P.σ i
  change Tendsto target atTop (𝓝 0)
  apply projector_tendsto_of_ordered_thresholds (A:=4*T*E) (by positivity)
    (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (P.hσ i).le)
  intro ε hε hε'
  let κ i k:=Mass*(P.σ i/r i k)
  have hμ i:∀ᵐ q∂Q.area i,q ∈ Q.M i:=Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
  have hSphere i:∀ᵐ q∂Q.area i,q ∈ unitSphere n:=(hμ i).mono fun q hq=>(Q.hM i).2.2.1 q hq
  have hPrepLocal i k (hk:k ∈ I i):Nonempty (ProjectorVariableRadiusPrep (Y i k) (U i k) (r i k) ε (κ i k) C (Q.area i)):=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    exact hPrep (hY i k) (hU i k hk) (hSupport i k hk) (hr i k hk).1 (hr i k hk).2 hε hε'.le
      (by dsimp [κ];exact mul_nonneg hMass (div_nonneg (P.hσ i).le (hr i k hk).1.le)) (hSphere i)
      (fun x hx q hq l hl hll=>hGrowth i k hk q ((hEnlarge i k hk x hx)
        (closedBall_subset_closedBall (by linarith only [(hr i k hk).1]) hq.2)) hq.1 l hl (hll.trans (by linarith only [(hr i k hk).1])))
  let prep i k (hk:k ∈ I i):=Classical.choice (hPrepLocal i k hk)
  let J i k:=if hk:k ∈ I i then (prep i k hk).I else ∅
  let Fo i k:=if hk:k ∈ I i then (prep i k hk).original else 0
  let Zo i k:=if hk:k ∈ I i then (prep i k hk).smooth else 0
  let supSq i k:=if hk:k ∈ I i then (prep i k hk).supSq else 0
  let L (i:ℕ) (k:ι) (x:V):=closedBall x (8*r i k)
  have hJ i k (hk:k ∈ I i):J i k=(prep i k hk).I:=dif_pos hk
  have hFo i k (hk:k ∈ I i):Fo i k=(prep i k hk).original:=dif_pos hk
  have hZo i k (hk:k ∈ I i):Zo i k=(prep i k hk).smooth:=dif_pos hk
  have hSupEq i k (hk:k ∈ I i):supSq i k=(prep i k hk).supSq:=dif_pos hk
  have hZ i k x:ContDiff ℝ ∞ (Zo i k x):=by
    by_cases hk:k ∈ I i
    · rw [hZo i k hk];exact (prep i k hk).smooth_smooth x
    · simp only [Zo,dif_neg hk,Pi.zero_apply];exact contDiff_const
  have hO i k x (hk:k ∈ I i):ContDiff ℝ ∞ (Fo i k x):=by
    rw [hFo i k hk];exact (prep i k hk).original_smooth x
  have hJsub i k (hk:k ∈ I i): ((J i k : Finset V):Set V)⊆U i k:=by rw [hJ i k hk];exact (prep i k hk).centers
  have hDisj i k (hk:k ∈ I i):(((J i k : Finset V):Set V).PairwiseDisjoint (fun x=>ball x (r i k/5))) :=by
    rw [hJ i k hk];exact (prep i k hk).disjoint
  have hN₀ i k (hk:k ∈ I i) q:((J i k).filter fun x=>q ∈ L i k x).card ≤ N₀:=by
    have hh:=projectorVariable_equal_cover_overlap (J i k) (hr i k hk).1 (hDisj i k hk) (L:=8) (by norm_num) q
    exact_mod_cast (show (((J i k).filter fun x=>q ∈ L i k x).card:ℝ) ≤ (45:ℝ)^(n+2) from by norm_num at hh ⊢; exact hh)
  have hLsub i k (hk:k ∈ I i) x (hx:x ∈ J i k):L i k x⊆S i k:=
    (closedBall_subset_closedBall (by linarith only [(hr i k hk).1])).trans (hEnlarge i k hk x (hJsub i k hk hx))
  have hZsupp i k (hk:k ∈ I i) x (hx:x ∈ J i k) q (hq:q ∈ unitSphere n) (ho:q ∉ L i k x):Zo i k x q=0:=by
    rw [hZo i k hk];exact (prep i k hk).smooth_support x (hJ i k hk ▸ hx) q hq ho
  have hFsupp i k (hk:k ∈ I i) x (hx:x ∈ J i k) q (hq:q ∈ unitSphere n) (ho:q ∉ L i k x):radialTangentField (Fo i k x) q=0:=by
    rw [hFo i k hk]
    exact (prep i k hk).original_support x (hJ i k hk ▸ hx) q hq
      (fun h=>ho (closedBall_subset_closedBall (by linarith only [(hr i k hk).1]) h))
  have hSum i k (hk:k ∈ I i) q (hq:q ∈ unitSphere n):
      ∑x ∈ J i k,radialTangentField (Fo i k x) q=radialTangentField (Y i k) q:=by
    rw [hJ i k hk,hFo i k hk];exact (prep i k hk).original_sum q hq
  have hInvValue i k (hk:k ∈ I i):(r i k)⁻¹ ^ 2*(∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n) ≤ K:=by
    exact (mul_le_mul_of_nonneg_left (hValue i k hk) (sq_nonneg _)).trans_eq (by field_simp [(hr i k hk).1.ne'] <;> ring)
  have hLocalJ i k (hk:k ∈ I i):(∑x ∈ J i k,∫q,‖oneFormJetRep (Zo i k x) q‖^2∂sphereVolume n) ≤ 3*C*K:=by
    rw [hJ i k hk,hZo i k hk]
    refine (prep i k hk).smooth_jet.trans ?_
    rw [show 3*C*K=C*(3*K) by ring]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [add_mul,one_mul]
    have hr1 : r i k ≤ (1:ℝ) := (hr i k hk).2.trans (by norm_num)
    have hv:K*(r i k)^2 ≤ K:=by
      have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i k hk).1.le hr1 2) hK
      simpa only [one_pow,mul_one] using hh
    linarith only [(hValue i k hk).trans hv,hInvValue i k hk,hJet i k hk]
  have hErr i k (hk:k ∈ I i):(∑x ∈ J i k,∫q in L i k x,‖Zo i k x q-radialTangentField (Fo i k x) q‖^2∂Q.area i) ≤ T*ε*P.σ i:=by
    rw [hJ i k hk,hZo i k hk,hFo i k hk]
    refine (prep i k hk).error.trans ?_
    have h:=add_le_add (hInvValue i k hk) (hJet i k hk)
    exact (mul_le_mul_of_nonneg_left h (by dsimp [κ];exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hε.le) (mul_nonneg hMass (div_nonneg (P.hσ i).le (hr i k hk).1.le))) (hr i k hk).1.le)).trans_eq (by dsimp [T,κ];field_simp [(hr i k hk).1.ne'] <;> ring)
  have hRet i k (hk:k ∈ I i):(∑x ∈ J i k,∫q in L i k x,‖Zo i k x q‖^2∂Q.area i) ≤ T*P.σ i:=by
    rw [hJ i k hk,hZo i k hk]
    refine (prep i k hk).retained.trans ?_
    have hh:(∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n)/r i k ≤ K*r i k:=
      (div_le_div_of_nonneg_right (hValue i k hk) (hr i k hk).1.le).trans_eq (by field_simp [(hr i k hk).1.ne'] <;> ring)
    exact (mul_le_mul_of_nonneg_left (add_le_add hh (mul_le_mul_of_nonneg_left (hJet i k hk) (hr i k hk).1.le))
      (by dsimp [κ];exact mul_nonneg hC.le (mul_nonneg hMass (div_nonneg (P.hσ i).le (hr i k hk).1.le)))).trans_eq (by dsimp [κ,T];field_simp [(hr i k hk).1.ne'] <;> ring)
  let Cε:=C*K/ε^(n+1)
  have hCε:0 ≤ Cε:=by dsimp [Cε];positivity
  have hSupSum i k (hk:k ∈ I i):(r i k)^(n+1)*∑x ∈ J i k,supSq i k x ≤ Cε*(r i k)^2:=by
    have h: (ε*r i k)^(n+1)*∑x ∈ J i k,supSq i k x ≤ C*K*(r i k)^2:=by
      rw [hJ i k hk,hSupEq i k hk]
      exact (prep i k hk).sup_sum.trans ((mul_le_mul_of_nonneg_left (hValue i k hk) hC.le).trans_eq (by ring))
    rw [mul_pow,mul_assoc] at h
    rw [show Cε*(r i k)^2=(C*K*(r i k)^2)/ε^(n+1) by dsimp [Cε];ring]
    apply (le_div_iff₀ (pow_pos hε _)).mpr
    rw [mul_comm]
    exact h
  have hSup0 i k (hk:k ∈ I i) x (hx:x ∈ J i k):0 ≤ supSq i k x:=by
    rw [hSupEq i k hk];exact (prep i k hk).sup_nonneg x (hJ i k hk ▸ hx)
  have hSupBound i k (hk:k ∈ I i) x (hx:x ∈ J i k) q:‖Zo i k x q‖^2 ≤ supSq i k x:=by
    rw [hZo i k hk,hSupEq i k hk];exact (prep i k hk).sup_bound x (hJ i k hk ▸ hx) q
  refine ⟨4*E*Cε,by positivity,?_⟩
  intro η hη
  let G i:=projectorVariableVarianceGood (J i) (r i) (Q.area i) (PMat i) (P.σ i) η
  let bad i:=projectorVariableBadUnion (I i) (J i) (G i) (r i)
  have hG i k:G i k⊆J i k:=Finset.filter_subset _ _
  have hBadSet i:MeasurableSet (bad i):=by
    apply Finset.measurableSet_biUnion;intro k hk;apply Finset.measurableSet_biUnion
    exact fun _ _=>isClosed_closedBall.measurableSet
  have hBad:=selected_projectorVariable_regroup_bad P hn I J S r rMax N hη hPair hMass hB hF hComp hr hMax hrMax hS
    (fun i k hk x hx=>hU i k hk (hJsub i k hk hx)) hDisj
    (fun i k hk x hx=>hEnlarge i k hk x (hJsub i k hk hx)) hN hCompare hPairSum
    (fun i k hk x hx=>hGrowth i k hk x
      (hEnlarge i k hk x (hJsub i k hk hx) (mem_closedBall_self (mul_nonneg (by norm_num) (hr i k hk).1.le)))
      (hU i k hk (hJsub i k hk hx)) (17*r i k) (mul_pos (by norm_num) (hr i k hk).1) (by linarith only [(hr i k hk).1]))
    hFval hFgrad hMult
  let m i k x:=projectorMean ((Q.area i).restrict (L i k x)) (PMat i) (a,b)
  have hm i k x:|m i k x| ≤ 1:=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    exact projectorVariable_actual_mean_entry (Q.hM i) (Q.hc i) ((Q.area i).restrict (L i k x)) a b
  have hMeanJet i k (hk:k ∈ I i):(∑x ∈ G i k,∫q,‖oneFormJetRep (Zo i k x) q‖^2∂sphereVolume n) ≤ 3*C*K:=
    (Finset.sum_le_sum_of_subset_of_nonneg (hG i k) fun x _ _=>integral_nonneg fun _=>sq_nonneg _).trans (hLocalJ i k hk)
  have hMean:=selected_projectorVariable_regroup_mean P hn I G Zo hZ m (fun i k _ j _=>hm i k j)
    L S (fun _ _ _ _ _=>isClosed_closedBall) hS
    (fun i k hk j hj=>hLsub i k hk j (hG i k hj))
    (fun i k hk j hj=>hZsupp i k hk j (hG i k hj)) N N₀ (fun i q _=>hN i q)
    (fun i k hk q _=>(Finset.card_le_card (Finset.filter_subset_filter _ (hG i k))).trans (hN₀ i k hk q))
    (show 0 ≤ 3*C*K by positivity) hMeanJet
  let Ebad i:=(∫q in bad i,‖d i q‖^2∂Q.area i)
  let Emean i:=∑k ∈ I i,(∑x ∈ G i k,m i k x*(∫q,⟪d i q,Zo i k x q⟫_ℝ∂Q.area i))^2
  let e i:=4*(T*((N:ℝ)*(N₀:ℝ))*Ebad i+Emean i/P.σ i)
  have he:Tendsto e atTop (𝓝 0):=by
    simpa only [e,mul_zero,zero_add] using ((hBad.const_mul (T*((N:ℝ)*(N₀:ℝ)))).add hMean).const_mul 4
  refine ⟨e,he,Eventually.of_forall fun i=>?_⟩
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hd:MemLp (d i) 2 μ:=(memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hp:Measurable (p i):=(PiLp.continuous_apply 2 (fun _ :Fin (n+2)×Fin (n+2)=>ℝ) (a,b)).measurable.comp
    (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
  have hpb q:|p i q| ≤ 1:=(PiLp.norm_apply_le (PMat i q) (a,b)).trans (projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q)
  have hFmem k (hk:k ∈ I i) x (hx:x ∈ J i k):MemLp (radialTangentField (Fo i k x)) 2 μ:=by
    have hCont:=projectorVariable_radial_continuousOn_sphere (hO i k x hk)
    have hmeas:=hCont.aestronglyMeasurable (μ:=μ) (isCompact_unitSphere n).measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem (hSphere i)] at hmeas
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 (projectorVariable_integrable_sphere_supported hCont (hSphere i))
  have hZmem k x:MemLp (Zo i k x) 2 μ:=
    (memLp_two_iff_integrable_sq_norm (hZ i k x).continuous.aestronglyMeasurable).2
      (projectorVariable_integrable_sphere_supported (hZ i k x).continuous.continuousOn (hSphere i))
  have hEtotal:(∑k ∈ I i,∑x ∈ J i k,∫q in L i k x,‖d i q‖^2∂μ) ≤ E:=by
    have hUmeas:MeasurableSet (⋃k ∈ I i,S i k):=Finset.measurableSet_biUnion (I i) fun k hk=>(hS i k hk).measurableSet
    refine (projectorVariable_nested_overlap_energy (I i) (J i) (S i) (L i) hUmeas (fun q=>‖d i q‖^2)
      (hd.integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _)
      (fun k hk=>(hS i k hk).measurableSet) (fun _ _ _ _=>isClosed_closedBall.measurableSet)
      (fun k hk x hx q hq=>⟨hLsub i k hk x hx hq,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hLsub i k hk x hx hq⟩⟩⟩)
      N N₀ (hN i) (hN₀ i)).trans ?_
    exact mul_le_mul_of_nonneg_left (hFgrad i) (by positivity)
  have hBadTotal:(∑k ∈ I i,∑x ∈ J i k\G i k,∫q in L i k x,‖d i q‖^2∂μ) ≤ (N:ℝ)*(N₀:ℝ)*Ebad i:=by
    exact projectorVariable_nested_overlap_energy (I i) (fun k=>J i k\G i k) (S i) (L i) (hBadSet i) (fun q=>‖d i q‖^2)
      (hd.integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _)
      (fun k hk=>(hS i k hk).measurableSet) (fun _ _ _ _=>isClosed_closedBall.measurableSet)
      (fun k hk x hx q hq=>⟨hLsub i k hk x (Finset.mem_sdiff.mp hx).1 hq,
        mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hq⟩⟩⟩⟩⟩)
      N N₀ (hN i) (fun k hk q=>(Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hN₀ i k hk q))
  have hVar k (hk:k ∈ I i) x (hx:x ∈ G i k):
      (∫q in L i k x,‖p i q-m i k x‖^2∂μ) ≤ η*(P.σ i/r i k)*(r i k)^n:=by
    let ν:=μ.restrict (L i k x)
    have hMat:= (projectorVariableMatrix_memLp (Q.hM i) (Q.hc i) μ).mono_measure (Measure.restrict_le_self : ν ≤ μ)
    have hh:=projectorVariance_matrix_entry_le ν hMat a b
    rw [projectorVariance,←projectorMean_matrix_entry ν (hMat.integrable (by norm_num)) a b] at hh
    have hv:projectorVariance ν (PMat i) ≤ η*(P.σ i/r i k)*(r i k)^n:=(Finset.mem_filter.mp hx).2
    exact hh.trans hv
  have hBudget:=projectorVariable_regroup_four_budget n (μ:=μ) (I i) (J i) (G i) (L i)
    (fun k=>radialTangentField (Y i k)) (fun k x=>radialTangentField (Fo i k x)) (Zo i) (d i) (p i) (m i)
    (r i) (supSq i) hη.le (P.hσ i).le hCε (fun k hk=>(hr i k hk).1)
    (mul_nonneg (mul_nonneg hT hε.le) (P.hσ i).le) (mul_nonneg hT (P.hσ i).le) hp hpb hd (fun k _=>hG i k)
    hFmem (fun k _ x _=>hZmem k x) (fun k _ j _=>hm i k j) (fun _ _ _ _=>isClosed_closedBall.measurableSet)
    (fun k hk x hx=>(hSphere i).mono fun q hq ho=>hFsupp i k hk x hx q hq ho)
    (fun k hk x hx=>(hSphere i).mono fun q hq ho=>hZsupp i k hk x hx q hq ho)
    (fun k hk=>(hSphere i).mono fun q hq=>(hSum i k hk q hq).symm)
    (fun k hk=>by simpa only [norm_sub_rev] using hErr i k hk) (hRet i) hEtotal (by
      convert hBadTotal using 1
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_sdiff]
      · intro x hx; rfl) hVar
    (fun k hk x hx=>hSup0 i k hk x (hG i k hx))
    (fun k hk x hx q _=>hSupBound i k hk x (hG i k hx) q)
    (fun k hk=>((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (hG i k)
      (fun x hx _=>hSup0 i k hk x hx)) (pow_nonneg (hr i k hk).1.le (n+1)))).trans (hSupSum i k hk))
    (show (∑k ∈ I i,(∑x ∈ G i k,m i k x*(∫q,⟪d i q,Zo i k x q⟫_ℝ∂μ))^2) ≤ Emean i from le_rfl)
  apply (div_le_iff₀ (P.hσ i)).mpr
  exact hBudget.trans_eq (by dsimp [e,target,T];field_simp [(P.hσ i).ne'];ring)

end YauGap.Rotation
