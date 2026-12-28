module

public import YauGap.Rotation.ProjectorVariableActualFlatCover
public import YauGap.Rotation.ProjectorVariableActualBadCover

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def projectorVariableVarianceGood {ι:Type*} (J:ι → Finset V) (r:ι → ℝ) (μ:Measure V)
    {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (P:V → F) (σ η:ℝ) (k:ι):Finset V:=
  (J k).filter fun x=>projectorVariance (μ.restrict (closedBall x (8*r k))) P ≤ η*(σ/r k)*(r k)^n

def projectorVariableBadUnion {ι:Type*} (I:Finset ι) (J G:ι → Finset V) (r:ι → ℝ):Set V:=
  ⋃ k ∈ I,⋃x ∈ J k\G k,closedBall x (8*r k)

set_option maxHeartbeats 1500000 in
/-- Literal bad union: choose discarded balls by true projector variance,
charge their actual costs to the original neighborhood short-pair budget,
then use the actual smooth union cutoff and selected intrinsic/ambient
dual argument. No bad-energy hypothesis or abstract cutoff is required. -/
theorem selected_projectorVariable_regroup_bad {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {ι:Type*} (I:ℕ → Finset ι) (J:ℕ → ι → Finset V)
    (S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ)
    (N:ℕ) {η Pair Mass B F Comp:ℝ} (hη:0<η) (hPair:0 ≤ Pair) (hMass:0 ≤ Mass)
    (hB:0 ≤ B) (hF:0 ≤ F) (hComp:0 ≤ Comp)
    (hr:∀i k,k ∈ I i → 0<r i k∧r i k ≤ 1/64)
    (hMax:Tendsto rMax atTop (𝓝 0)) (hrMax:∀i k,k ∈ I i → r i k ≤ rMax i)
    (hS:∀i k,k ∈ I i → IsClosed (S i k))
    (hJunit:∀i k,k ∈ I i → ∀x ∈ J i k,x ∈ unitSphere n)
    (hJDisj:∀i k,k ∈ I i → (((J i k : Finset V):Set V).PairwiseDisjoint (fun x=>ball x (r i k/5))))
    (hEnlarge:∀i k,k ∈ I i → ∀x ∈ J i k,closedBall x (16*r i k)⊆S i k)
    (hN:∀i q,((I i).filter fun k=>q ∈ S i k).card ≤ N)
    (hCompare:∀i k,k ∈ I i → ∀l ∈ I i,∀q ∈ S i k∩S i l,r i k ≤ Comp*r i l) :
    let Q:=P.filtered hn
    let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
    let G i:=projectorVariableVarianceGood (J i) (r i) (Q.area i) (PMat i) (P.σ i) η
    let bad i:=projectorVariableBadUnion (I i) (J i) (G i) (r i)
    (∀i,∑ k ∈ I i,(∫q in S i k,∫y in S i k,({y:V|dist q y ≤ 16*r i k}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(r i k)^(n+1)) ≤ Pair)  → 
    (∀i k,k ∈ I i → ∀x ∈ J i k,(Q.area i) (ball x (17*r i k)) ≤ ENNReal.ofReal (Mass*(P.σ i/r i k)*(17*r i k)^n))  → 
    (∀i q,q ∈ Q.M i → q ∈ ⋃k ∈ I i,S i k → |Q.f i q| ≤ B)  → 
    (∀i,(∫q in ⋃k ∈ I i,S i k,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) ≤ F)  → 
    (∀i k,k ∈ I i → ∀s q,q ∈ S i k → q ∈ region (Q.M i) (Q.c i) s  → 
      |(Q.B i).chambers s q| ≤ B ∧ ‖roundGradient ((Q.B i).chambers s) q‖ ≤ B/r i k)  → 
    Tendsto (fun i=>∫q in bad i,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) atTop (𝓝 0) := by
  intro Q PMat G bad hPairSum hMassBall hFval hFgrad hMult
  let β:=Σ _:ι,V
  let Jbad i k:=J i k\G i k
  let H i:Finset β:=(I i).sigma (Jbad i)
  let R (i:ℕ) (z:β):=r i z.1
  let L (i:ℕ) (z:β):=closedBall z.2 (8*R i z)
  let S' (i:ℕ) (z:β):=closedBall z.2 (16*R i z)
  let p (i:ℕ) (z:β):=projectorVariablePatchBump z.2 (8*R i z)
  have hG i k:G i k⊆J i k:=Finset.filter_subset _ _
  have hH i z (hz:z ∈ H i):z.1 ∈ I i∧z.2 ∈ J i z.1∧z.2 ∉ G i z.1:=by
    obtain ⟨hk,hj⟩:=Finset.mem_sigma.mp hz
    exact ⟨hk,(Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩
  have hSub i z (hz:z ∈ H i):S' i z⊆S i z.1:=hEnlarge i z.1 (hH i z hz).1 z.2 (hH i z hz).2.1
  let N₀:ℕ:=45^(n+2)
  let N₁:ℕ:=85^(n+2)
  have hOverlapL i k (hk:k ∈ I i) q:((J i k).filter fun x=>q ∈ closedBall x (8*r i k)).card ≤ N₀:=by
    have hh:=projectorVariable_equal_cover_overlap (J i k) (hr i k hk).1 (hJDisj i k hk) (L:=8) (by norm_num) q
    exact_mod_cast (show (((J i k).filter fun x=>q ∈ closedBall x (8*r i k)).card:ℝ) ≤ (45:ℝ)^(n+2) from by norm_num at hh ⊢; exact hh)
  have hOverlapS i k (hk:k ∈ I i) q:((J i k).filter fun x=>q ∈ closedBall x (16*r i k)).card ≤ N₁:=by
    have hh:=projectorVariable_equal_cover_overlap (J i k) (hr i k hk).1 (hJDisj i k hk) (L:=16) (by norm_num) q
    exact_mod_cast (show (((J i k).filter fun x=>q ∈ closedBall x (16*r i k)).card:ℝ) ≤ (85:ℝ)^(n+2) from by norm_num at hh ⊢; exact hh)
  have hNflat i q:((H i).filter fun z=>q ∈ S' i z).card ≤ N*N₁:=by
    apply projectorVariable_sigma_overlap (I i) (Jbad i) (S i) (fun k x=>closedBall x (16*r i k)) N N₁
      (fun k hk x hx=>hEnlarge i k hk x (Finset.mem_sdiff.mp hx).1) (hN i)
    intro k hk q
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hOverlapS i k hk q)
  have hBadSet i:MeasurableSet (bad i):=by
    apply Finset.measurableSet_biUnion
    intro k hk
    apply Finset.measurableSet_biUnion
    exact fun _ _=>isClosed_closedBall.measurableSet
  obtain ⟨D,hD,hBump⟩:=projectorVariable_patchBump_bounds n
  obtain ⟨Vol,hVol,hVolBound⟩:=projectorVariable_ball_volume_constant n
  have hBumpBounds i z (hz:z ∈ H i) q:
      ‖fderiv ℝ (p i z) q‖ ≤ D/R i z ∧ ‖fderiv ℝ (fderiv ℝ (p i z)) q‖ ≤ D/(R i z)^2:=by
    have hp:0<R i z:=(hr i z.1 (hH i z hz).1).1
    obtain ⟨h₀,h₁⟩:=(hBump z.2 (8*R i z) (by positivity)).2.2.2 q
    exact ⟨h₀.trans (div_le_div_of_nonneg_left hD hp (by linarith)),
      h₁.trans (div_le_div_of_nonneg_left hD (sq_pos_of_pos hp) (by nlinarith [sq_nonneg (R i z)]))⟩
  have hPairFlat i : (∑z ∈ H i,(∫q in L i z,∫y in L i z,‖PMat i q-PMat i y‖^2∂Q.area i∂Q.area i)/
      (P.σ i*(R i z)^(n+1))) ≤ (N₀:ℝ)*Pair:=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    have hLocal k (hk:k ∈ I i):
        (∑x ∈ Jbad i k,∫q in closedBall x (8*r i k),∫y in closedBall x (8*r i k),‖PMat i q-PMat i y‖^2∂Q.area i∂Q.area i) ≤ 
        (N₀:ℝ)*(∫q in S i k,∫y in S i k,({y:V|dist q y ≤ 16*r i k}).indicator (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i):=by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset:Jbad i k⊆J i k) ?_).trans
        (projectorVariable_pair_cover (PMat i) (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
          (fun q=>projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q) (Q.area i) (J i k)
          (S i k) (hS i k hk).measurableSet (hr i k hk).1 (fun x hx=>
            (closedBall_subset_closedBall (by linarith only [(hr i k hk).1])).trans (hEnlarge i k hk x hx)) N₀ (hOverlapL i k hk))
      intro x _ _
      exact setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _=>setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _=>sq_nonneg _
    rw [show H i=(I i).sigma (Jbad i) from rfl,Finset.sum_sigma]
    calc
      _ ≤ ∑k ∈ I i,(N₀:ℝ)*((∫q in S i k,∫y in S i k,({y:V|dist q y ≤ 16*r i k}).indicator
          (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(r i k)^(n+1))):=by
        apply Finset.sum_le_sum;intro k hk
        change (∑x ∈ Jbad i k,(∫q in closedBall x (8*r i k),∫y in closedBall x (8*r i k),‖PMat i q-PMat i y‖^2∂Q.area i∂Q.area i)/
          (P.σ i*(r i k)^(n+1))) ≤ _
        rw [←Finset.sum_div,←mul_div_assoc]
        exact div_le_div_of_nonneg_right (hLocal k hk) (mul_nonneg (P.hσ i).le (pow_nonneg (hr i k hk).1.le _))
      _ ≤ _:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hPairSum i) (by positivity)
  have hBadVar i z (hz:z ∈ H i):
      η*(P.σ i/R i z)*(R i z)^n ≤ projectorVariance ((Q.area i).restrict (L i z)) (PMat i):=by
    have hj: z.2 ∈ J i z.1:=(hH i z hz).2.1
    have hBad := (hH i z hz).2.2
    change z.2 ∉ (J i z.1).filter (fun x=>projectorVariance ((Q.area i).restrict (closedBall x (8*r i z.1))) (PMat i) ≤ 
      η*(P.σ i/r i z.1)*(r i z.1)^n) at hBad
    exact (le_of_lt (lt_of_not_ge fun h=>hBad (Finset.mem_filter.mpr ⟨hj,h⟩)))
  have hBigMass i z (hz:z ∈ H i):
      (Q.area i).real (S' i z) ≤ (Mass*17^n)*(P.σ i*(R i z)^n/R i z):=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    have hh: (Q.area i) (S' i z) ≤ ENNReal.ofReal (Mass*(P.σ i/R i z)*(17*R i z)^n):=
      (measure_mono (closedBall_subset_ball (by linarith only [(hr i z.1 (hH i z hz).1).1]))).trans
        (hMassBall i z.1 (hH i z hz).1 z.2 (hH i z hz).2.1)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq ?_
    have hp:0<R i z:=(hr i z.1 (hH i z hz).1).1
    have hs:=P.hσ i
    rw [ENNReal.toReal_ofReal (by positivity),mul_pow];ring
  have hBigUnion i:(⋃ z ∈ H i,S' i z)⊆⋃k ∈ I i,S i k:=by
    intro q hq
    obtain ⟨z,hz⟩:=mem_iUnion.mp hq
    obtain ⟨hzH,hqz⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨z.1,mem_iUnion.mpr ⟨(hH i z hzH).1,hSub i z hzH hqz⟩⟩
  refine selected_projectorVariable_badCover P hn H L S' R rMax p
    (fun i z=>projectorVariable_patchBump_smooth z.2 (8*R i z)) bad hBadSet (N*N₁)
    hη (by positivity : 0 ≤ (N₀:ℝ)*Pair) hB hD hComp hVol
    (show 0 ≤ Mass*17^n by positivity) hF
    (fun i z hz=>⟨(hr i z.1 (hH i z hz).1).1,(hr i z.1 (hH i z hz).1).2.trans (by norm_num)⟩)
    (fun i z hz=>hrMax i z.1 (hH i z hz).1) hMax
    (fun _ _ _=>isClosed_closedBall) ?_ hNflat ?_
    (fun i z hz q _=>hBumpBounds i z hz q) ?_ ?_ ?_ hBadVar hPairFlat hBigMass ?_ ?_ ?_
  · intro i z hz
    exact (hBump z.2 (8*R i z) (mul_pos (by norm_num) (hr i z.1 (hH i z hz).1).1)).2.2.1.trans
      (closedBall_subset_closedBall (by ring_nf;exact le_rfl))
  · intro i z hz w hw q hq
    exact hCompare i z.1 (hH i z hz).1 w.1 (hH i w hw).1 q ⟨hSub i z hz hq.1,hSub i w hw hq.2⟩
  · intro i z hz q
    exact ((hBump z.2 (8*R i z) (mul_pos (by norm_num) (hr i z.1 (hH i z hz).1).1)).1 q).1
  · intro i q hq
    obtain ⟨k,hk⟩:=mem_iUnion.mp hq
    obtain ⟨hkI,hq⟩:=mem_iUnion.mp hk
    obtain ⟨x,hx⟩:=mem_iUnion.mp hq
    obtain ⟨hxJ,hqx⟩:=mem_iUnion.mp hx
    exact ⟨⟨k,x⟩,Finset.mem_sigma.mpr ⟨hkI,hxJ⟩,
      (hBump x (8*r i k) (mul_pos (by norm_num) (hr i k hkI).1)).2.1 q hqx⟩
  · intro i z hz
    exact hVolBound (hJunit i z.1 (hH i z hz).1 z.2 (hH i z hz).2.1) (R i z) (hr i z.1 (hH i z hz).1).1 (hr i z.1 (hH i z hz).1).2
  · exact fun i q hq hu=>hFval i q hq (hBigUnion i hu)
  · intro i
    have hI:Integrable (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) (Q.area i):=
      ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
    exact (setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall (hBigUnion i))).trans (hFgrad i)
  · intro i z hz s q hq hs
    exact hMult i z.1 (hH i z hz).1 s q (hSub i z hz hq) hs

end YauGap.Rotation
