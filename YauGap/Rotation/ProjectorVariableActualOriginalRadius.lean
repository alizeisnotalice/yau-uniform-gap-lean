module

public import YauGap.Rotation.ProjectorVariableActualGeodesic

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

set_option maxHeartbeats 3000000 in
/-- The arbitrary original fixed growth, enlargement and strict angular-pair radii. The proof selects a common positive fraction and ignores only finitely many too-large indices. -/
theorem selected_projectorVariable_geodesic_removal {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {ι:Type*}
    (I:ℕ → Finset ι) (Y:ℕ → ι → V → V) (hY:∀i k,ContDiff ℝ ∞ (Y i k))
    (U S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ) (a b:Fin (n+2))
    (N:ℕ) {K Pair Mass B F Comp grow enlarge cStar:ℝ}
    (hK:0 ≤ K) (hPair:0 ≤ Pair) (hMass:0 ≤ Mass) (hB:0 ≤ B) (hF:0 ≤ F) (hComp:0 ≤ Comp)
    (hGrow:0<grow) (hEnlargePos:0<enlarge) (hStar:0<cStar)
    (hr:∀i k,k ∈ I i  →  0<r i k)
    (hrMax:∀i k,k ∈ I i  →  r i k ≤ rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hS:∀i k,k ∈ I i  →  IsClosed (S i k))
    (hU:∀i k,k ∈ I i  →  U i k⊆unitSphere n)
    (hSupport:∀i k,k ∈ I i  →  ∀q ∈ unitSphere n,q ∉ U i k → radialTangentField (Y i k) q=0)
    (hEnlarge:∀i k,k ∈ I i  →  ∀x ∈ U i k,closedBall x (enlarge*r i k)⊆S i k)
    (hN:∀i q,((I i).filter fun k=>q ∈ S i k).card ≤ N)
    (hCompare:∀i k,k ∈ I i  →  ∀l ∈ I i,∀q ∈ S i k∩S i l,r i k ≤ Comp*r i l)
    (hValue:∀i k,k ∈ I i  →  (∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n) ≤ K*(r i k)^2)
    (hJet:∀i k,k ∈ I i  →  (∫q,‖oneFormJetRep (Y i k) q‖^2∂sphereVolume n) ≤ K) :
    let Q:=P.filtered hn
    let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
    (∀i,∑ k ∈ I i,(∫q in S i k,∫y in S i k,({y:V|projectorVariableAngle q y < cStar*r i k}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(r i k)^(n+1)) ≤ Pair)  → 
    (∀i k,k ∈ I i  →  ∀q ∈ S i k, q ∈ unitSphere n  →  ∀l,0<l  →  l ≤ grow*r i k  → 
      (Q.area i) (ball q l) ≤ ENNReal.ofReal (Mass*(P.σ i/r i k)*l^n))  → 
    (∀i q,q ∈ Q.M i  →  q ∈ ⋃k ∈ I i,S i k  →  |Q.f i q| ≤ B)  → 
    (∀i,(∫q in ⋃k ∈ I i,S i k,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) ≤ F)  → 
    (∀i k,k ∈ I i  →  ∀s q,q ∈ S i k  →  q ∈ region (Q.M i) (Q.c i) s  → 
      |(Q.B i).chambers s q| ≤ B ∧ ‖roundGradient ((Q.B i).chambers s) q‖ ≤ B/r i k)  → 
    Tendsto (fun i=>(∑k ∈ I i,(∫q,PMat i q (a,b)*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  intro Q PMat hPairSum hGrowth hFval hFgrad hMult
  let d:ℝ:=min 1 (min (grow/32) (min (enlarge/16) (cStar/64)))
  have hd:0<d:=lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hd1:d≤1:=min_le_left _ _
  have hdg:d≤grow/32:=(min_le_right _ _).trans (min_le_left _ _)
  have hde:d≤enlarge/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hds:d≤cStar/64:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let s i k:=d*r i k
  let J i:=(I i).filter fun k=>s i k≤1/64
  have hsub i:J i⊆I i:=Finset.filter_subset _ _
  have hs i k (hk:k∈J i):0<s i k:=mul_pos hd (hr i k (hsub i hk))
  let K':ℝ:=K/d^2+K
  have hK':0≤K':=add_nonneg (div_nonneg hK (sq_nonneg _)) hK
  have hSR i k (hk:k∈J i): s i k ≤ r i k:=by
    dsimp [s];exact (mul_le_mul_of_nonneg_right hd1 (hr i k (hsub i hk)).le).trans_eq (one_mul _)
  have hMax':Tendsto (fun i=>d*rMax i) atTop (𝓝 0):=by simpa only [mul_zero] using tendsto_const_nhds.mul hMax
  have hKeep:∀ᶠ i in atTop,J i=I i:=by
    filter_upwards [hMax'.eventually_lt_const (by norm_num : (0:ℝ)<1/64)] with i hi
    apply Finset.filter_eq_self.mpr
    intro k hk
    exact (mul_le_mul_of_nonneg_left (hrMax i k hk) hd.le).trans hi.le
  have hSph i:∀ᵐ q∂Q.area i,q∈unitSphere n:=Q.area_ae_sphere i
  have hPairBound i:∑ k∈J i,(∫q in S i k,∫y in S i k,({y:V|dist q y≤16*s i k}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(s i k)^(n+1))≤d⁻¹^(n+1)*Pair:=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    let A k:ℝ:=(∫q in S i k,∫y in S i k,({y:V|projectorVariableAngle q y<cStar*r i k}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(r i k)^(n+1))
    have hA k (hk:k∈I i):0≤A k:=by
      apply div_nonneg (integral_nonneg fun q=>integral_nonneg fun y=>indicator_nonneg (fun _ _=>sq_nonneg _) y)
      exact mul_nonneg (P.hσ i).le (pow_nonneg (hr i k hk).le _)
    calc
      _≤∑k∈J i,d⁻¹^(n+1)*A k:=by
        apply Finset.sum_le_sum
        intro k hk
        have hrk:=hr i k (hsub i hk)
        have hcut:2*(16*s i k)<cStar*r i k:=by
          have hh:=mul_le_mul_of_nonneg_right hds hrk.le
          dsimp [s];nlinarith only [hh,mul_pos hStar hrk]
        have h:=projectorVariable_chord_pair_le_geodesic (PMat i)
          (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i)) (projectorVariableMatrix_bound (Q.hM i) (Q.hc i))
          (Q.area i) (hSph i) (S i k) hcut
        refine (div_le_div_of_nonneg_right h (mul_nonneg (P.hσ i).le (pow_nonneg (hs i k hk).le _))).trans_eq ?_
        dsimp [s,A]
        rw [mul_pow,inv_pow]
        field_simp [hd.ne',hrk.ne',(P.hσ i).ne'] <;> ring
      _=d⁻¹^(n+1)*∑k∈J i,A k:=by rw [Finset.mul_sum]
      _≤d⁻¹^(n+1)*Pair:=mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (hsub i) (fun k hk _=>hA k hk)).trans (hPairSum i))
        (pow_nonneg (inv_nonneg.mpr hd.le) _)
  have hValue' i k (hk:k∈J i):(∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n)≤K'*(s i k)^2:=by
    refine (hValue i k (hsub i hk)).trans ?_
    have he: (K/d^2)*(s i k)^2=K*(r i k)^2:=by dsimp [s];field_simp [hd.ne'] <;> ring
    rw [←he]
    exact mul_le_mul_of_nonneg_right (by dsimp [K'];linarith only [hK]) (sq_nonneg _)
  have hJet' i k (hk:k∈J i):(∫q,‖oneFormJetRep (Y i k) q‖^2∂sphereVolume n)≤K':=
    (hJet i k (hsub i hk)).trans (by dsimp [K'];linarith only [div_nonneg hK (sq_nonneg d)])
  have hR:= selected_projectorVariable_actual_removal P hn J Y hY U S s (fun i=>d*rMax i) a b N hK'
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.le) (n+1)) hPair) hMass hB hF hComp
    (fun i k hk=>⟨hs i k hk,(Finset.mem_filter.mp hk).2⟩)
    (fun i k hk=>mul_le_mul_of_nonneg_left (hrMax i k (hsub i hk)) hd.le) hMax'
    (fun i k hk=>hS i k (hsub i hk)) (fun i k hk=>hU i k (hsub i hk))
    (fun i k hk=>hSupport i k (hsub i hk)) (fun i k hk x hx=>
      (closedBall_subset_closedBall (by dsimp [s];nlinarith only [mul_le_mul_of_nonneg_right hde (hr i k (hsub i hk)).le])).trans
        (hEnlarge i k (hsub i hk) x hx))
    (fun i q=>(Finset.card_le_card (Finset.filter_subset_filter _ (hsub i))).trans (hN i q))
    (fun i k hk l hl q hq=>by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_left (hCompare i k (hsub i hk) l (hsub i hl) q hq) hd.le])
    hValue' hJet'
  have hBound i k (hk:k∈J i) q (hq:q∈S i k) (hqS:q∈unitSphere n) l (hl:0<l) (hll:l≤32*s i k):
      (Q.area i) (ball q l) ≤ ENNReal.ofReal (Mass*(P.σ i/s i k)*l^n):=by
    have hrk:=hr i k (hsub i hk)
    have hll':l≤grow*r i k:=hll.trans (by dsimp [s];nlinarith only [mul_le_mul_of_nonneg_right hdg hrk.le])
    refine (hGrowth i k (hsub i hk) q hq hqS l hl hll').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (P.hσ i).le (hs i k hk) (hSR i k hk)) hMass) (pow_nonneg hl.le _)
  have hset i:(⋃k∈J i,S i k)⊆⋃k∈I i,S i k:=by
    intro q hq
    rcases mem_iUnion.mp hq with ⟨k,hk⟩
    rcases mem_iUnion.mp hk with ⟨hk,hq⟩
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hsub i hk,hq⟩⟩
  have hm i k (hk:k∈J i) side q (hq:q∈S i k) (hq':q∈region (Q.M i) (Q.c i) side):
      |(Q.B i).chambers side q|≤B ∧ ‖roundGradient ((Q.B i).chambers side) q‖≤B/s i k:=by
    obtain ⟨h₁,h₂⟩:=hMult i k (hsub i hk) side q hq hq'
    exact ⟨h₁,h₂.trans (div_le_div_of_nonneg_left hB (hs i k hk) (hSR i k hk))⟩
  have hGrad i:(∫q in ⋃k∈J i,S i k,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤F:=by
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    have hI:Integrable (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) (Q.area i):=
      ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
    exact (setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall (hset i))).trans (hFgrad i)
  apply (hR hPairBound hBound (fun i q hq hq' => hFval i q hq (hset i hq')) hGrad hm).congr'
  filter_upwards [hKeep] with i hi
  rw [hi]

end YauGap.Rotation
