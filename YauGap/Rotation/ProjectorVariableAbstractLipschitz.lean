module
public import YauGap.Rotation.ProjectorVariableAbstractLiteral
public import YauGap.Rotation.ProjectorVariableAbstractLipSelect
public import YauGap.Rotation.ProjectorVariableAbstractProduct
public import YauGap.Rotation.ProjectorVariableActualTensorComponents

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" =>  LocalAmbient n

set_option maxHeartbeats 3000000 in
/-- Standalone original Lemma 5.2, including real Lipschitz ambient
multipliers with scale-relative derivative bound, arbitrary smooth volume
tests, and (only for the additional insertion) the actual centered
intrinsic defect and angular pair bound. No selected spectral chain is used. -/
theorem abstract_projectorVariable_lipschitz (Q:ProjectorVariableAbstractData n)(hn:0 < n)(hSmall:Q.Small hn)
    {ι:Type*} (I:ℕ → Finset ι) (Y:ℕ → ι → V → V) (hY:∀i k,ContDiff ℝ ∞ (Y i k))
    (coef:ℕ → ι → V → ℝ) (U S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ)
    (N:ℕ) {K C L enlarge:ℝ} (hK:0 ≤ K) (hC:0 ≤ C) (hL:0 ≤ L) (hEnlargePos:0 < enlarge)
    (hr:∀i k,k ∈ I i → 0 < r i k) (hrMax:∀i k,k ∈ I i → r i k ≤ rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hS:∀i k,k ∈ I i → IsClosed (S i k)) (hU:∀i k,k ∈ I i → U i k ⊆ unitSphere n)
    (hSupport:∀i k,k ∈ I i → ∀q ∈ unitSphere n,q ∉ U i k → coef i k q=0)
    (hEnlarge:∀i k,k ∈ I i → ∀x ∈ U i k,closedBall x (enlarge*r i k) ⊆ S i k)
    (hN:∀i q,((I i).filter fun k=> q ∈ S i k).card ≤ N)
    (hCoefVal:∀i k,k ∈ I i → ∀q ∈ unitSphere n,|coef i k q| ≤ C)
    (hCoefLip:∀i k,k ∈ I i → LipschitzOnWith ((L/r i k).toNNReal) (coef i k) (unitSphere n))
    (hValue:∀i k,k ∈ I i → (∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n) ≤ K*(r i k)^2)
    (hJet:∀i k,k ∈ I i → (∫q,‖oneFormJetRep (Y i k) q‖^2∂sphereVolume n) ≤ K):
    Tendsto (fun i=> (∑k ∈ I i,(∫q,coef i k q*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/Q.σ i) atTop (𝓝 0) ∧
    (∀ (hCent:Q.Centered) (a b:Fin (n+2)) {Pair Mass B F Comp grow cStar:ℝ},
      0 ≤ Pair → 0 ≤ Mass → 0 ≤ B → 0 ≤ F → 0 ≤ Comp → 0 < grow → 0 < cStar → 
      (∀i k,k ∈ I i → ∀l ∈ I i,∀q ∈ S i k∩S i l,r i k ≤ Comp*r i l) → 
      (∀i,∑ k ∈ I i,(∫q in S i k,∫y in S i k,({y:V|projectorVariableAngle q y < cStar*r i k}).indicator
        (fun y=> ‖projectorVariableMatrix (Q.M i) (Q.c i) q-projectorVariableMatrix (Q.M i) (Q.c i) y‖^2)
          y∂Q.area i∂Q.area i)/(Q.σ i*(r i k)^(n+1)) ≤ Pair) → 
      (∀i k,k ∈ I i → ∀q ∈ S i k,q ∈ unitSphere n → ∀l,0 < l → l ≤ grow*r i k → 
        Q.area i (ball q l) ≤ ENNReal.ofReal (Mass*(Q.σ i/r i k)*l^n)) → 
      (∀i q,q ∈ Q.M i → q ∈ ⋃k ∈ I i,S i k → |Q.f i q| ≤ B) → 
      (∀i,(∫q in ⋃k ∈ I i,S i k,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i) ≤ F) → 
      (∀i k,k ∈ I i → ∀s q,q ∈ S i k → q ∈ region (Q.M i) (Q.c i) s → 
         |(Q.B i).chambers s q| ≤ B∧‖roundGradient ((Q.B i).chambers s) q‖ ≤ B/r i k) → 
      Tendsto (fun i=> (∑k ∈ I i,(∫q,projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)*coef i k q*
        ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/Q.σ i) atTop (𝓝 0)) := by
  let d:ℝ:=enlarge/8
  have hd:0 < d:=by positivity
  let U' i k:=unitSphere n∩cthickening (2*d*r i k) (U i k)
  have hE i k (hk:k ∈ I i) q (hq:q ∈ cthickening (2*d*r i k) (U i k)):
      closedBall q (d*r i k) ⊆ S i k:=by
    have hh:=cthickening_subset_iUnion_closedBall_of_lt (U i k)
      (show 0 < 3*d*r i k by exact mul_pos (mul_pos (by norm_num) hd) (hr i k hk)) (show 2*d*r i k < 3*d*r i k by nlinarith only [mul_pos hd (hr i k hk)])
    obtain ⟨x,hx,hqx⟩:=mem_iUnion₂.mp (hh hq)
    intro y hy
    apply hEnlarge i k hk x hx
    rw [mem_closedBall] at hy hqx ⊢
    refine (dist_triangle y q x).trans ?_
    dsimp [d] at *
    nlinarith only [hy,hqx,mul_pos hEnlargePos (hr i k hk)]
  have hSub i k (hk:k ∈ I i):cthickening (2*d*r i k) (U i k) ⊆ S i k:=by
    intro q hq
    exact hE i k hk q hq (mem_closedBall_self (mul_nonneg hd.le (hr i k hk).le))
  have hPrepare (p:ℕ → V → ℝ) (hp:∀i,Measurable (p i)) (hpb:∀i q,|p i q| ≤ 1):=
    abstract_projectorVariable_lip_select Q I r Y hY U coef p hd hC hL hK hr hU hCoefLip hCoefVal hSupport hp hpb hValue hJet
  constructor
  · obtain ⟨K₁,hK₁,Z,hZ,hSupp,hV,hJ,hErr⟩:=hPrepare (fun _ _=> 1) (fun _=> measurable_const) (fun _ _=> abs_one.le)
    have hDual:=abstract_projectorVariable_finite_dual Q hn hSmall I Z hZ S N
      (fun i k hk=> (hSupp i k hk).trans (hSub i k hk)) (fun i q _=> hN i q)
      hK₁ (fun i k hk=> by rw [projectorVariable_jet_norm_sq];exact hJ i k hk)
    exact projectorVariable_pair_approx_receiver I Q.σ Q.hσ
      (fun i j=> ∫q,coef i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)
      (fun i j=> ∫q,⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i j) q⟫_ℝ∂Q.area i)
      hDual (by simpa only [one_mul] using hErr)
  · intro hCent a b Pair Mass B F Comp grow cStar hPair hMass hB hF hComp hGrow hStar hCompare hPairSum hGrowth hFval hFgrad hMult
    let p i q:=projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)
    have hp i:Measurable (p i):=(PiLp.continuous_apply 2 (fun _ :Fin (n+2)×Fin (n+2)=> ℝ) (a,b)).measurable.comp
      (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
    have hpb i q:|p i q| ≤ 1:=(PiLp.norm_apply_le (projectorVariableMatrix (Q.M i) (Q.c i) q) (a,b)).trans
      (projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q)
    obtain ⟨K₁,hK₁,Z,hZ,hSupp,hV,hJ,hErr⟩:=hPrepare p hp hpb
    have hZero i k (hk:k ∈ I i) q (hq:q ∈ unitSphere n) (hqU:q ∉ U' i k):radialTangentField (Z i k) q=0:=by
      have hZq:Z i k q=0:=notMem_support.mp (fun h=> hqU ⟨hq,hSupp i k hk (subset_tsupport _ h)⟩)
      simp [radialTangentField,radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,hZq,roundProjection]
    have hDual:=abstract_projectorVariable_geodesic_removal Q hn hSmall hCent I Z hZ U' S r rMax a b N hK₁ hPair hMass hB hF hComp
      hGrow hd hStar hr hrMax hMax hS (fun _ _ _=> inter_subset_left) hZero
      (fun i k hk x hx=> hE i k hk x hx.2) hN hCompare hV hJ hPairSum hGrowth hFval hFgrad hMult
    exact projectorVariable_pair_approx_receiver I Q.σ Q.hσ
      (fun i j=> ∫q,p i q*coef i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)
      (fun i j=> ∫q,p i q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i j) q⟫_ℝ∂Q.area i)
      hDual hErr

end YauGap.Rotation
