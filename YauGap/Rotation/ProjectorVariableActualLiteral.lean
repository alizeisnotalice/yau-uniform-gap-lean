module

public import YauGap.Rotation.ProjectorVariableActualOriginalRadius
public import YauGap.Rotation.ProjectorVariableActualProduct

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

set_option maxHeartbeats 3000000 in
/-- Original supported smooth scalar coefficient, actual spherical angle and all finite variable radii. Each entry of the normal projector uses the same selected charge and physical area measure. -/
theorem selected_projectorVariable_literal_inserted {M:ℕ → Set V} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {ι:Type*}
    (I:ℕ → Finset ι) (Y:ℕ → ι → V → V) (hY:∀i k,ContDiff ℝ ∞ (Y i k))
    (coef:ℕ→ι→V→ℝ) (hcoef:∀i k,ContDiff ℝ ∞ (coef i k))
    (U S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (rMax:ℕ → ℝ) (a b:Fin (n+2))
    (N:ℕ) {K Pair Mass B F Comp grow enlarge cStar Ccoef:ℝ}
    (hK:0 ≤ K) (hPair:0 ≤ Pair) (hMass:0 ≤ Mass) (hB:0 ≤ B) (hF:0 ≤ F) (hComp:0 ≤ Comp)
    (hCoef:0≤Ccoef)
    (hGrow:0<grow) (hEnlargePos:0<enlarge) (hStar:0<cStar)
    (hr:∀i k,k ∈ I i  →  0<r i k)
    (hrMax:∀i k,k ∈ I i  →  r i k ≤ rMax i) (hMax:Tendsto rMax atTop (𝓝 0))
    (hS:∀i k,k ∈ I i  →  IsClosed (S i k))
    (hU:∀i k,k ∈ I i  →  U i k⊆unitSphere n)
    (hSupport:∀i k,k ∈ I i  →  ∀q ∈ unitSphere n,q ∉ U i k → radialTangentField (Y i k) q=0)
    (hEnlarge:∀i k,k ∈ I i  →  ∀x ∈ U i k,closedBall x (enlarge*r i k)⊆S i k)
    (hN:∀i q,((I i).filter fun k=>q ∈ S i k).card ≤ N)
    (hCompare:∀i k,k ∈ I i  →  ∀l ∈ I i,∀q ∈ S i k∩S i l,r i k ≤ Comp*r i l)
    (hCoefVal:∀i k,k∈I i→∀q∈unitSphere n,|coef i k q|≤Ccoef)
    (hCoefGrad:∀i k,k∈I i→∀q∈unitSphere n,‖roundGradient (coef i k) q‖≤Ccoef/r i k)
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
    Tendsto (fun i=>(∑k ∈ I i,(∫q,PMat i q (a,b)*coef i k q*⟪surfaceGradient (Q.M i) (Q.f i) q,
      radialTangentField (Y i k) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) := by
  intro Q PMat hPairSum hGrowth hFval hFgrad hMult
  let Z i k (q:V):=coef i k q•Y i k q
  have hZ i k:ContDiff ℝ ∞ (Z i k):=(hcoef i k).smul (hY i k)
  have hZero i k (hk:k∈I i) q (hq:q∈unitSphere n) (hqu:q∉U i k):radialTangentField (Z i k) q=0:=by
    rw [show Z i k=(fun y=>coef i k y•Y i k y) from rfl,radialTangentField_smul]
    change radialExtension (coef i k) q•radialTangentField (Y i k) q=0
    rw [hSupport i k hk q hq hqu,smul_zero]
  have hB' :0≤4*Ccoef^2*K:=by positivity
  have hV i k (hk:k∈I i):(∫q,‖radialTangentField (Z i k) q‖^2∂sphereVolume n) ≤ 4*Ccoef^2*K*(r i k)^2:=by
    have hI:Integrable (fun q=>‖radialTangentField (Y i k) q‖^2) (sphereVolume n):=
      (projectorVariable_radialValue_memLp (hY i k)).integrable_norm_pow (by decide)
    have hI':Integrable (fun q=>‖radialTangentField (Z i k) q‖^2) (sphereVolume n):=
      (projectorVariable_radialValue_memLp (hZ i k)).integrable_norm_pow (by decide)
    calc
      _≤ ∫q,Ccoef^2*‖radialTangentField (Y i k) q‖^2∂sphereVolume n:=by
        apply integral_mono_ae hI' (hI.const_mul _)
        filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet] with q hq
        rw [show Z i k=(fun y=>coef i k y•Y i k y) from rfl,radialTangentField_smul]
        change ‖radialExtension (coef i k) q•radialTangentField (Y i k) q‖^2 ≤ _
        rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hCoefVal i k hk q hq) 2) (sq_nonneg _)
      _= Ccoef^2*(∫q,‖radialTangentField (Y i k) q‖^2∂sphereVolume n):=integral_const_mul _ _
      _≤ Ccoef^2*(K*(r i k)^2):=mul_le_mul_of_nonneg_left (hValue i k hk) (sq_nonneg _)
      _≤ _:=by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg Ccoef) hK) (sq_nonneg (r i k))]
  have hJ i k (hk:k∈I i):(∫q,‖oneFormJetRep (Z i k) q‖^2∂sphereVolume n) ≤ 4*Ccoef^2*K:=by
    rw [←projectorVariable_jet_norm_sq (Z i k) (hZ i k)]
    refine projectorVariable_product_jet_budget (hcoef i k) (hY i k) (hr i k hk) hCoef hK
      (hCoefVal i k hk) (hCoefGrad i k hk) (hValue i k hk) ?_
    rw [projectorVariable_jet_norm_sq];exact hJet i k hk
  have h:=selected_projectorVariable_geodesic_removal P hn I Z hZ U S r rMax a b N hB'
    hPair hMass hB hF hComp hGrow hEnlargePos hStar hr hrMax hMax hS hU hZero hEnlarge hN hCompare hV hJ
    hPairSum hGrowth hFval hFgrad hMult
  apply h.congr
  intro i
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply integral_congr_ae
  filter_upwards [Q.area_ae_sphere i] with q hq
  rw [show Z i k=(fun y=>coef i k y•Y i k y) from rfl,radialTangentField_smul]
  change PMat i q (a,b)*⟪surfaceGradient (Q.M i) (Q.f i) q,radialExtension (coef i k) q•radialTangentField (Y i k) q⟫_ℝ=_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,real_inner_smul_right]
  ring

end YauGap.Rotation
