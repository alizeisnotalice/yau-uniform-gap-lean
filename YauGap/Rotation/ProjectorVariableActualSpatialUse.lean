module
public import YauGap.Rotation.ProjectorVariableActualSpatialLocal
public import YauGap.Rotation.ProjectorVariableActualSpatialMultiplier
public import YauGap.Rotation.ProjectorVariableActualLipSelect

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- Exactly the paper's geometric pair hypothesis on the actual closed
enlarged patches, with the actual Euclidean normal projector and real
scaled surface integral. Its producer is the independent angular
estimate, not a hypothesis about the signed dual pairings. -/
def ProjectorVariableSpatialPair (T:ActualSelectedSamplingFrame P hn) (d:ℝ):Prop:=
  let Q:=P.filtered (show 0<n by omega)
  let S:=projectorVariable_spatialS T d
  let PMat i:=projectorVariableMatrix (Q.M i) (Q.c i)
  ∃ cStar Pair:ℝ,0<cStar∧0≤Pair∧∀i,
    ∑ j∈T.F.I i,(∫q in S i j,∫y in S i j,({y:V|projectorVariableAngle q y<cStar*T.F.r i j}).indicator
      (fun y=>‖PMat i q-PMat i y‖^2) y∂Q.area i∂Q.area i)/(P.σ i*(T.F.r i j)^(n+1))≤Pair

/-- Real selected spatial coefficient application. The same family of
actual spatial cutoff, local scales and actual V occurs in all terms.
The uninserted output is unconditional; the inserted output uses only
the independent original angular-pair conclusion. The tests may be
arbitrary smooth normalized fields, not supported fields: the genuine
Lipschitz spatial coefficient supplies their support. -/
theorem selected_projectorVariable_actual_spatial_use (T:ActualSelectedSamplingFrame P hn)
    (ψ:ℝ→ℝ) {B:ℝ} (hB:0≤B) (hψB:∀t,|ψ t|≤B) {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (Y:ℕ→ℤ→V→V) (hY:∀i j,ContDiff ℝ ∞ (Y i j)) {K:ℝ} (hK:0≤K)
    (hVal:∀i j,j∈T.F.I i→(∫q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤K*(T.F.r i j)^2)
    (hJet:∀i j,j∈T.F.I i→(∫q,‖oneFormJetRep (Y i j) q‖^2∂sphereVolume n)≤K):
    let Q:=P.filtered (show 0<n by omega)
    let m i j (q:V):=T.F.chi i j q*ψ ((Q.B i).value q)
    (Tendsto (fun i=>(∑j∈T.F.I i,(∫q,m i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ
      ∂Q.area i)^2)/P.σ i) atTop (𝓝 0)) ∧
    ((∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
       ProjectorVariableSpatialPair T d)→
      ∀a b:Fin (n+2),Tendsto (fun i=>(∑j∈T.F.I i,
        (∫q,projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)*m i j q*
        ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0)):=by
  intro Q m
  obtain ⟨d,g,Mass,B₀,F,hd,hdSmall,hg,hMass,hB₀,hF,hA,hGrowth,hFval,hFgrad,hV,hMax⟩:=
    projectorVariable_actual_spatial_local T
  let S:=projectorVariable_spatialS T d
  let U:=projectorVariable_spatialU T d
  let A:=projectorVariable_spatialActive T
  let r:=T.F.r
  let I:=T.F.I
  let hn':0<n:=by omega
  obtain ⟨C,hC,hm⟩:=projectorVariable_spatial_multiplier_lip T ψ hB hψB hψ
  have hr i j (hj:j∈I i):0<r i j:=(T.F.scale i j hj).1
  have hAS i j (hj:j∈I i):A i j⊆unitSphere n:=inter_subset_left
  have hSmall i j (hj:j∈I i):cthickening (2*d*r i j) (A i j)⊆S i j:=
    cthickening_mono (by nlinarith only [mul_pos hd (hr i j hj)]) _
  have hSup i j (hj:j∈I i):r i j≤T.F.upper i:=by
    unfold I ActualSpatialCutoffFamily.I at hj
    split at hj
    · exact actualSpatialScaleList_upper (by linarith [T.F.lower_pos i,T.F.lower_le i]) hj
    · simp at hj
  have hPrepare (p:ℕ→V→ℝ) (hp:∀i,Measurable (p i)) (hpb:∀i q,|p i q|≤1):=
    projectorVariable_actual_lip_select P hn' I r Y hY A m p hd hB hC.le hK hr hAS
      (fun i j hj=>(hm i j hj).1) (fun i j hj q _=>(hm i j hj).2.1 q)
      (fun i j hj=>(hm i j hj).2.2) hp hpb hVal hJet
  constructor
  · obtain ⟨K₁,hK₁,Z,hZ,hSupp,hValue,hJet',hErr⟩:=hPrepare (fun _ _=>1) (fun _=>measurable_const) (fun _ _=>abs_one.le)
    have hDual:=selected_projectorVariable_finite_dual P hn' I Z hZ S 13
      (fun i j hj=>(hSupp i j hj).trans (hSmall i j hj))
      (fun i q _=>projectorVariable_spatial_overlap T hd hdSmall i q) hK₁
      (fun i j hj=>by rw [projectorVariable_jet_norm_sq];exact hJet' i j hj)
    have h:=projectorVariable_pair_approx_receiver I P.σ P.hσ
      (fun i j=>∫q,m i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)
      (fun i j=>∫q,⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i j) q⟫_ℝ∂Q.area i) hDual
      (by simpa only [one_mul] using hErr)
    exact h
  · intro hAngular a b
    obtain ⟨cStar,Pair,hStar,hPair,hPairSum⟩:=hAngular d hd hA
    let p i q:=projectorVariableMatrix (Q.M i) (Q.c i) q (a,b)
    have hp i:Measurable (p i):=(PiLp.continuous_apply 2 (fun _ :Fin (n+2)×Fin (n+2)=>ℝ) (a,b)).measurable.comp
      (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
    have hpb i q:|p i q|≤1:=(PiLp.norm_apply_le (projectorVariableMatrix (Q.M i) (Q.c i) q) (a,b)).trans
      (projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q)
    obtain ⟨K₁,hK₁,Z,hZ,hSupp,hValue,hJet',hErr⟩:=hPrepare p hp hpb
    have hZero i j (hj:j∈I i) q (hq:q∈unitSphere n) (hqU:q∉U i j):radialTangentField (Z i j) q=0:=by
      have hZq:Z i j q=0:=notMem_support.mp (fun h=>hqU ⟨hq,hSupp i j hj (subset_tsupport _ h)⟩)
      simp [radialTangentField,radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,hZq,roundProjection]
    have hDual:=selected_projectorVariable_geodesic_removal P hn' I Z hZ U S r T.F.upper a b 13 hK₁ hPair hMass.le hB₀.le hF
      (by norm_num : (0:ℝ)≤64) hg hd hStar hr hSup hMax
      (fun _ _ _=>isClosed_cthickening) (fun _ _ _=>inter_subset_left) hZero
      (fun i j hj x hx=>projectorVariable_spatial_enlarge T hd i j hj hx)
      (projectorVariable_spatial_overlap T hd hdSmall)
      (fun i j hj l hl q hq=>projectorVariable_spatial_compare T hd hdSmall i j hj l hl hq)
      hValue hJet' hPairSum hGrowth hFval hFgrad hV
    exact projectorVariable_pair_approx_receiver I P.σ P.hσ
      (fun i j=>∫q,p i q*m i j q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i)
      (fun i j=>∫q,p i q*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (Z i j) q⟫_ℝ∂Q.area i)
      hDual hErr

end YauGap.Rotation
