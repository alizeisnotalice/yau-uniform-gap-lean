module
public import YauGap.Rotation.IncrementSelectedDsplit
public import YauGap.Rotation.IncrementAngularGraphInput
public import YauGap.Rotation.ProfileTangentialDualLipProduct

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)} {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 2000000

def angularIncrementSelectedLead (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:V):V:=
  let Q:=P.filtered (show 0<n by omega)
  (Q.κ i) • (Φ (Q.f i q) • intrinsicTraceGradient (Q.M i) (T.F.A i j) q)

def angularIncrementSelectedErr (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(q:V):V:=
  let Q:=P.filtered (show 0<n by omega)
  (Q.κ i) • ((T.F.A i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/max (1/4:ℝ) (Q.f i q)))•
    surfaceGradient (Q.M i) (Q.f i) q)

theorem AngularIncrementGraph.Jsplit {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ)(hΦ:ContDiff ℝ ∞ Φ):
    let Q:=P.filtered (show 0<n by omega)
    ∀ᵐ q:S∂sphericalSurfaceMeasure (Q.M i),
      actualPoissonH1JN (Q.hM i) A.Bg q-angularIncrementActualProfileMultiplier T.F i j Φ q•
        actualPoissonH1JN (Q.hM i) A.Bf q=
      angularIncrementSelectedLead T i j Φ q+angularIncrementSelectedErr T i j Φ q:=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  let κ:=Q.κ i
  let χ:=T.F.A i j
  let f:=Q.f i
  let ξ:=angularIncrementActualProfileMultiplier T.F i j Φ
  let M:=Q.M i
  let G:=angularIncrementGValue T i j Φ
  let φ:ℝ→ℝ:=fun s=>κ*Φ s
  have hφ:ContDiff ℝ ∞ φ:=contDiff_const.mul hΦ
  have hG: (fun q:V=>χ q*φ (f q))=G:=by funext q;unfold G angularIncrementGValue φ χ f κ;ring
  have hGraph:A.Bg=actualLipschitzGraph (Q.hM i) (Q.hc i) G A.targetLip:=
    actualLipschitzGraph_eqOn (Q.hM i) (Q.hc i) A.gLip A.targetLip A.equal_trace
  have hJg:(actualPoissonH1JN (Q.hM i) A.Bg:S→V)=ᵐ[sphericalSurfaceMeasure M]
      fun q=>intrinsicTraceGradient M G q:=by
    rw [hGraph]
    exact actualPoissonH1JN_lipschitz_ae (Q.hM i) (Q.hc i) A.targetLip
  have hFsm:ContDiff ℝ ∞ (incrementSelectedFValue P hn i):=(incrementSelectedScaledCharge P (show 0<n by omega) i).hb
  have hJf:(actualPoissonH1JN (Q.hM i) A.Bf:S→V)=ᵐ[sphericalSurfaceMeasure M]
      fun q=>intrinsicTraceGradient M (incrementSelectedFValue P hn i) q:=
    actualPoissonH1JN_lipschitz_ae (Q.hM i) (Q.hc i) A.fLip
  have hProd:=profileLip_intrinsic_product (Q.hM i) A.χLip (Q.hf i) hφ
  rw [hG] at hProd
  have hProdN:=normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map (Q.hM i)) hProd
  have hFval:incrementSelectedFValue P hn i=fun q:V=>κ*f q:=by
    funext q;exact increment_selected_charge_value P (show 0<n by omega) i q
  have hFgrad(q:V)(hq:q∈M):intrinsicTraceGradient M (incrementSelectedFValue P hn i) q=κ•surfaceGradient M f q:=by
    rw [actualSpatial_intrinsic_smooth_eq (Q.hM i) hFsm hq,hFval]
    have hs:HasDerivAt (fun x:ℝ=>κ*x) κ (f q):=by simpa using (hasDerivAt_id' (f q)).const_mul κ
    exact surfaceGradient_scalar_comp ((Q.hf i).differentiable (by simp) q) hs
  have hd(t:ℝ):deriv φ t=κ*deriv Φ t:=by
    have h:=((hΦ.differentiable (by simp) t).hasDerivAt).const_mul κ
    exact h.deriv
  filter_upwards [hJg,hJf,hProdN,sphericalSurfaceMeasure_ae (Q.hM i)] with q hg hf hp hq
  change actualPoissonH1JN (Q.hM i) A.Bg q-ξ q•actualPoissonH1JN (Q.hM i) A.Bf q=
    angularIncrementSelectedLead T i j Φ q+angularIncrementSelectedErr T i j Φ q
  change intrinsicTraceGradient M G q=φ (f q)•intrinsicTraceGradient M χ q+
    (χ q*deriv φ (f q))•surfaceGradient M f q at hp
  rw [hg,hf,hFgrad q hq,hp,hd]
  have hξv:ξ q=χ q*Φ (f q)/max (1/4:ℝ) (f q):=by
    unfold ξ angularIncrementActualProfileMultiplier
    rw [(Q.B i).eqOn_value hq]
  rw [hξv]
  unfold angularIncrementSelectedLead angularIncrementSelectedErr
  dsimp only [φ,κ,χ,f,M]
  simp only [smul_smul,sub_mul,add_smul,sub_smul]
  module

theorem AngularIncrementGraph.lead_support {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ){d:ℝ}:
    let Q:=P.filtered (show 0<n by omega)
    ∀ᵐ q:S∂sphericalSurfaceMeasure (Q.M i),(q:V)∉angularIncrementWall T d i j→
      angularIncrementSelectedLead T i j Φ q=0∧angularIncrementSelectedErr T i j Φ q=0:=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  filter_upwards [sphericalSurfaceMeasure_ae (Q.hM i)] with q hq hnP
  have hz:T.F.A i j q=0:=by
    by_contra hnz
    exact hnP ⟨hq,fun h0=>hnz (by unfold ActualSpatialCutoffFamily.A;rw[h0];norm_num)⟩
  have hd:=actualSpatial_intrinsic_zero (Q.hM i) (fun x=>(angularA_range T i j x).1) hz
  change angularIncrementSelectedLead T i j Φ q=0∧angularIncrementSelectedErr T i j Φ q=0
  change (Q.κ i)•(Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.A i j) q)=0 ∧
    (Q.κ i)•((T.F.A i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/max (1/4:ℝ) (Q.f i q)))•
    surfaceGradient (Q.M i) (Q.f i) q)=0
  rw [hd,hz]
  simp

theorem AngularIncrementGraph.lead_err_memLp {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:AngularIncrementGraph T i j Φ)(hΦ:ContDiff ℝ ∞ Φ):
    let Q:=P.filtered (show 0<n by omega)
    MemLp (fun q:S=>angularIncrementSelectedLead T i j Φ q) 2 (sphericalSurfaceMeasure (Q.M i)) ∧
    MemLp (fun q:S=>angularIncrementSelectedErr T i j Φ q) 2 (sphericalSurfaceMeasure (Q.M i)):=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  let m:=sphericalSurfaceMeasure (Q.M i)
  let ξ:=angularIncrementActualProfileMultiplier T.F i j Φ
  let h(x:S):ℝ:=Q.κ i*Φ (Q.f i x)
  have hCh:Continuous h:=continuous_const.mul ((hΦ.continuous.comp (Q.hf i).continuous).comp continuous_subtypeVal)
  obtain ⟨L₀,hL₀,hB⟩:=continuous_sphere_bounded hCh
  have hh:MemLp h ∞ m:=memLp_top_of_bound hCh.aestronglyMeasurable L₀ (ae_of_all _ hB)
  have hdχ:MemLp (fun q:S=>intrinsicTraceGradient (Q.M i) (T.F.A i j) q) 2 m:=
    (Lp.memLp (actualPoissonH1JN (Q.hM i) (actualLipschitzGraph (Q.hM i) (Q.hc i) _ A.χLip))).ae_eq
      (actualPoissonH1JN_lipschitz_ae (Q.hM i) (Q.hc i) A.χLip)
  have hl:MemLp (fun q:S=>angularIncrementSelectedLead T i j Φ q) 2 m:=
    (hh.smul hdχ).ae_eq (ae_of_all _ fun q=>by
      change (Q.κ i*Φ (Q.f i q))•intrinsicTraceGradient (Q.M i) (T.F.A i j) q=
        Q.κ i•Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.A i j) q
      rw [smul_smul])
  have hξC:Continuous (fun q:S=>ξ q):=A.ξLip.continuousOn.comp_continuous continuous_subtypeVal
    (fun q=>mem_sphere_zero_iff_norm.mp q.property)
  obtain ⟨K,hK,hξB⟩:=continuous_sphere_bounded hξC
  have hξ:MemLp (fun q:S=>ξ q) ∞ m:=memLp_top_of_bound hξC.aestronglyMeasurable K (ae_of_all _ hξB)
  let D(q:S):V:=actualPoissonH1JN (Q.hM i) A.Bg q-ξ q•actualPoissonH1JN (Q.hM i) A.Bf q
  have hD:MemLp D 2 m:=(Lp.memLp _).sub (hξ.smul (Lp.memLp _))
  refine ⟨hl,(hD.sub hl).ae_eq ?_⟩
  filter_upwards [A.Jsplit hΦ] with q hq
  change D q-angularIncrementSelectedLead T i j Φ q=angularIncrementSelectedErr T i j Φ q
  rw [show D q=angularIncrementSelectedLead T i j Φ q+angularIncrementSelectedErr T i j Φ q from hq]
  abel

end YauGap.Rotation
