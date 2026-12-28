module
public import YauGap.Hodge.ActualProductTestTraceBudgetPoint

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

/-- Actual square norms of the two literal differentiated factors
and of the full scalar residual test under the same compact source
derivative. Only the real positive-band intrinsic gradient enters. -/
theorem actualProduct_profile_trace_budgets {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {f j:V→ℝ}(hf:ContDiff ℝ ∞ f)(hj:ContDiff ℝ ∞ j)
    (A:ActualChamberExtension hM hc j hj)
    (a χ:ι→V→ℝ)(d:ι→V→V)(P:∀k,ActualProductTraceData M (a k) (d k))
    (haDiff:∀k,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a k)) x)
    (K:ι→ℝ≥0)(hχ:∀k,LipschitzOnWith (K k) (χ k) (unitSphere n))
    (φ:ι→ℝ→ℝ)(hφ:∀k,ContDiff ℝ ∞ (φ k))
    {C L κ:ℝ}(hC:0≤C)(hL:0≤L)(N:ℕ)
    (hRange:∀k x,0≤χ k x∧χ k x≤1)
    (hOverlap:∀x∈M,((univ:Finset ι).filter (fun k=>χ k x≠0)).card≤N)
    (hBand:∀x∈M,∀k,χ k x≠0→f x∈Icc (1/4:ℝ) 4)
    (ha:∀x∈M,∀k,χ k x≠0→|a k x|≤C)
    (hp:∀k u,|deriv (φ k) u|≤L)
    (hq:∀k u,|deriv (deriv (φ k)) u|≤L):
    let μ:=ENNReal.ofReal κ•surfaceMeasure M
    let bf(k:ι)(x:V):=χ k x*deriv (φ k) (f x)
    let bw(k:ι)(x:V):=χ k x*deriv (φ k) (A.value x)
    let Yf:=actualProductTrace M a bf
    let Yj:=actualProductTrace M a bw
    let Xf:=actualProductTraceOther a d bf
    let S:Set V:={x|f x∈Icc (1/4:ℝ) 4}
    let B:=∑k,∫x,‖intrinsicTraceGradient M (χ k) x‖^2∂μ
    let D:=∑k,∫x,‖d k x‖^2∂μ
    let EF:=∫x in S,‖surfaceGradient M f x‖^2∂μ
    let EJ:=∫x in S,‖surfaceGradient M j x‖^2∂μ
    (∫x,‖Yj x‖^2∂μ)≤2*(C*L)^2*((N:ℝ)*B+(N:ℝ)^2*EJ)∧
    (∫x,‖Yf x+Xf x‖^2∂μ)≤2*(2*(C*L)^2*((N:ℝ)*B+(N:ℝ)^2*EF)+L^2*(N:ℝ)*D):=by
  classical
  dsimp only
  let μ:=ENNReal.ofReal κ•surfaceMeasure M
  let S:Set V:={x|f x∈Icc (1/4:ℝ) 4}
  let Df:=surfaceGradient M f
  let Dj:=surfaceGradient M j
  let bf(k:ι)(x:V):=χ k x*deriv (φ k) (f x)
  let bw(k:ι)(x:V):=χ k x*deriv (φ k) (A.value x)
  let Yf:=actualProductTrace M a bf
  let Yj:=actualProductTrace M a bw
  let Xf:=actualProductTraceOther a d bf
  let B(x:V):ℝ:=∑k,‖intrinsicTraceGradient M (χ k) x‖^2
  let D(x:V):ℝ:=∑k,‖d k x‖^2
  let EF:V→ℝ:=S.indicator (fun x=>‖Df x‖^2)
  let EJ:V→ℝ:=S.indicator (fun x=>‖Dj x‖^2)
  have hMμ:∀ᵐ x∂μ,x∈M:=(ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet).filter_mono
    (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  have hS:MeasurableSet S:=hf.continuous.measurable isClosed_Icc.measurableSet
  have hDf:MemLp Df 2 μ:=(memLp_surfaceGradient hM (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hDj:MemLp Dj 2 μ:=(memLp_surfaceGradient hM (hj.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hEF:Integrable EF μ:=hDf.norm.integrable_sq.indicator hS
  have hEJ:Integrable EJ μ:=hDj.norm.integrable_sq.indicator hS
  have hχG(k:ι):MemLp (intrinsicTraceGradient M (χ k)) 2 μ:=
    (actualProduct_sphereLip_trace_memLp hM hc (hχ k)).smul_measure ENNReal.ofReal_ne_top
  have hB:Integrable B μ:=integrable_finsetSum _ (fun k _=>(hχG k).norm.integrable_sq)
  have hd(k:ι):MemLp (d k) 2 μ:=by
    obtain ⟨_,J,_,hJ,_,_⟩:=actualProduct_trace_strong hM (P k)
    exact ((memLp_congr_ae hJ).mp (Lp.memLp J)).smul_measure ENNReal.ofReal_ne_top
  have hD:Integrable D μ:=integrable_finsetSum _ (fun k _=>(hd k).norm.integrable_sq)
  choose Kf hKf using fun k=>(actualProduct_profile_cutoff_deriv_lip (hf:=hf) A (hχ k) (hφ k)).1
  choose Kj hKj using fun k=>(actualProduct_profile_cutoff_deriv_lip (hf:=hf) A (hχ k) (hφ k)).2
  have hYf:MemLp Yf 2 μ:=
    (actualProduct_profile_fields_memLp hM hc a bf (fun k=>(P k).toActualProductWeakCoefficientData) Kf hKf).1.smul_measure ENNReal.ofReal_ne_top
  have hYj:MemLp Yj 2 μ:=
    (actualProduct_profile_fields_memLp hM hc a bw (fun k=>(P k).toActualProductWeakCoefficientData) Kj hKj).1.smul_measure ENNReal.ofReal_ne_top
  obtain ⟨PT⟩:=actualProduct_scalarSum_data hM hc a bf d P haDiff Kf hKf
  have hYX:MemLp (fun x=>Yf x+Xf x) 2 μ:=by
    obtain ⟨_,J,_,hJ,_,_⟩:=actualProduct_trace_strong hM PT
    exact ((memLp_congr_ae hJ).mp (Lp.memLp J)).smul_measure ENNReal.ofReal_ne_top
  have hX:MemLp Xf 2 μ:=(memLp_congr_ae (show (fun x=>Yf x+Xf x)-Yf=ᵐ[μ] Xf from ae_of_all _ fun x=>by simp)).mp (hYX.sub hYf)
  have hChainF:∀ᵐ x∂μ,∀k,intrinsicTraceGradient M (bf k) x=
    deriv (φ k) (f x)•intrinsicTraceGradient M (χ k) x+(χ k x*deriv (deriv (φ k)) (f x))•Df x:=
    (ae_all_iff.mpr (fun k=>actualProduct_profile_intrinsic_chain hM hf (hχ k) (hφ k))).filter_mono (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  have hChainJ:∀ᵐ x∂μ,∀k,intrinsicTraceGradient M (bw k) x=
    deriv (φ k) (j x)•intrinsicTraceGradient M (χ k) x+(χ k x*deriv (deriv (φ k)) (j x))•Dj x:=
    (ae_all_iff.mpr (fun k=>actualProduct_profile_chamber_intrinsic hM hc hj A (hχ k) (hφ k))).filter_mono (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  have hFact (v:V→V)(Z:V→V)(R:V→ℝ)(w:V→ℝ)
      (hR:R=S.indicator (fun x=>‖v x‖^2))
      (hEq:∀ᵐ x∂μ,Z x=∑k,a k x•(deriv (φ k) (w x)•intrinsicTraceGradient M (χ k) x+
          (χ k x*deriv (deriv (φ k)) (w x))•v x)):
      ∀ᵐ x∂μ,‖Z x‖^2≤2*(C*L)^2*((N:ℝ)*B x+(N:ℝ)^2*R x):=by
    filter_upwards[hMμ,hEq] with x hx he
    have h:=actualProduct_profile_trace_square (fun k=>a k x) (fun k=>χ k x)
      (fun k=>deriv (φ k) (w x)) (fun k=>deriv (deriv (φ k)) (w x))
      (fun k=>intrinsicTraceGradient M (χ k) x) (v x) (Z x)
      N hC hL (fun k=>hRange k x) (fun k=>actualSpatial_intrinsic_zero hM (fun y=>(hRange k y).1))
      (ha x hx) (hOverlap x hx) (hBand x hx) (fun k=>hp k (w x)) (fun k=>hq k (w x)) he
    simpa only[hR,S,indicator_apply,Set.mem_setOf_eq,B] using h
  have hYF':∀ᵐ x∂μ,‖Yf x‖^2≤2*(C*L)^2*((N:ℝ)*B x+(N:ℝ)^2*EF x):=by
    apply hFact Df Yf EF f rfl
    filter_upwards[hChainF] with x h
    simp only[Yf,actualProductTrace,h]
  have hYJ':∀ᵐ x∂μ,‖Yj x‖^2≤2*(C*L)^2*((N:ℝ)*B x+(N:ℝ)^2*EJ x):=by
    apply hFact Dj Yj EJ j rfl
    filter_upwards[hChainJ] with x h
    simp only[Yj,actualProductTrace,h]
  have hXF':∀ᵐ x∂μ,‖Xf x‖^2≤L^2*(N:ℝ)*D x:=by
    filter_upwards[hMμ] with x hx
    exact actualProduct_profile_other_square (fun k=>χ k x) (fun k=>deriv (φ k) (f x)) (fun k=>d k x)
      N hL (fun k=>hRange k x) (hOverlap x hx) (fun k=>hp k (f x))
  have hInt(Z:V→V)(R:V→ℝ)(hZ:MemLp Z 2 μ)(hR:Integrable R μ)
      (h:∀ᵐ x∂μ,‖Z x‖^2≤2*(C*L)^2*((N:ℝ)*B x+(N:ℝ)^2*R x)):
      (∫x,‖Z x‖^2∂μ)≤2*(C*L)^2*((N:ℝ)*(∫x,B x∂μ)+(N:ℝ)^2*(∫x,R x∂μ)):=by
    have hi:Integrable (fun x=>(N:ℝ)*B x+(N:ℝ)^2*R x) μ:=(hB.const_mul _).add (hR.const_mul _)
    refine (integral_mono_ae hZ.norm.integrable_sq (hi.const_mul _) h).trans_eq ?_
    rw[integral_const_mul,integral_add (hB.const_mul (N:ℝ)) (hR.const_mul ((N:ℝ)^2)),integral_const_mul,integral_const_mul]
  have hJbd:=hInt Yj EJ hYj hEJ hYJ'
  have hFbd:=hInt Yf EF hYf hEF hYF'
  have hXbd:(∫x,‖Xf x‖^2∂μ)≤L^2*(N:ℝ)*(∫x,D x∂μ):=by
    exact (integral_mono_ae hX.norm.integrable_sq (hD.const_mul _) hXF').trans_eq (integral_const_mul _ _)
  have hComb:(∫x,‖Yf x+Xf x‖^2∂μ)≤2*((∫x,‖Yf x‖^2∂μ)+(∫x,‖Xf x‖^2∂μ)):=by
    have hi:Integrable (fun x=>‖Yf x‖^2+‖Xf x‖^2) μ:=hYf.norm.integrable_sq.add hX.norm.integrable_sq
    refine (integral_mono_ae hYX.norm.integrable_sq (hi.const_mul (2:ℝ)) ?_).trans_eq ?_
    · filter_upwards with x
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith only[sq_nonneg (‖Yf x‖-‖Xf x‖)])
    · rw[integral_const_mul,integral_add hYf.norm.integrable_sq hX.norm.integrable_sq]
  have hBInt:(∫x,B x∂μ)=∑k,∫x,‖intrinsicTraceGradient M (χ k) x‖^2∂μ:=
    integral_finsetSum _ (fun k _=>(hχG k).norm.integrable_sq)
  have hDInt:(∫x,D x∂μ)=∑k,∫x,‖d k x‖^2∂μ:=
    integral_finsetSum _ (fun k _=>(hd k).norm.integrable_sq)
  have hEFInt:(∫x,EF x∂μ)=∫x in S,‖Df x‖^2∂μ:=integral_indicator hS
  have hEJInt:(∫x,EJ x∂μ)=∫x in S,‖Dj x‖^2∂μ:=integral_indicator hS
  rw[hBInt,hEJInt] at hJbd
  rw[hBInt,hEFInt] at hFbd
  rw[hDInt] at hXbd
  exact ⟨hJbd,hComb.trans (mul_le_mul_of_nonneg_left (add_le_add hFbd hXbd) (by norm_num))⟩

end YauGap.Hodge
