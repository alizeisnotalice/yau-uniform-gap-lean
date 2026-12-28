module
public import YauGap.Hodge.ActualProductTestReplacementMemLp

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

theorem actualProduct_profile_cutoff_deriv_lip {M:Set V}{c:Round n→Bool}{hM:Hypersurface M}
    {hc:GlobalSides (wall M) c}{f j:V→ℝ}{hf:ContDiff ℝ ∞ f}{hj:ContDiff ℝ ∞ j}
    (A:ActualChamberExtension hM hc j hj){χ:V→ℝ}{K:ℝ≥0}(hχ:LipschitzOnWith K χ (unitSphere n))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∃L:ℝ≥0,LipschitzOnWith L (fun x=>χ x*deriv φ (f x)) (unitSphere n))∧
    (∃L:ℝ≥0,LipschitzOnWith L (fun x=>χ x*deriv φ (A.value x)) (unitSphere n)):=by
  have hd:ContDiff ℝ ∞ (deriv φ):=(contDiff_infty_iff_deriv.mp hφ).2
  exact ⟨(actualProduct_profile_cutoff_factors (hf:=hf) A χ hχ hd).1,
    (actualProduct_profile_cutoff_factors (hf:=hf) A χ hχ hφ).2⟩

/-- Actual fixed-surface substitution for the same compact-potential
coefficients, with explicit true band, exceptional weight, trace and
cutoff energies. The number of nonzero cutoffs, not the total list
length, is the overlap constant. -/
theorem actualProduct_profile_replacement_fixed {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {f j:V→ℝ}(hf:ContDiff ℝ ∞ f)(hj:ContDiff ℝ ∞ j)
    (A:ActualChamberExtension hM hc j hj)
    (a χ:ι→V→ℝ)(P:∀k,ActualProductWeakCoefficientData M (a k))
    (K:ι→ℝ≥0)(hχ:∀k,LipschitzOnWith (K k) (χ k) (unitSphere n))
    (φ:ι→ℝ→ℝ)(hφ:∀k,ContDiff ℝ ∞ (φ k))
    {C L κ:ℝ}(hC:0≤C)(hL:0≤L)(hκ:0≤κ)(N:ℕ)
    (hRange:∀k x,0≤χ k x∧χ k x≤1)
    (hOverlap:∀x∈M,((univ:Finset ι).filter (fun k=>χ k x≠0)).card≤N)
    (hBand:∀x∈M,∀k,χ k x≠0→f x∈Icc (1/4:ℝ) 4)
    (ha:∀x∈M,∀k,χ k x≠0→|a k x|≤C)
    (hP:∀k (v u:ℝ),|deriv (φ k) v-deriv (φ k) u|≤L*min 1 |v-u|)
    (hQ:∀k (v u:ℝ),|deriv (deriv (φ k)) v-deriv (deriv (φ k)) u|≤L*min 1 |v-u|)
    (hV:∀k u,|deriv (deriv (φ k)) u|≤L):
    let μ:=ENNReal.ofReal κ•surfaceMeasure M
    let bf(k:ι)(x:V):=χ k x*deriv (φ k) (f x)
    let bw(k:ι)(x:V):=χ k x*deriv (φ k) (A.value x)
    let Yf:=actualProductTrace M a bf
    let Yj:=actualProductTrace M a bw
    let F(x:V):ℝ:={x|f x∈Icc (1/4:ℝ) 4}.indicator (fun x=>‖surfaceGradient M f x‖) x
    let W(x:V):ℝ:=F x*actualProduct_differenceWeight j f x
    let B(x:V):ℝ:=∑k,‖intrinsicTraceGradient M (χ k) x‖
    let J(x:V):ℝ:=‖surfaceGradient M f x-surfaceGradient M j x‖
    let U(x:V):ℝ:=|f x-j x|
    let T(x:V):ℝ:=∑k,χ k x
    let sqrtEnergy(g:V→ℝ):ℝ:=Real.sqrt (∫x,g x^2∂μ)
    |(∫x,⟪surfaceGradient M f x,Yf x⟫_ℝ∂μ)-(∫x,⟪surfaceGradient M j x,Yj x⟫_ℝ∂μ)|≤
      C*L*(sqrtEnergy W*sqrtEnergy B+(N:ℝ)*(sqrtEnergy W*sqrtEnergy F)+
        (N:ℝ)*(sqrtEnergy F*sqrtEnergy J))+sqrtEnergy J*sqrtEnergy (fun x=>‖Yj x‖) ∧
    |(∫x,f x*actualProductScalarSum a bf x∂μ)-(∫x,f x*actualProductScalarSum a bw x∂μ)|≤
      (4*C*L)*(sqrtEnergy U*sqrtEnergy T) ∧
    (∫x,B x^2∂μ)≤(N:ℝ)*(∑k,∫x,‖intrinsicTraceGradient M (χ k) x‖^2∂μ) ∧
    (∫x,T x^2∂μ)≤(N:ℝ)*(∑k,∫x,(χ k x)^2∂μ):=by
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
  let F:=S.indicator (fun x=>‖Df x‖)
  let W(x:V):ℝ:=F x*actualProduct_differenceWeight j f x
  let B(x:V):ℝ:=∑k,‖intrinsicTraceGradient M (χ k) x‖
  let J(x:V):ℝ:=‖Df x-Dj x‖
  let U(x:V):ℝ:=|f x-j x|
  let T(x:V):ℝ:=∑k,χ k x
  let Y(x:V):ℝ:=‖Yj x‖
  have hMμ:∀ᵐ x∂μ,x∈M:=(ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet).filter_mono (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  have hS:MeasurableSet S:=hf.continuous.measurable isClosed_Icc.measurableSet
  have hDf:MemLp Df 2 μ:=(memLp_surfaceGradient hM (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hDj:MemLp Dj 2 μ:=(memLp_surfaceGradient hM (hj.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hJ:MemLp J 2 μ:=(hDf.sub hDj).norm
  have hF:MemLp F 2 μ:=hDf.norm.indicator hS.nullMeasurableSet
  have hWeight:Measurable (actualProduct_differenceWeight j f):=measurable_const.min ((hj.continuous.sub hf.continuous).abs.measurable)
  have hW:MemLp W 2 μ:=by
    apply hF.mono' (hF.aestronglyMeasurable.mul hWeight.aestronglyMeasurable)
    filter_upwards with x
    dsimp[W]
    have hFx:0≤F x:=indicator_nonneg (fun y _=>norm_nonneg _) x
    rw[abs_mul,abs_of_nonneg hFx,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact mul_le_of_le_one_right hFx (min_le_left _ _)
  have hχG(k:ι):MemLp (intrinsicTraceGradient M (χ k)) 2 μ:=
    (actualProduct_sphereLip_trace_memLp hM hc (hχ k)).smul_measure ENNReal.ofReal_ne_top
  have hB:MemLp B 2 μ:=by
    simpa only[B,Finset.sum_apply] using (memLp_finsetSum (μ:=μ) (p:=2) (univ:Finset ι) (fun k _=>(hχG k).norm))
  have hfM:MemLp f 2 μ:=(memLp_surface hM hf.continuous).smul_measure ENNReal.ofReal_ne_top
  have hjM:MemLp j 2 μ:=(memLp_surface hM hj.continuous).smul_measure ENNReal.ofReal_ne_top
  have hU:MemLp U 2 μ:=(hfM.sub hjM).norm
  have hχM(k:ι):MemLp (χ k) 2 μ:=by
    obtain ⟨g,hg,he⟩:=(hχ k).extend_real
    have hgm:MemLp g 2 μ:=(memLp_surface hM hg.continuous).smul_measure ENNReal.ofReal_ne_top
    exact (memLp_congr_ae (hMμ.mono fun x hx=>(he (hM.2.2.1 x hx)).symm)).mp hgm
  have hT:MemLp T 2 μ:=by
    simpa only[T,Finset.sum_apply] using (memLp_finsetSum (μ:=μ) (p:=2) (univ:Finset ι) (fun k _=>hχM k))
  choose Kf hKf using fun k=>(actualProduct_profile_cutoff_deriv_lip (hf:=hf) A (hχ k) (hφ k)).1
  choose Kj hKj using fun k=>(actualProduct_profile_cutoff_deriv_lip (hf:=hf) A (hχ k) (hφ k)).2
  have hYf:=actualProduct_profile_fields_memLp hM hc a bf P Kf hKf
  have hYj:=actualProduct_profile_fields_memLp hM hc a bw P Kj hKj
  have hY:MemLp Y 2 μ:=(hYj.1.smul_measure ENNReal.ofReal_ne_top).norm
  have hfYI:=actualProduct_memLp_inner_integrable hDf (hYf.1.smul_measure ENNReal.ofReal_ne_top)
  have hjYI:=actualProduct_memLp_inner_integrable hDj (hYj.1.smul_measure ENNReal.ofReal_ne_top)
  have hfSI:Integrable (fun x=>f x*actualProductScalarSum a bf x) μ:=hfM.integrable_mul (hYf.2.smul_measure ENNReal.ofReal_ne_top)
  have hjSI:Integrable (fun x=>f x*actualProductScalarSum a bw x) μ:=hfM.integrable_mul (hYj.2.smul_measure ENNReal.ofReal_ne_top)
  have hF0:∀x,0≤F x:=fun x=>indicator_nonneg (fun y _=>norm_nonneg _) x
  have hW0:∀x,0≤W x:=fun x=>mul_nonneg (hF0 x) (le_min zero_le_one (abs_nonneg _))
  have hB0:∀x,0≤B x:=fun x=>sum_nonneg fun k _=>norm_nonneg _
  have hT0:∀x,0≤T x:=fun x=>sum_nonneg fun k _=>(hRange k x).1
  have hChainF:∀ᵐ x∂μ,∀k,intrinsicTraceGradient M (bf k) x=
    deriv (φ k) (f x)•intrinsicTraceGradient M (χ k) x+(χ k x*deriv (deriv (φ k)) (f x))•Df x:=
    (ae_all_iff.mpr (fun k=>actualProduct_profile_intrinsic_chain hM hf (hχ k) (hφ k))).filter_mono (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  have hChainJ:∀ᵐ x∂μ,∀k,intrinsicTraceGradient M (bw k) x=
    deriv (φ k) (j x)•intrinsicTraceGradient M (χ k) x+(χ k x*deriv (deriv (φ k)) (j x))•Dj x:=
    (ae_all_iff.mpr (fun k=>actualProduct_profile_chamber_intrinsic hM hc hj A (hχ k) (hφ k))).filter_mono (Measure.ae_smul_measure_le (μ:=surfaceMeasure M) (ENNReal.ofReal κ))
  refine ⟨?_,?_,?_,?_⟩
  · rw[←integral_sub hfYI hjYI]
    apply actualProduct_replacement_integral _ F W B J J Y (mul_nonneg hC hL) (Nat.cast_nonneg N)
      (hfYI.sub hjYI) hF hW hB hJ hJ hY (ae_of_all _ hF0) (ae_of_all _ hW0) (ae_of_all _ hB0)
      (ae_of_all _ fun _=>norm_nonneg _) (ae_of_all _ fun _=>norm_nonneg _) (ae_of_all _ fun _=>norm_nonneg _)
    filter_upwards[hMμ,hChainF,hChainJ] with x hx hcf hcj
    have hp:=actualProduct_profile_pair_local (fun k=>a k x) (fun k=>χ k x)
      (fun k=>deriv (φ k) (f x)) (fun k=>deriv (φ k) (j x))
      (fun k=>deriv (deriv (φ k)) (f x)) (fun k=>deriv (deriv (φ k)) (j x))
      (fun k=>intrinsicTraceGradient M (χ k) x) (Df x) (Dj x) (Yf x) (Yj x)
      N hC hL (fun k=>hRange k x) (fun k=>actualSpatial_intrinsic_zero hM (fun y=>(hRange k y).1))
      (ha x hx) (hOverlap x hx) (hBand x hx) (fun k=>hP k (f x) (j x)) (fun k=>hQ k (f x) (j x)) (fun k=>hV k (j x))
      (by simp only[Yf,actualProductTrace,hcf]) (by simp only[Yj,actualProductTrace,hcj])
    simpa only[Pi.sub_apply,F,S,Set.indicator_apply,Set.mem_setOf_eq,W,actualProduct_differenceWeight,abs_sub_comm (j x) (f x), B,J,Y] using hp
  · rw[←integral_sub hfSI hjSI]
    apply actualProduct_replacement_value_integral _ U T (by positivity) (hfSI.sub hjSI) hU hT
      (ae_of_all _ fun _=>abs_nonneg _) (ae_of_all _ hT0)
    filter_upwards[hMμ] with x hx
    have hpp:=actualProduct_profile_value_pair_local (fun k=>a k x) (fun k=>χ k x)
      (fun k=>deriv (φ k) (f x)) (fun k=>deriv (φ k) (j x)) hC hL
      (fun k=>(hRange k x).1) (ha x hx) (hBand x hx)
      (fun k=>(hP k (f x) (j x)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hL))
    simp only[Pi.sub_apply,actualProductScalarSum,bf,bw,A.eqOn_value hx,U,T]
    exact hpp
  · rw[←integral_finsetSum univ (fun k _=>(hχG k).norm.integrable_sq),←integral_const_mul]
    apply integral_mono_ae hB.integrable_sq ((integrable_finsetSum univ (fun k _=>(hχG k).norm.integrable_sq)).const_mul _)
    filter_upwards[hMμ] with x hx
    exact actualProduct_overlap_gradient (fun k=>χ k x) (fun k=>intrinsicTraceGradient M (χ k) x) N
      (fun k=>actualSpatial_intrinsic_zero hM (fun y=>(hRange k y).1)) (hOverlap x hx)
  · rw[←integral_finsetSum univ (fun k _=>(hχM k).integrable_sq),←integral_const_mul]
    apply integral_mono_ae hT.integrable_sq ((integrable_finsetSum univ (fun k _=>(hχM k).integrable_sq)).const_mul _)
    filter_upwards[hMμ] with x hx
    exact actualProduct_overlap_square (fun k=>χ k x) (fun k=>(hRange k x).1) N (hOverlap x hx)

end YauGap.Hodge
