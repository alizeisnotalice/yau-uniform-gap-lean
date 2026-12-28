module
public import YauGap.Limit.ActualCompactLipPointwise
public import YauGap.Hodge.ActualProductTestStrongData

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem actualProductTraceData_graph (hM:Hypersurface M){u:V→ℝ}{d:V→V}
    (P:ActualProductTraceData M u d):
    ∃ B:graphClosure hM,(B.val.fst:V→ℝ)=ᵐ[surfaceMeasure M]u ∧
      (B.val.snd:V→V)=ᵐ[surfaceMeasure M]d:=by
  obtain ⟨v,J,hv,hJ,hvL,hJL⟩:=actualProduct_trace_strong hM P
  let q:PairL2 M:=WithLp.toLp 2 (v,J)
  have hT:Tendsto (fun j=>smoothPair hM (P.u j) (P.smooth j)) atTop (𝓝 q):=
    ((WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).tendsto _).comp (hvL.prodMk_nhds hJL)
  have hq:q∈graphClosure hM:=
    (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hT
      (Eventually.of_forall fun j=>(smoothGraph hM).le_topologicalClosure ⟨P.u j,P.smooth j,rfl⟩)
  exact ⟨⟨q,hq⟩,hv,hJ⟩

/-- Actual strong H¹ trace limit of the compact potential of any actual
Lipschitz source. The derivative slot is the explicit transported kernel
applied to the genuine intrinsic source gradient. Each smooth source
potential is in the closed graph by its actual regularizations. -/
theorem actualCompactLip_graph_limit (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {f:V→ℝ}(P:ActualProductScalarData M f):
    ∃ (B:ℕ→graphClosure hM)(B₀:graphClosure hM),
      (∀j,(B j).val.fst=ᵐ[surfaceMeasure M]wedgeActualPotential M weight t k (P.u j)) ∧
      (∀j,(B j).val.snd=ᵐ[surfaceMeasure M]surfaceKernelTraceGradient M c weight t k (P.u j)) ∧
      (B₀.val.fst:V→ℝ)=ᵐ[surfaceMeasure M] wedgeActualPotential M weight t k f ∧
      (B₀.val.snd:V→V)=ᵐ[surfaceMeasure M] actualCompactLipTrace M c weight t k f (intrinsicTraceGradient M f) ∧
      Tendsto B atTop (𝓝 B₀):=by
  let μ:=surfaceMeasure M
  let U(j:ℕ):V→ℝ:=wedgeActualPotential M weight t k (P.u j)
  let J(j:ℕ):V→V:=surfaceKernelTraceGradient M c weight t k (P.u j)
  choose B hBv hBJ using fun j:ℕ=>actualProductTraceData_graph hM (Classical.choice
    (actualProduct_potential_trace_data hM hn hc hw ht htπ hD hE hI hK hKd ((P.smooth j).of_le (by simp))))
  obtain ⟨G₀,_,_,hv,hGrad⟩:=actualProductScalarData_graph hM P
  let G(j:ℕ):graphClosure hM:=smoothGraphVector hM (P.u j) (P.smooth j)
  have hG:Tendsto (fun j=>(G j).val) atTop (𝓝 G₀.val):=by
    have h:=((WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).tendsto (G₀.val.fst,G₀.val.snd)).comp (hv.prodMk_nhds hGrad)
    exact h
  obtain ⟨C,hC,hBound⟩:=angularScale_compactTrace_real_bound hM hn hc hw ht htπ hD hE hI hK hKd
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hLinear(i j:ℕ)(x:V)(hx:x∈M):=
    angularScale_compact_linear_sub hM hn hc hw ht htπ hD hE hκ hI hK hKd
      (fun x s hs _=>hGrowth x s hs) ((P.smooth i).of_le (by simp)) ((P.smooth j).of_le (by simp)) hx
  have hDiff(i j:ℕ):‖B i-B j‖^2≤(2*C)*‖(G i).val-(G j).val‖^2:=by
    let F:=P.u i-P.u j
    have hF:ContDiff ℝ ∞ F:=(P.smooth i).sub (P.smooth j)
    obtain ⟨hU,hJ⟩:=hBound (hF.of_le (by simp))
    have h1:‖(B i).val.fst-(B j).val.fst‖^2=
        ∫x,‖wedgeActualPotential M weight t k F x‖^2∂μ:=by
      rw [angularScale_Lp_diff_sq (hBv i) (hBv j)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
      change _=‖wedgeActualPotential M weight t k (fun q=>P.u i q-P.u j q) x‖^2
      rw [(hLinear i j x hx).1]
    have h2:‖(B i).val.snd-(B j).val.snd‖^2=
        ∫x,‖surfaceKernelTraceGradient M c weight t k F x‖^2∂μ:=by
      rw [angularScale_Lp_diff_sq (hBJ i) (hBJ j)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
      change _=‖surfaceKernelTraceGradient M c weight t k (fun q=>P.u i q-P.u j q) x‖^2
      rw [(hLinear i j x hx).2]
    have hV:‖(G i).val.fst-(G j).val.fst‖^2=∫x,‖F x‖^2∂μ:=by
      change ‖surfaceL2 hM (P.u i) (P.smooth i).continuous-surfaceL2 hM (P.u j) (P.smooth j).continuous‖^2=_
      rw [angularScale_Lp_diff_sq (surfaceL2_ae hM _ (P.smooth i).continuous) (surfaceL2_ae hM _ (P.smooth j).continuous)]
      rfl
    have hW:‖(G i).val.snd-(G j).val.snd‖^2=∫x,‖surfaceGradient M F x‖^2∂μ:=by
      change ‖surfaceGradientL2 hM (P.u i) ((P.smooth i).of_le (by simp))-
        surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))‖^2=_
      rw [angularScale_Lp_diff_sq (surfaceGradientL2_ae hM _ ((P.smooth i).of_le (by simp)))
        (surfaceGradientL2_ae hM _ ((P.smooth j).of_le (by simp)))]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change _=‖surfaceGradient M (fun q=>P.u i q-P.u j q) x‖^2
        rw [angularScale_surfaceGradient_sub M ((P.smooth i).differentiable (by simp) x)
          ((P.smooth j).differentiable (by simp) x)]
    change ‖(B i).val-(B j).val‖^2≤_
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(B i).val.fst-(B j).val.fst‖^2+‖(B i).val.snd-(B j).val.snd‖^2≤
      2*C*(‖(G i).val.fst-(G j).val.fst‖^2+‖(G i).val.snd-(G j).val.snd‖^2)
    rw [h1,h2,hV,hW]
    have hPos:0≤∫x,‖surfaceGradient M F x‖^2∂μ:=integral_nonneg (fun x=>sq_nonneg _)
    exact (add_le_add hU hJ).trans (by change _≤_; dsimp [μ] at hPos ⊢; nlinarith [mul_nonneg hC hPos])
  have hCauchy:CauchySeq B:=by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let R:=Real.sqrt (2*C)
    let δ:=ε/(R+1)
    have hR:0≤R:=Real.sqrt_nonneg _
    have hδ:0<δ:=by dsimp [δ]; positivity
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hG.cauchySeq δ hδ
    refine ⟨N,fun i hi j hj=>?_⟩
    have hD:=hDiff i j
    have hD':‖B i-B j‖≤R*‖(G i).val-(G j).val‖:=by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (show 0≤2*C by positivity)]
      exact hD
    have hGij:=hN i hi j hj
    rw [dist_eq_norm] at hGij ⊢
    have hδε:δ*(R+1)=ε:=div_mul_cancel₀ _ (by positivity)
    exact hD'.trans_lt (by nlinarith [mul_le_mul_of_nonneg_left hGij.le hR])
  obtain ⟨B₀,hB⟩:=cauchySeq_tendsto_of_complete hCauchy
  have hVL:Tendsto (fun j=>(B j).val.fst) atTop (𝓝 B₀.val.fst):=
    ((fstL M).continuous.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hB)
  have hJL:Tendsto (fun j=>(B j).val.snd) atTop (𝓝 B₀.val.snd):=
    ((WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hB)
  obtain ⟨s,hs,hVAE⟩:=(tendstoInMeasure_of_tendsto_Lp hVL).exists_seq_tendsto_ae
  obtain ⟨r,hr,hJAE⟩:=(tendstoInMeasure_of_tendsto_Lp hJL).exists_seq_tendsto_ae
  have hMem:∀ᵐ x∂μ,x∈M:=ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet
  have hVE:∀ᵐ x∂μ,∀j,(B j).val.fst x=U j x:=ae_all_iff.mpr hBv
  have hJE:∀ᵐ x∂μ,∀j,(B j).val.snd x=J j x:=ae_all_iff.mpr hBJ
  refine ⟨B,B₀,hBv,hBJ,?_,?_,hB⟩
  · filter_upwards [hMem,hVE,hVAE] with x hx he hL
    have hp:=(actualCompactLip_pointwise hM hc hn hw ht htπ hD hE hI hK hKd P hx).1
    exact tendsto_nhds_unique hL ((hp.comp hs.tendsto_atTop).congr fun j=>(he (s j)).symm)
  · filter_upwards [hMem,hJE,hJAE] with x hx he hL
    have hp:=(actualCompactLip_pointwise hM hc hn hw ht htπ hD hE hI hK hKd P hx).2
    exact tendsto_nhds_unique hL ((hp.comp hr.tendsto_atTop).congr fun j=>(he (r j)).symm)

end YauGap.Limit
