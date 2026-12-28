module

public import YauGap.Hodge.ActualProductTestCollarTransfer
public import YauGap.Sampling.ActualSpatialCutoffFinal

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {c:Round n→Bool} {q:E (n+2)}

local instance : (volume:Measure (E n×ℝ)).IsAddHaarMeasure := by
  change ((volume:Measure (E n)).prod (volume:Measure ℝ)).IsAddHaarMeasure
  infer_instance

/-- True Lipschitz extension in the compact product chart, retaining
both the volume function and its exact tangential trace. -/
theorem actualProduct_collar_extension (P:TangentialApproxCollar M c q)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzOnWith K f (unitSphere n)) :
    ∃ F:E n×ℝ→ℝ,∃ C:ℝ≥0,LipschitzWith C F∧
      EqOn F (f∘P.param) (closedBall (P.x,0) P.r):=by
  have hs:ContDiffOn ℝ ∞ P.param (closedBall (P.x,0) P.r):=fun x hx=>(P.smoothParam x hx).contDiffWithinAt
  obtain ⟨D,hD⟩:=hs.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hp:MapsTo P.param (closedBall (P.x,0) P.r) (unitSphere n):=
    fun y hy=>(P.closedParam y hy).2.1
  have hL:LipschitzOnWith (K*D) (f∘P.param) (closedBall (P.x,0) P.r):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (hf.dist_le_mul _ (hp hx) _ (hp hy)).trans (by
      simpa only [NNReal.coe_mul,mul_assoc] using mul_le_mul_of_nonneg_left
        (hD.dist_le_mul x hx y hy) K.coe_nonneg)
  obtain ⟨F,hF,hEq⟩:=hL.extend_real
  exact ⟨F,_,hF,fun x hx=>(hEq hx).symm⟩

/-- A local scalar approximant on the actual curved collar. These are
smooth only on its explicit open chart; a smooth partition will be
applied before extending outside that chart. -/
theorem actualProduct_collar_local (P:TangentialApproxCollar M c q) (hM:Hypersurface M)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzOnWith K f (unitSphere n)) :
    ∃u:ℕ→E (n+2)→ℝ,∃ B:ℝ,0≤B∧
      (∀k,ContDiffOn ℝ ∞ (u k) P.W)∧
      (∀k y,y∈P.W→y∈unitSphere n→|u k y-f y|≤B/(k+1))∧
      (∀S:Set (E (n+2)),IsCompact S→S⊆P.W→
        ∃C≥0,∀k y,y∈S→‖fderiv ℝ (u k) y‖≤C)∧
      (∀ᵐ y∂sphereVolume n,y∈P.W→Tendsto (fun k=>gradient (radialExtension (u k)) y) atTop
        (𝓝 (gradient (radialExtension f) y)))∧
      (∀ᵐ y∂surfaceMeasure M,y∈P.W→Tendsto (fun k=>intrinsicTraceGradient M (u k) y) atTop
        (𝓝 (intrinsicTraceGradient M f y))) := by
  obtain ⟨F,L,hF,hEq⟩:=actualProduct_collar_extension P f hf
  obtain ⟨D,hLip,hErr,hVol,hTrace⟩:=actualProductFlatBlend_uniform hF
  let u (k:ℕ):E (n+2)→ℝ:=actualProductFlatBlend F k∘P.coord
  have hu (k:ℕ):ContDiffOn ℝ ∞ (u k) P.W:=
    (actualProductFlatBlend_smooth hF k).comp_contDiffOn (P.smoothCoord.mono P.subsetO)
  have hFval (y:E (n+2)) (hyW:y∈P.W) (hyS:y∈unitSphere n):F (P.coord y)=f y:=by
    obtain ⟨hC,hp⟩:=P.inverse y hyS hyW
    rw[hEq hC]
    change f (P.param (P.coord y))=f y
    rw[hp]
  refine ⟨u,2*(L:ℝ),by positivity,hu,?_,?_,?_,?_⟩
  · intro k y hyW hyS
    change |actualProductFlatBlend F k (P.coord y)-f y|≤_
    rw[←hFval y hyW hyS]
    exact hErr k _
  · intro S hS hSW
    have hC:ContinuousOn (fun y=>‖fderiv ℝ P.coord y‖) S:=
      ((P.smoothCoord.fderiv_of_isOpen (m:=0) P.openO (by simp)).continuousOn.norm).mono (hSW.trans P.subsetO)
    obtain ⟨C,hC⟩:=hS.exists_bound_of_continuousOn hC
    let B:=max C 0
    refine ⟨(D:ℝ)*B,by positivity,?_⟩
    intro k y hy
    have hDCoord : DifferentiableAt ℝ P.coord y:=
      ((P.smoothCoord.contDiffAt (P.openO.mem_nhds (P.subsetO (hSW hy)))).differentiableAt (by simp))
    have hDU : DifferentiableAt ℝ (actualProductFlatBlend F k) (P.coord y):=
      (actualProductFlatBlend_smooth hF k).differentiable (by simp) _
    unfold u
    rw[fderiv_comp y hDU hDCoord]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (hLip k))
      (by simpa [B,Real.norm_of_nonneg (norm_nonneg (fderiv ℝ P.coord y))] using ((hC y hy).trans (le_max_left C 0)))
        (norm_nonneg _) D.coe_nonneg)
  · have hAE:=actualProduct_collar_ae_pullback_volume P
      (hVol.and (hF.ae_differentiableAt (μ:=(volume:Measure (E n×ℝ)))))
    have hSphere:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards[hAE,hSphere] with y hGood hyS hyW
    obtain ⟨hL,hFD⟩:=hGood hyW
    have hy0:y≠0:=by intro h;rw[h] at hyS;norm_num at hyS
    let Θ:=P.coord∘radialRetraction
    have hΘ:ContDiffAt ℝ ∞ Θ y:=by
      apply ContDiffAt.comp y _ (contDiffAt_radialRetraction hy0)
      rw[radialRetraction_eq_self_of_norm_eq_one hyS]
      exact P.smoothCoord.contDiffAt (P.openO.mem_nhds (P.subsetO hyW))
    have hΘval:Θ y=P.coord y:=by unfold Θ;rw[Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hyS]
    have hEqR: F∘Θ=ᶠ[𝓝 y] radialExtension f:=by
      have hNear : ∀ᶠ z in 𝓝 y,radialRetraction z∈P.W:=by
        have ht:ContinuousAt radialRetraction y:=(contDiffAt_radialRetraction (k:=∞) hy0).continuousAt
        exact ht.eventually (by rw[radialRetraction_eq_self_of_norm_eq_one hyS];exact P.openW.mem_nhds hyW)
      filter_upwards[hNear,isOpen_compl_singleton.mem_nhds hy0] with z hz hz0
      exact hFval _ hz (norm_radialRetraction hz0)
    let A:= (ContinuousLinearMap.compL ℝ (E (n+2)) (E n×ℝ) ℝ).flip (fderiv ℝ Θ y)
    have hder (k:ℕ):fderiv ℝ (radialExtension (u k)) y=A (fderiv ℝ (actualProductFlatBlend F k) (P.coord y)):=by
      change fderiv ℝ (actualProductFlatBlend F k∘Θ) y=_
      rw[fderiv_comp y ((actualProductFlatBlend_smooth hF k).differentiable (by simp) _) (hΘ.differentiableAt (by simp)),hΘval]
      rfl
    have hder₀:fderiv ℝ (radialExtension f) y=A (fderiv ℝ F (P.coord y)):=by
      rw[←hEqR.fderiv_eq,fderiv_comp y (hΘval.symm ▸ hFD) (hΘ.differentiableAt (by simp)),hΘval]
      rfl
    have hG:Tendsto (fun k=>fderiv ℝ (radialExtension (u k)) y) atTop (𝓝 (fderiv ℝ (radialExtension f) y)):=by
      simp_rw[hder,hder₀]
      exact (A.continuous.tendsto _).comp hL
    exact (((InnerProductSpace.toDual ℝ (E (n+2))).symm.continuous).tendsto _).comp hG
  · have hTraceF:LipschitzWith L (fun x:E n=>F (x,0)):=actualProduct_trace_lip hF
    have hAE:=actualProduct_collar_ae_pullback_trace P hM
      (hTrace.and (hTraceF.ae_differentiableAt (μ:=(volume:Measure (E n)))))
    have hsurf:∀ᵐ y∂surfaceMeasure M,y∈M:=ae_restrict_mem hM.1.measurableSet
    filter_upwards[hAE,hsurf] with y hGood hyM hyW
    obtain ⟨hL,hFD⟩:=hGood hyW
    obtain ⟨O,X,hX,x,hx,rfl⟩:=hM.2.2.2.1 y hyM
    let T:=Prod.fst∘P.coord∘X
    have hT:ContDiffAt ℝ ∞ T x:=by
      exact contDiff_fst.contDiffAt.comp x ((P.smoothCoord.contDiffAt (P.openO.mem_nhds (P.subsetO hyW))).comp x
        (hX.2.1.contDiffAt (hX.1.mem_nhds hx)))
    have hNear:∀ᶠ z in 𝓝 x,X z∈P.W∧X z∈M:=by
      have hCont:ContinuousAt X x:=(hX.2.1.contDiffAt (hX.1.mem_nhds hx)).continuousAt
      filter_upwards[hCont (P.openW.mem_nhds hyW),hX.1.mem_nhds hx] with z hz hzO
      exact ⟨hz,Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨z,hzO,rfl⟩⟩
    have hEqT:∀ᶠ z in 𝓝 x, P.coord (X z)=(T z,0):=hNear.mono fun z hz=>by
      exact Prod.ext rfl ((P.interface (X z) (hM.2.2.1 _ hz.2) (P.subsetO hz.1)).mp hz.2)
    have hEq₀:(f∘X)=ᶠ[𝓝 x] (fun y:E n=>F (y,0))∘T:=by
      filter_upwards[hNear,hEqT] with z hz he
      change f (X z)=F (T z,0)
      rw[←he]
      exact (hFval (X z) hz.1 (hM.2.2.1 _ hz.2)).symm
    have hEqk (k:ℕ): (u k∘X)=ᶠ[𝓝 x] (fun y:E n=>actualProductFlatBlend F k (y,0))∘T:=by
      filter_upwards[hEqT] with z hz
      change actualProductFlatBlend F k (P.coord (X z))=actualProductFlatBlend F k (T z,0)
      rw[hz]
    let A:=(ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip (fderiv ℝ T x)
    have he₀:fderiv ℝ (f∘X) x=A (fderiv ℝ (fun y:E n=>F (y,0)) (T x)):=by
      rw[(hEq₀.fderiv_eq),fderiv_comp x hFD (hT.differentiableAt (by simp))]
      rfl
    have hek (k:ℕ):fderiv ℝ (u k∘X) x=A (fderiv ℝ (fun y:E n=>actualProductFlatBlend F k (y,0)) (T x)):=by
      rw[(hEqk k).fderiv_eq,fderiv_comp x _ (hT.differentiableAt (by simp))]
      · rfl
      · exact ((actualProductFlatBlend_smooth hF k).differentiable (by simp) _).comp (T x) (by fun_prop)
    have hD:Tendsto (fun k=>fderiv ℝ (u k∘X) x) atTop (𝓝 (fderiv ℝ (f∘X) x)):=by
      simp_rw[hek,he₀]
      exact (A.continuous.tendsto _).comp hL
    simp_rw[intrinsicTraceGradient_eq_chart hX hx,actualSpatialChartGrad_eq]
    exact ((actualSpatialChartGradLinear X x).toContinuousLinearMap.continuous.tendsto _).comp hD

end YauGap.Hodge
