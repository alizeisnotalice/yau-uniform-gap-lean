module

public import YauGap.Hodge.ActualProductTestCollarLocal

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {c:Round n→Bool}

/-- Each physical site has smooth local approximants, uniform value
error, local derivative bounds, and two distinct geometric AE limits. -/
structure ActualProductSmoothSite (M:Set (E (n+2))) (f:E (n+2)→ℝ) (q:E (n+2)) where
  O : Set (E (n+2))
  openO : IsOpen O
  memO : q∈O
  u : ℕ→E (n+2)→ℝ
  B : ℝ
  Bnonneg : 0≤B
  smooth : ∀k,ContDiffOn ℝ ∞ (u k) O
  value_error : ∀k y,y∈O→y∈unitSphere n→|u k y-f y|≤B/(k+1)
  deriv_bound : ∀S:Set (E (n+2)),IsCompact S→S⊆O→∃C≥0,∀k y,y∈S→‖fderiv ℝ (u k) y‖≤C
  volume_limit : ∀ᵐ y∂sphereVolume n,y∈O→Tendsto (fun k=>gradient (radialExtension (u k)) y) atTop
    (𝓝 (gradient (radialExtension f) y))
  trace_limit : ∀ᵐ y∂surfaceMeasure M,y∈O→Tendsto (fun k=>intrinsicTraceGradient M (u k) y) atTop
    (𝓝 (intrinsicTraceGradient M f y))

theorem actualProduct_sphere_chart_ae {q:E (n+2)} (hq:‖q‖=1)
    {Good:(ℝ∙q)ᗮ→Prop} (hGood:∀ᵐ p∂(volume:Measure ((ℝ∙q)ᗮ)),Good p):
    ∀ᵐ y∂sphereVolume n,y∈ball q (1/4)→Good (((ℝ∙q)ᗮ).orthogonalProjectionOnto y) := by
  let T:=(ℝ∙q)ᗮ
  let C:=sphereVolumeChart q
  let P:=T.orthogonalProjectionOnto
  let S:={u:T|u∈ball (0:T) (1/4)∧¬Good u}
  have hNull:(volume:Measure T) S=0:=measure_mono_null (fun u hu=>hu.2) (ae_iff.mp hGood)
  have hq0:q≠0:=by intro h;rw[h] at hq;norm_num at hq
  have : Fact (Module.finrank ℝ (E (n+2))=(n+1)+1):=⟨finrank_euclideanSpace_fin⟩
  have hT:Module.finrank ℝ T=n+1:=Submodule.finrank_orthogonal_span_singleton hq0
  have hNullHE:(μHE[n+1]:Measure T) S=0:=by rw[←hT,InnerProductSpace.euclideanHausdorffMeasure_eq_volume];exact hNull
  have hImg:(μHE[n+1]:Measure (E (n+2))) (C '' S)=0:=by
    apply le_antisymm _ bot_le
    have hl:LipschitzOnWith 2 C S:=(lipschitzOnWith_sphereVolumeChart q hq).mono
      (fun u hu=>ball_subset_ball (show (1/4:ℝ)≤1/2 by norm_num) hu.1)
    have hh:=euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hl (n+1)
    rw[hNullHE,mul_zero] at hh;exact hh
  rw[ae_iff,sphereVolume_eq_hausdorff_restrict,Measure.restrict_apply' isClosed_sphere.measurableSet]
  apply measure_mono_null _ hImg
  intro y hy
  have hB:y∈ball q (1/4):=by by_contra h;exact hy.1 (fun a=>False.elim (h a))
  obtain ⟨u,hu,he⟩:=(sphereVolumeChart_ball_sandwich q hq (r:=1/4) (by norm_num) (by norm_num)).2 ⟨hy.2,hB⟩
  have hPu:P y=u:=by rw[←he];exact sphereVolumeChart_projection q u
  refine ⟨u,⟨hu,?_⟩,he⟩
  intro h
  exact hy.1 (fun _=>hPu.symm ▸ h)

theorem actualProduct_sphere_site (hM:Hypersurface M)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzOnWith K f (unitSphere n))
    {q:E (n+2)} (hq:‖q‖=1) (hqM:q∉M) :
    Nonempty (ActualProductSmoothSite M f q) := by
  let T:=(ℝ∙q)ᗮ
  let C:=sphereVolumeChart q
  let P:=T.orthogonalProjectionOnto
  let O:=ball q (1/4)∩Mᶜ
  have hO:IsOpen O:=isOpen_ball.inter hM.1.isClosed.isOpen_compl
  have hMap:MapsTo C (ball (0:T) (1/2)) (unitSphere n):=by
    intro u hu
    exact norm_sphereVolumeChart_eq_one q hq u (by have h:=mem_ball_zero_iff.mp hu;linarith)
  have hLip:LipschitzOnWith (K*2) (f∘C) (ball (0:T) (1/2)):=
    hf.comp (lipschitzOnWith_sphereVolumeChart q hq) hMap
  obtain ⟨F,hF,hEq⟩:=hLip.extend_real
  let u (k:ℕ):E (n+2)→ℝ:=contactCutoffMollify volume 1 one_pos k F∘P
  have hSmooth (k:ℕ):ContDiff ℝ ∞ (u k):=
    (contactCutoffMollify_smooth (μ:=(volume:Measure T)) one_pos k hF.continuous).comp P.contDiff
  refine ⟨{
    O:=O
    openO:=hO
    memO:=⟨mem_ball_self (by norm_num),hqM⟩
    u:=u
    B:=2*(K:ℝ)
    Bnonneg:=by positivity
    smooth:=fun k=>(hSmooth k).contDiffOn
    value_error:=?_
    deriv_bound:=?_
    volume_limit:=?_
    trace_limit:=?_}⟩
  · intro k y hy hyS
    obtain ⟨x,hx,he⟩:=(sphereVolumeChart_ball_sandwich q hq (r:=1/4) (by norm_num) (by norm_num)).2
      ⟨mem_sphere_zero_iff_norm.mpr hyS,hy.1⟩
    have hP:P y=x:=by rw[←he];exact sphereVolumeChart_projection q x
    have hVal:F x=f y:=by rw[←he,←hEq (ball_subset_ball (by norm_num :(1/4:ℝ)≤1/2) hx)];rfl
    change |contactCutoffMollify volume 1 one_pos k F (P y)-f y|≤_
    rw[hP,←hVal]
    refine (actualProduct_mollify_uniform_general (μ:=volume) one_pos k hF x).trans_eq ?_
    push_cast
    ring
  · intro S hS hSO
    refine ⟨(2*(K:ℝ))*‖P‖,by positivity,?_⟩
    intro k y hy
    unfold u
    rw[fderiv_comp y ((contactCutoffMollify_smooth (μ:=(volume:Measure T)) one_pos k hF.continuous).differentiable (by simp) _)
      P.differentiableAt,P.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [NNReal.coe_mul,NNReal.coe_ofNat,mul_comm] using actualProduct_mollify_derivative_bound (μ:=volume) one_pos k hF (P y))
      (norm_nonneg _))
  · have hAE:=actualProduct_sphere_chart_ae hq ((actualProduct_mollify_derivative_ae (μ:=(volume:Measure T)) one_pos hF).and
      (hF.ae_differentiableAt (μ:=volume)))
    have hS:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards[hAE,hS] with y hGood hyS hyO
    obtain ⟨hL,hFD⟩:=hGood hyO.1
    have hy0:y≠0:=by intro h;rw[h] at hyS;norm_num at hyS
    let Θ:=P∘radialRetraction
    have hΘ:ContDiffAt ℝ ∞ Θ y:=P.contDiff.contDiffAt.comp y (contDiffAt_radialRetraction hy0)
    have hΘval:Θ y=P y:=by unfold Θ;rw[Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hyS]
    have hEqR:F∘Θ=ᶠ[𝓝 y] radialExtension f:=by
      have hNear : ∀ᶠ z in 𝓝 y,radialRetraction z∈ball q (1/4):=by
        have ht:ContinuousAt radialRetraction y:=(contDiffAt_radialRetraction (k:=∞) hy0).continuousAt
        exact ht.eventually (by rw[radialRetraction_eq_self_of_norm_eq_one hyS];exact isOpen_ball.mem_nhds hyO.1)
      filter_upwards[hNear,isOpen_compl_singleton.mem_nhds hy0] with z hz hz0
      have hzS:=norm_radialRetraction hz0
      obtain ⟨x,hx,he⟩:=(sphereVolumeChart_ball_sandwich q hq (r:=1/4) (by norm_num) (by norm_num)).2
        ⟨mem_sphere_zero_iff_norm.mpr hzS,hz⟩
      have hPx:P (radialRetraction z)=x:=by rw[←he];exact sphereVolumeChart_projection q x
      change F (P (radialRetraction z))=f (radialRetraction z)
      rw[hPx,←he,←hEq (ball_subset_ball (by norm_num : (1/4:ℝ)≤1/2) hx)];rfl
    let A:=(ContinuousLinearMap.compL ℝ (E (n+2)) T ℝ).flip (fderiv ℝ Θ y)
    have hdk (k:ℕ):fderiv ℝ (radialExtension (u k)) y=A (fderiv ℝ (contactCutoffMollify volume 1 one_pos k F) (P y)):=by
      change fderiv ℝ ((contactCutoffMollify volume 1 one_pos k F)∘Θ) y=_
      rw[fderiv_comp y ((contactCutoffMollify_smooth (μ:=(volume:Measure T)) one_pos k hF.continuous).differentiable (by simp) _)
        (hΘ.differentiableAt (by simp)),hΘval];rfl
    have hd₀:fderiv ℝ (radialExtension f) y=A (fderiv ℝ F (P y)):=by
      rw[←hEqR.fderiv_eq,fderiv_comp y (hΘval.symm ▸ hFD) (hΘ.differentiableAt (by simp)),hΘval];rfl
    have hG:Tendsto (fun k=>fderiv ℝ (radialExtension (u k)) y) atTop (𝓝 (fderiv ℝ (radialExtension f) y)):=by
      simp_rw[hdk,hd₀]
      exact (A.continuous.tendsto _).comp hL
    exact (((InnerProductSpace.toDual ℝ (E (n+2))).symm.continuous).tendsto _).comp hG
  · filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with y hy hyO
    exact False.elim (hyO.2 hy)

/-- Construct the actual smooth approximation site at every physical
sphere point, using the true contact collar on M and spherical chart
off M. -/
theorem actualProduct_exists_site (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzOnWith K f (unitSphere n)) {q:E (n+2)} (hq:q∈unitSphere n):
    Nonempty (ActualProductSmoothSite M f q):=by
  by_cases hqM:q∈M
  · obtain ⟨P⟩:=exists_tangentialApproxCollar hM hc hqM
    obtain ⟨u,B,hB,hS,hErr,hDer,hV,hT⟩:=actualProduct_collar_local P hM f hf
    exact ⟨⟨P.W,P.openW,P.memW,u,B,hB,hS,hErr,hDer,hV,hT⟩⟩
  · exact actualProduct_sphere_site hM f hf hq hqM

end YauGap.Hodge
