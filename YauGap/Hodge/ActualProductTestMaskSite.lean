module

public import YauGap.Hodge.ActualProductTestSphereSite
public import YauGap.Hodge.TraceGradient
public import YauGap.Rotation.ProjectorVariableActualCutoffJet

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}

theorem actualProduct_gradient_mul {f g:E (n+2)→ℝ} {x:E (n+2)}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    gradient (fun y=>f y*g y) x=f x•gradient g x+g x•gradient f x:=by
  unfold gradient
  have he:fderiv ℝ (fun y=>f y*g y) x=f x•fderiv ℝ g x+g x•fderiv ℝ f x:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw[he,map_add,map_smul,map_smul]

theorem actualProduct_intrinsic_smooth_local_mul (hM:Hypersurface M)
    {f g:E (n+2)→ℝ} {x:E (n+2)} (hx:x∈M)
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    intrinsicTraceGradient M (fun y=>f y*g y) x=f x•intrinsicTraceGradient M g x+
      g x•intrinsicTraceGradient M f x:=by
  obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx
  have hD:=((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).differentiableAt (by simp))
  rw[intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha,intrinsicTraceGradient_eq_chart hX ha]
  exact actualSpatialChartGrad_mul X (hf.comp a hD) (hg.comp a hD)

theorem actualProduct_radial_deriv_bound {f:E (n+2)→ℝ} {x:E (n+2)} (hx:‖x‖=1)
    (hf:DifferentiableAt ℝ f x) : ‖gradient (radialExtension f) x‖≤2*‖fderiv ℝ f x‖:=by
  rw[gradient_radialExtension_eq_sphereProjectedGradient hx hf]
  unfold sphereProjectedGradient
  exact (projectorVariable_roundProjection_norm hx (gradient f x)).trans_eq
    (by rw[gradient,LinearIsometryEquiv.norm_map])

/-- A true globally smooth localized approximant. Its gradients converge
in the two different geometric measures. All bounds are at a fixed
surface, before any diagonal in the physical sequence. -/
theorem actualProduct_mask_site (hM:Hypersurface M) {f:E (n+2)→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {q:E (n+2)} (P:ActualProductSmoothSite M f q)
    (ψ:E (n+2)→ℝ) (hψ:ContDiff ℝ ∞ ψ) (hc:IsCompact (tsupport ψ)) (hSupp:tsupport ψ⊆P.O) :
    let v:=fun k x=>ψ x*P.u k x
    let g:=fun x=>ψ x*f x
    (∀k,ContDiff ℝ ∞ (v k))∧
    (∃B≥0,∀k y,y∈unitSphere n→|v k y-g y|≤B/(k+1))∧
    (∃C≥0,∀k y,y∈unitSphere n→‖fderiv ℝ (v k) y‖≤C)∧
    (∀ᵐ y∂sphereVolume n,Tendsto (fun k=>gradient (radialExtension (v k)) y) atTop (𝓝 (gradient (radialExtension g) y)))∧
    (∀ᵐ y∂surfaceMeasure M,Tendsto (fun k=>intrinsicTraceGradient M (v k) y) atTop (𝓝 (intrinsicTraceGradient M g y))) := by
  let v:=fun k x=>ψ x*P.u k x
  let g:=fun x=>ψ x*f x
  have hSmooth (k:ℕ):ContDiff ℝ ∞ (v k):=by
    rw[contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈tsupport ψ
    · exact hψ.contDiffAt.mul ((P.smooth k).contDiffAt (P.openO.mem_nhds (hSupp hx)))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards[(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      have h0:ψ y=0:=notMem_support.mp (fun h=>hy (subset_closure h))
      simp[v,h0]
  have hSphere:(IsCompact (unitSphere n)):=isCompact_unitSphere n
  obtain ⟨Bψ,hBψ⟩:=hSphere.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨Bf,hBf⟩:=hSphere.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Dψ,hDψ⟩:=hSphere.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).norm.continuousOn
  let B₁:=max Bψ 0
  let B₂:=max Bf 0
  let D₁:=max Dψ 0
  have hB₁0:0≤B₁:=le_max_right _ _
  have hB₂0:0≤B₂:=le_max_right _ _
  have hD₁0:0≤D₁:=le_max_right _ _
  have hPB:=P.Bnonneg
  have hB₁ (y:E (n+2)) (hy:y∈unitSphere n):‖ψ y‖≤B₁:=(hBψ y hy).trans (le_max_left _ _)
  have hB₂ (y:E (n+2)) (hy:y∈unitSphere n):‖f y‖≤B₂:=(hBf y hy).trans (le_max_left _ _)
  have hD₁ (y:E (n+2)) (hy:y∈unitSphere n):‖fderiv ℝ ψ y‖≤D₁:=by simpa only[Real.norm_of_nonneg (norm_nonneg _)] using ((hDψ y hy).trans (le_max_left Dψ 0))
  obtain ⟨D,hD,hDer⟩:=P.deriv_bound (tsupport ψ) hc hSupp
  refine ⟨hSmooth,⟨B₁*P.B,by positivity,?_⟩,⟨B₁*D+(B₂+P.B)*D₁,by positivity,?_⟩,?_,?_⟩
  · intro k y hy
    by_cases h:y∈tsupport ψ
    · change |ψ y*P.u k y-ψ y*f y|≤_
      rw[←mul_sub,abs_mul]
      have hh:=mul_le_mul (show |ψ y|≤B₁ by simpa only [←Real.norm_eq_abs] using hB₁ y hy)
        (P.value_error k y (hSupp h) hy) (abs_nonneg _) (show 0≤B₁ by positivity)
      exact hh.trans_eq (by ring)
    · have h0:ψ y=0:=notMem_support.mp (fun h'=>h (subset_closure h'))
      change |ψ y*P.u k y-ψ y*f y|≤_
      rw[h0,zero_mul,zero_mul,sub_self,abs_zero]
      positivity
  · intro k y hy
    by_cases h:y∈tsupport ψ
    · have hDloc:=hDer k y h
      have hUval : ‖P.u k y‖≤B₂+P.B:=by
        have h:=P.value_error k y (hSupp h) hy
        have hb:P.B/(k+1)≤P.B:=div_le_self P.Bnonneg (by norm_num)
        rw[Real.norm_eq_abs]
        exact (abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp (show |f y|≤B₂ by simpa only[←Real.norm_eq_abs] using hB₂ y hy)).1,hb],
          by linarith [(abs_le.mp h).2,(abs_le.mp (show |f y|≤B₂ by simpa only[←Real.norm_eq_abs] using hB₂ y hy)).2,hb]⟩)
      change ‖fderiv ℝ (ψ*P.u k) y‖≤_
      rw[fderiv_mul (hψ.differentiable (by simp) y) (((P.smooth k).contDiffAt (P.openO.mem_nhds (hSupp h))).differentiableAt (by simp))]
      refine (norm_add_le _ _).trans ?_
      rw[norm_smul,norm_smul]
      exact add_le_add (mul_le_mul (hB₁ y hy) hDloc (norm_nonneg _) (by positivity))
        (mul_le_mul hUval (hD₁ y hy) (norm_nonneg _) (by positivity))
    · have he:(v k)=ᶠ[𝓝 y] (fun _=>0):=by
        filter_upwards[(isClosed_tsupport ψ).isOpen_compl.mem_nhds h] with z hz
        have h0:ψ z=0:=notMem_support.mp (fun he=>hz (subset_closure he))
        simp[v,h0]
      rw[he.fderiv_eq];simp only[fderiv_fun_const,norm_zero];positivity
  · have hOn:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards[hOn,P.volume_limit,projectedDistance_ae_radialDiff hf] with y hy hVol hfD
    have hy0:y≠0:=by intro h;rw[h] at hy;norm_num at hy
    by_cases h:y∈tsupport ψ
    · have hO:=hSupp h
      have hΨrad:DifferentiableAt ℝ (radialExtension ψ) y:=
        (hψ.differentiable (by simp) _).comp y ((contDiffAt_radialRetraction (k:=∞) hy0).differentiableAt (by simp))
      have hUrad (k:ℕ):DifferentiableAt ℝ (radialExtension (P.u k)) y:=by
        apply DifferentiableAt.comp y _ ((contDiffAt_radialRetraction (k:=∞) hy0).differentiableAt (by simp))
        rw[radialRetraction_eq_self_of_norm_eq_one hy]
        exact ((P.smooth k).contDiffAt (P.openO.mem_nhds hO)).differentiableAt (by simp)
      have hG (k:ℕ):gradient (radialExtension (v k)) y=
          ψ y•gradient (radialExtension (P.u k)) y+P.u k y•gradient (radialExtension ψ) y:=by
        change gradient (fun z=>radialExtension ψ z*radialExtension (P.u k) z) y=_
        rw[actualProduct_gradient_mul hΨrad (hUrad k),radialExtension_eq_on_unit ψ hy,radialExtension_eq_on_unit (P.u k) hy]
      have hG₀:gradient (radialExtension g) y=
          ψ y•gradient (radialExtension f) y+f y•gradient (radialExtension ψ) y:=by
        change gradient (fun z=>radialExtension ψ z*radialExtension f z) y=_
        rw[actualProduct_gradient_mul hΨrad hfD,radialExtension_eq_on_unit ψ hy,radialExtension_eq_on_unit f hy]
      have hval:Tendsto (fun k=>P.u k y) atTop (𝓝 (f y)):=by
        apply (tendsto_iff_dist_tendsto_zero).mpr
        have hh:Tendsto (fun k:ℕ=>P.B/((k:ℝ)+1)) atTop (𝓝 0):=by
          simpa only [mul_one_div,mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul P.B
        exact squeeze_zero (fun _=>dist_nonneg) (fun k=>by rw[Real.dist_eq];exact P.value_error k y hO hy) hh
      change Tendsto (fun k=>gradient (radialExtension (v k)) y) atTop (𝓝 (gradient (radialExtension g) y))
      simp_rw[hG,hG₀]
      exact ((hVol hO).const_smul _).add (hval.smul_const _)
    · have hN:∀ᶠ z in 𝓝 y,radialRetraction z∉tsupport ψ:=by
        have ht:ContinuousAt radialRetraction y:=(contDiffAt_radialRetraction (k:=∞) hy0).continuousAt
        exact ht.eventually (by rw[radialRetraction_eq_self_of_norm_eq_one hy];exact (isClosed_tsupport ψ).isOpen_compl.mem_nhds h)
      have hz (k:ℕ):radialExtension (v k)=ᶠ[𝓝 y] (fun _=>0):=by
        filter_upwards[hN] with z hz
        have h0:ψ (radialRetraction z)=0:=notMem_support.mp (fun he=>hz (subset_closure he))
        simp[radialExtension,v,h0]
      have hz₀:radialExtension g=ᶠ[𝓝 y] (fun _=>0):=by
        filter_upwards[hN] with z hz
        have h0:ψ (radialRetraction z)=0:=notMem_support.mp (fun he=>hz (subset_closure he))
        simp[radialExtension,g,h0]
      have hG (k:ℕ):gradient (radialExtension (v k)) y=0:=by rw[gradient,(hz k).fderiv_eq];simp only[fderiv_fun_const,map_zero]
      have hG₀:gradient (radialExtension g) y=0:=by rw[gradient,hz₀.fderiv_eq];simp only[fderiv_fun_const,map_zero]
      change Tendsto (fun k=>gradient (radialExtension (v k)) y) atTop (𝓝 (gradient (radialExtension g) y))
      simp_rw[hG,hG₀];exact tendsto_const_nhds
  · have hOn:∀ᵐ y∂surfaceMeasure M,y∈M:=ae_restrict_mem hM.1.measurableSet
    have hG₀:=actualSpatial_intrinsic_mul_ae hM hψ hf
    filter_upwards[hOn,P.trace_limit,hG₀] with y hy hTr hG'
    have hyS:=hM.2.2.1 y hy
    by_cases h:y∈tsupport ψ
    · have hO:=hSupp h
      have hG (k:ℕ):intrinsicTraceGradient M (v k) y=ψ y•intrinsicTraceGradient M (P.u k) y+
          P.u k y•intrinsicTraceGradient M ψ y:=
        actualProduct_intrinsic_smooth_local_mul hM hy (hψ.differentiable (by simp) y)
          (((P.smooth k).contDiffAt (P.openO.mem_nhds hO)).differentiableAt (by simp))
      have hval:Tendsto (fun k=>P.u k y) atTop (𝓝 (f y)):=by
        apply (tendsto_iff_dist_tendsto_zero).mpr
        have hh:Tendsto (fun k:ℕ=>P.B/((k:ℝ)+1)) atTop (𝓝 0):=by
          simpa only [mul_one_div,mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul P.B
        exact squeeze_zero (fun _=>dist_nonneg) (fun k=>by rw[Real.dist_eq];exact P.value_error k y hO hyS) hh
      change Tendsto (fun k=>intrinsicTraceGradient M (v k) y) atTop (𝓝 (intrinsicTraceGradient M g y))
      simp_rw[hG]
      rw[show intrinsicTraceGradient M g y=ψ y•intrinsicTraceGradient M f y+f y•intrinsicTraceGradient M ψ y from hG']
      exact ((hTr hO).const_smul _).add (hval.smul_const _)
    · have hz (k:ℕ):intrinsicTraceGradient M (v k) y=0:=by
        have hh:intrinsicTraceGradient M (v k) y=intrinsicTraceGradient M (fun _=>0) y:=
          actualSpatial_intrinsic_local_eq hM (U:=(tsupport ψ)ᶜ) (isClosed_tsupport _).isOpen_compl (by
            intro z hz
            have h0:ψ z=0:=notMem_support.mp (fun he=>hz.2 (subset_closure he))
            simp[v,h0]) ⟨hy,h⟩
        exact hh.trans (actualSpatial_intrinsic_zero hM (fun _=>le_rfl) rfl)
      have hz₀:intrinsicTraceGradient M g y=0:=by
        have hh:intrinsicTraceGradient M g y=intrinsicTraceGradient M (fun _=>0) y:=
          actualSpatial_intrinsic_local_eq hM (U:=(tsupport ψ)ᶜ) (isClosed_tsupport _).isOpen_compl (by
            intro z hz
            have h0:ψ z=0:=notMem_support.mp (fun he=>hz.2 (subset_closure he))
            simp[g,h0]) ⟨hy,h⟩
        exact hh.trans (actualSpatial_intrinsic_zero hM (fun _=>le_rfl) rfl)
      change Tendsto (fun k=>intrinsicTraceGradient M (v k) y) atTop (𝓝 (intrinsicTraceGradient M g y))
      simp_rw[hz,hz₀];exact tendsto_const_nhds

end YauGap.Hodge
