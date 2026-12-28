module

public import YauGap.Hodge.ActualProductTestMaskSite

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {c:Round n→Bool}

theorem actualProduct_gradient_sum {ι:Type*} [Fintype ι] (f:ι→E (n+2)→ℝ) (x:E (n+2))
    (hf:∀i,DifferentiableAt ℝ (f i) x):
    gradient (fun y=>∑i,f i y) x=∑i,gradient (f i) x:=by
  unfold gradient
  rw[fderiv_fun_sum (fun i _=>hf i),map_sum]

theorem actualProduct_intrinsic_sum {ι:Type*} [Fintype ι] (hM:Hypersurface M)
    (f:ι→E (n+2)→ℝ) (x:E (n+2)) (hx:x∈M) (hf:∀i,DifferentiableAt ℝ (f i) x):
    intrinsicTraceGradient M (fun y=>∑i,f i y) x=∑i,intrinsicTraceGradient M (f i) x:=by
  obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx
  have hD:=((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).differentiableAt (by simp))
  rw[intrinsicTraceGradient_eq_chart hX ha]
  simp_rw[intrinsicTraceGradient_eq_chart hX ha,actualSpatialChartGrad_eq]
  change actualSpatialChartGradLinear X a (fderiv ℝ (fun y=>∑i,(f i∘X) y) a)=_
  rw[fderiv_fun_sum (fun i _=>(hf i).comp a hD),map_sum]

/-- Actual fixed-surface scalar approximation simultaneously in volume
and in the intrinsic surface derivative. The choice of collar and
finite atlas precedes the smoothing scale. -/
theorem actualProduct_global_scalar (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzWith K f) :
    ∃u:ℕ→E (n+2)→ℝ,∃B C:ℝ,0≤B∧0≤C∧
      (∀k,ContDiff ℝ ∞ (u k))∧
      (∀k y,y∈unitSphere n→|u k y-f y|≤B/(k+1))∧
      (∀k y,y∈unitSphere n→‖fderiv ℝ (u k) y‖≤C)∧
      (∀ᵐ y∂sphereVolume n,Tendsto (fun k=>gradient (radialExtension (u k)) y) atTop
        (𝓝 (gradient (radialExtension f) y)))∧
      (∀ᵐ y∂surfaceMeasure M,Tendsto (fun k=>intrinsicTraceGradient M (u k) y) atTop
        (𝓝 (intrinsicTraceGradient M f y))) := by
  classical
  let P (q:unitSphere n):ActualProductSmoothSite M f q:=Classical.choice
    (actualProduct_exists_site hM hc f (hf.lipschitzOnWith) q.property)
  have hCover:unitSphere n⊆⋃q,(P q).O:=fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,(P ⟨y,hy⟩).memO⟩
  obtain ⟨I,ψ,hψ,hψ0,hψsum⟩:=exists_finite_smooth_cutoffs_of_isCompact (isCompact_unitSphere n)
    (fun q=>(P q).O) (fun q=>(P q).openO) hCover
  let v (i:I) (k:ℕ) (x:E (n+2)):=ψ i x*(P i.val).u k x
  let g (i:I) (x:E (n+2)):=ψ i x*f x
  have hLocal (i:I):=actualProduct_mask_site hM hf (P i.val) (ψ i) (hψ i).1 (hψ i).2.1 (hψ i).2.2
  have hValue (i:I):∃B≥0,∀k y,y∈unitSphere n→|v i k y-g i y|≤B/(k+1):=(hLocal i).2.1
  have hDer (i:I):∃C≥0,∀k y,y∈unitSphere n→‖fderiv ℝ (v i k) y‖≤C:=(hLocal i).2.2.1
  choose B hB hBV using hValue
  choose C hC hCD using hDer
  let u (k:ℕ) (y:E (n+2)):=∑i,v i k y
  have hSmooth (k:ℕ):ContDiff ℝ ∞ (u k):=ContDiff.sum (fun i _=>(hLocal i).1 k)
  refine ⟨u,∑i,B i,∑i,C i,sum_nonneg (fun i _=>hB i),sum_nonneg (fun i _=>hC i),hSmooth,?_,?_,?_,?_⟩
  · intro k y hy
    change |(∑i,v i k y)-f y|≤_
    have hg:∑i,g i y=f y:=by unfold g;rw[←sum_mul,hψsum y hy,one_mul]
    rw[←hg,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun i _=>hBV i k y hy)).trans_eq (by rw[←sum_div])
  · intro k y hy
    change ‖fderiv ℝ (fun x=>∑i,v i k x) y‖≤_
    rw[fderiv_fun_sum (fun i _=>((hLocal i).1 k).differentiable (by simp) _)]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _=>hCD i k y hy)
  · have hAE:∀ᵐ y∂sphereVolume n,∀i:I,Tendsto
      (fun k=>gradient (radialExtension (v i k)) y) atTop (𝓝 (gradient (radialExtension (g i)) y)):=
      ae_all_iff.mpr (fun i=>(hLocal i).2.2.2.1)
    have hOn:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
    filter_upwards[hAE,hOn,projectedDistance_ae_radialDiff hf] with y hy hyS hFD
    have hy0:y≠0:=by intro h;rw[h] at hyS;norm_num at hyS
    have hΨ (i:I):DifferentiableAt ℝ (radialExtension (ψ i)) y:=
      ((hψ i).1.differentiable (by simp) _).comp y ((contDiffAt_radialRetraction (k:=∞) hy0).differentiableAt (by simp))
    have hV (i:I) (k:ℕ):DifferentiableAt ℝ (radialExtension (v i k)) y:=
      (((hLocal i).1 k).differentiable (by simp) _).comp y ((contDiffAt_radialRetraction (k:=∞) hy0).differentiableAt (by simp))
    have hG (i:I):DifferentiableAt ℝ (radialExtension (g i)) y:=by
      change DifferentiableAt ℝ (fun z=>radialExtension (ψ i) z*radialExtension f z) y
      exact (hΨ i).mul hFD
    have he (k:ℕ):gradient (radialExtension (u k)) y=∑i,gradient (radialExtension (v i k)) y:=
      actualProduct_gradient_sum (fun i=>radialExtension (v i k)) y (fun i=>hV i k)
    have hEq : (fun z=>∑i,radialExtension (g i) z)=ᶠ[𝓝 y] radialExtension f:=by
      filter_upwards[isOpen_compl_singleton.mem_nhds hy0] with z hz
      change (∑i,ψ i (radialRetraction z)*f (radialRetraction z))=f (radialRetraction z)
      rw[←sum_mul,hψsum _ (norm_radialRetraction hz),one_mul]
    have he₀:gradient (radialExtension f) y=∑i,gradient (radialExtension (g i)) y:=by
      have h:=actualProduct_gradient_sum (fun i=>radialExtension (g i)) y hG
      unfold gradient at h ⊢
      rw[←hEq.fderiv_eq]
      exact h
    simp_rw[he,he₀]
    exact tendsto_finsetSum _ (fun i _=>hy i)
  · have hAE:∀ᵐ y∂surfaceMeasure M,∀i:I,Tendsto
      (fun k=>intrinsicTraceGradient M (v i k) y) atTop (𝓝 (intrinsicTraceGradient M (g i) y)):=
      ae_all_iff.mpr (fun i=>(hLocal i).2.2.2.2)
    have hEach:∀ᵐ y∂surfaceMeasure M,∀i:I,intrinsicTraceGradient M (g i) y=
      ψ i y•intrinsicTraceGradient M f y+f y•intrinsicTraceGradient M (ψ i) y:=
      ae_all_iff.mpr (fun i=>actualSpatial_intrinsic_mul_ae hM (hψ i).1 hf)
    have hOn:∀ᵐ y∂surfaceMeasure M,y∈M:=ae_restrict_mem hM.1.measurableSet
    filter_upwards[hAE,hEach,hOn] with y hy hEach' hyM
    have hyS:=hM.2.2.1 y hyM
    have he (k:ℕ):intrinsicTraceGradient M (u k) y=∑i,intrinsicTraceGradient M (v i k) y:=
      actualProduct_intrinsic_sum hM (fun i=>v i k) y hyM (fun i=>((hLocal i).1 k).differentiable (by simp) _)
    have hZero:(∑i,intrinsicTraceGradient M (ψ i) y)=0:=by
      rw[←actualProduct_intrinsic_sum hM ψ y hyM (fun i=>(hψ i).1.differentiable (by simp) _)]
      have hEq:EqOn (fun z=>∑i,ψ i z) (fun _=>1) M:=fun z hz=>hψsum z (hM.2.2.1 z hz)
      rw[intrinsicTraceGradient_congr_on hM hEq]
      obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 y hyM
      rw[intrinsicTraceGradient_eq_chart hX ha,actualSpatialChartGrad_eq]
      change actualSpatialChartGradLinear X a (fderiv ℝ (fun _:E n=>1) a)=0
      simp only[fderiv_fun_const,map_zero]
    have he₀:intrinsicTraceGradient M f y=∑i,intrinsicTraceGradient M (g i) y:=by
      simp_rw[hEach',sum_add_distrib,←sum_smul,←smul_sum,hψsum y hyS,one_smul,hZero,smul_zero,add_zero]
    simp_rw[he,he₀]
    exact tendsto_finsetSum _ (fun i _=>hy i)

end YauGap.Hodge
