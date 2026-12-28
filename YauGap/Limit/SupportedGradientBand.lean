module

public import YauGap.Limit.SupportedUniformSelection
public import YauGap.Normalization.BandPrimitive

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization Green

variable {n:ℕ}{M O:Set (E (n+2))}

/-- Tangential derivative identification from agreement on a relative
open piece of the actual hypersurface. -/
theorem surfaceGradient_congr_on_open (hM:Hypersurface M)(hO:IsOpen O)
    {f g:E (n+2)→ℝ}(hf:Differentiable ℝ f)(hg:Differentiable ℝ g)
    (hEq:EqOn f g (M∩O)):EqOn (surfaceGradient M f) (surfaceGradient M g) (M∩O):=by
  intro x hx
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 x hx.1
  have hpull:f∘X=ᶠ[𝓝 u]g∘X:=by
    filter_upwards[hX.1.mem_nhds hu,
      (hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hu)).tendsto
        (hO.mem_nhds hx.2)] with z hz ho
    exact hEq ⟨Area.patch_image_subset hX Subset.rfl ⟨z,hz,rfl⟩,ho⟩
  let R:=LinearMap.range (fderiv ℝ X u).toLinearMap
  let z:=surfaceGradient M f (X u)-surfaceGradient M g (X u)
  have hz:z∈R:=by
    change surfaceGradient M f (X u)-surfaceGradient M g (X u)∈R
    rw[surfaceGradient,surfaceGradient,surfaceTangent_eq_chart hX hu]
    exact R.sub_mem (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  obtain ⟨a,ha⟩:=hz
  have hza:⟪z,fderiv ℝ X u a⟫_ℝ=0:=by
    change ⟪surfaceGradient M f (X u)-surfaceGradient M g (X u),fderiv ℝ X u a⟫_ℝ=0
    rw[inner_sub_left,inner_surfaceGradient_chartDiff hX hu (hf _) a,
      inner_surfaceGradient_chartDiff hX hu (hg _) a,hpull.fderiv_eq,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((congrArg (fun w=>⟪z,w⟫_ℝ) ha.symm).trans hza))

/-- Actual weak gradient tests on the supported domain agree with the
classical smooth interior representative; this is true by global
Green integration and identification of the scalar value slot. -/
theorem supported_gradient_test (hM:Hypersurface M)(hO:IsOpen O)
    (p:supportedGraph hM O){F:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hRep:p.val.fst=ᵐ[(surfaceMeasure M).restrict O] F)
    {g:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hSup:tsupport g⊆O):
    ⟪p.val.snd,surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ=dirichletForm M F g:=by
  obtain ⟨L,hL,hΔ⟩:=exists_smooth_laplacian hM hg
  let q:graphClosure hM:=⟨p.val,supportedGraph_to_graphClosure hM O p.property⟩
  have H:=graph_green hM q hg hL hΔ
  change ⟪p.val.snd,surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ=
    -⟪p.val.fst,surfaceL2 hM L hL.continuous⟫_ℝ at H
  have he:⟪p.val.fst,surfaceL2 hM L hL.continuous⟫_ℝ=
      ⟪surfaceL2 hM F hF.continuous,surfaceL2 hM L hL.continuous⟫_ℝ:=by
    rw[L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards[(ae_restrict_iff' hO.measurableSet).mp hRep,
      surfaceL2_ae hM F hF.continuous,surfaceL2_ae hM L hL.continuous,
      ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx hFx hLx hm
    by_cases ho:x∈O
    · rw[hx ho,hFx]
    · rw[hLx,laplacian_eq_zero_off_tsupport hM hΔ hm (fun h=>ho (hSup h)),inner_zero_right,inner_zero_right]
  rw[he,←inner_gradient_eq_laplacian hM hF hg hL hΔ,inner_surfaceGradientL2] at H
  exact H

/-- A positive-value band of the actual sublevel solution has no more
classical gradient energy than the genuine minimizer's gradient slot.
The monotone primitive is tested through an actual smooth support
cutoff, not a priori identification of weak derivatives on the boundary. -/
theorem supported_positive_band_energy (hM:Hypersurface M)(hO:IsOpen O)
    (p:supportedGraph hM O){F v:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hv:ContinuousOn v M)(hIn:∀x∈O,v x=F x)(hOut:∀x∉O,v x=0)
    (hRange:∀x∈M,v x∈Icc (0:ℝ) 1)
    (hRep:p.val.fst=ᵐ[(surfaceMeasure M).restrict O] F)
    {c:ℝ}(hc:0<c)(hc1:c≤1):
    (∫x in O∩{x|F x∈Icc c 1},‖surfaceGradient M F x‖^2∂surfaceMeasure M)≤‖p.val.snd‖^2:=by
  obtain ⟨φ,B,_,hφ,_,hFlat,hMono,hBand⟩:=exists_valueBand_primitive hc hc1
  let K:=M∩{x|c/2≤v x}
  have hK:IsCompact K:=hM.1.of_isClosed_subset (hv.preimage_isClosed_of_isClosed hM.1.isClosed isClosed_Ici) inter_subset_left
  have hKO:K⊆O:=by
    intro x hx
    by_contra hn
    have h:c/2≤v x:=hx.2
    rw[hOut x hn] at h
    linarith
  obtain ⟨χ,hχ,hχ1,hχO⟩:=Extension.smooth_cutoff hK hO hKO
  let g:=fun x=>χ x*φ (F x)
  have hg:ContDiff ℝ ∞ g:=hχ.mul (hφ.comp hF)
  have hgO:tsupport g⊆O:=tsupport_mul_subset_left.trans hχO
  have hG (x:E (n+2))(hx:x∈M∩O):g x=φ (F x):=by
    have he:v x=F x:=hIn x hx.2
    by_cases h:x∈K
    · dsimp[g];rw[hχ1 x h,one_mul]
    · have h0:v x<c/2:=lt_of_not_ge (fun h'=>h ⟨hx.1,h'⟩)
      have hn:0≤F x:=he ▸ (hRange x hx.1).1
      have hz:φ (F x)=0:=hFlat _ (by rw[abs_of_nonneg hn,←he];exact h0.le)
      simp[g,hz]
  have hGrad (x:E (n+2))(hx:x∈M∩O):
      surfaceGradient M g x=deriv φ (F x) • surfaceGradient M F x:=by
    rw[surfaceGradient_congr_on_open hM hO (hg.differentiable (by simp))
      ((hφ.comp hF).differentiable (by simp)) hG hx,
      surfaceGradient_scalar_comp (hF.differentiable (by simp) x) ((hφ.differentiable (by simp) _).hasDerivAt)]
  have hGzero (x:E (n+2))(hx:x∉O):surfaceGradient M g x=0:=by
    have h:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hgO h))
    unfold surfaceGradient
    rw[h.gradient_eq]
    change surfaceTangent M x (gradient (fun _=>0) x)=0
    have hz:gradient (fun _ : E (n+2)=> (0:ℝ)) x=0:=gradient_const x 0
    rw[hz,map_zero]
  let μ:=surfaceMeasure M
  let J:=fun x=>deriv φ (F x)*‖surfaceGradient M F x‖^2
  have hJ:Integrable J μ:=(integrable_surfaceGradient_sq hM (hF.of_le (by simp))).bdd_mul
    ((hφ.continuous_deriv (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).comp hF.continuous).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw[Real.norm_eq_abs,abs_of_nonneg (hMono _).1];exact (hMono _).2)
  let I:=∫x in O,J x∂μ
  have hI:0≤I:=setIntegral_nonneg hO.measurableSet (fun _ _=>mul_nonneg (hMono _).1 (sq_nonneg _))
  have hIEq:dirichletForm M F g=I:=by
    unfold dirichletForm I
    rw[←integral_indicator hO.measurableSet]
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx
    by_cases h:x∈O
    · rw[hGrad x ⟨hx,h⟩,indicator_of_mem h,real_inner_smul_right,real_inner_self_eq_norm_sq]
    · rw[hGzero x h,indicator_of_notMem h,inner_zero_right]
  have hN:‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤I:=by
    unfold I
    rw[surfaceGradientL2_norm_sq,dirichletEnergy,←integral_indicator hO.measurableSet]
    apply integral_mono_ae (integrable_surfaceGradient_sq hM (hg.of_le (by simp)))
      (hJ.indicator hO.measurableSet)
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx
    by_cases h:x∈O
    · rw[hGrad x ⟨hx,h⟩,indicator_of_mem h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hMono _).1,mul_pow]
      have hd:deriv φ (F x)^2≤deriv φ (F x):=by
        nlinarith [mul_nonneg (hMono (F x)).1 (sub_nonneg.mpr (hMono (F x)).2)]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    · rw[hGzero x h,indicator_of_notMem h,norm_zero,zero_pow (by norm_num:2≠0)]
  have hIbd:I≤‖p.val.snd‖^2:=by
    have hTest:=supported_gradient_test hM hO p hF hRep hg hgO
    rw[hIEq] at hTest
    have hCS:=real_inner_le_norm p.val.snd (surfaceGradientL2 hM g (hg.of_le (by simp)))
    rw[hTest] at hCS
    have hR:‖surfaceGradientL2 hM g (hg.of_le (by simp))‖≤Real.sqrt I:=Real.le_sqrt_of_sq_le hN
    have hIle:=hCS.trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
    by_cases h:I=0
    · simp[h]
    · have hS:0<Real.sqrt I:=Real.sqrt_pos.mpr (lt_of_le_of_ne hI (Ne.symm h))
      have hsq:=Real.sq_sqrt hI
      have hRoot:Real.sqrt I≤‖p.val.snd‖:=by
        apply (mul_le_mul_iff_right₀ hS).mp
        rw[←pow_two,hsq]
        simpa only[mul_comm (Real.sqrt I) ‖p.val.snd‖] using hIle
      rw[←hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot 2
  refine le_trans ?_ hIbd
  unfold I
  have hS:MeasurableSet (O∩{x|F x∈Icc c 1}):=hO.measurableSet.inter (isClosed_Icc.measurableSet.preimage hF.continuous.measurable)
  rw[←integral_indicator hS,←integral_indicator hO.measurableSet]
  apply integral_mono_ae ((integrable_surfaceGradient_sq hM (hF.of_le (by simp))).indicator hS)
    (hJ.indicator hO.measurableSet)
  filter_upwards [] with x
  by_cases h:x∈O∩{x|F x∈Icc c 1}
  · rw[indicator_of_mem h,indicator_of_mem h.1]
    have hf0:0≤F x:=hc.le.trans h.2.1
    dsimp[J]
    exact le_mul_of_one_le_left (sq_nonneg _) (hBand _ (by rw[abs_of_nonneg hf0];exact h.2.1)
      (by rw[abs_of_nonneg hf0];exact h.2.2))
  · rw[indicator_of_notMem h]
    exact indicator_nonneg (fun _ _=>mul_nonneg (hMono _).1 (sq_nonneg _)) _

end YauGap.Limit
