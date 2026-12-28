module

public import YauGap.Limit.BulkBandEnergy
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation YauGap.Normal

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- A smooth function with vanishing round gradient on an actual chamber
is constant there and on its closure. The local argument uses the
physical radial retraction and Euclidean mean-value bound; only actual
connectedness of the chamber enters. -/
theorem constant_on_region_of_roundGradient_zero (hM:Hypersurface M)
    (hc:GlobalSides (wall M) c) (s:Bool) {F:E (n+2)→ℝ}
    (hF:ContDiff ℝ ∞ F)
    (hGrad:∀q∈region M c s,roundGradient F q=0):
    ∃t:ℝ,EqOn F (fun _=>t) (closure (region M c s)):=by
  let R:=region M c s
  letI:PreconnectedSpace R:=isPreconnected_iff_preconnectedSpace.mp (hc.region_connected hM s).isPreconnected
  obtain ⟨O,hO,hRO⟩:=hc.region_open hM s
  have hLoc:IsLocallyConstant (fun q:R=>F q.val):=by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    have hx:‖x.val‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s x.property).1
    have hx0:x.val≠0:=by rw[←norm_ne_zero_iff,hx];norm_num
    have hxR:x.val∈region M c s:=x.property
    have hxO:x.val∈O:=(hRO ▸ hxR).2
    have hRad:ContinuousAt radialRetraction x.val:=
      (contDiffAt_radialRetraction (k:=1) hx0).continuousAt
    have hA:∀ᶠ z in 𝓝 x.val,radialRetraction z∈O:=
      hRad (hO.mem_nhds (by rwa[radialRetraction_eq_self_of_norm_eq_one hx]))
    have hB:∀ᶠ z in 𝓝 x.val,1/2 < ‖z‖:=
      ((continuous_norm.continuousAt : ContinuousAt (fun z:E (n+2)=>‖z‖) x.val) (lt_mem_nhds (show (1/2:ℝ) < ‖x.val‖ by rw[hx];norm_num)))
    obtain ⟨r,hr,hSmall⟩:=Metric.mem_nhds_iff.mp (hA.and hB)
    let U: Set R:=Subtype.val ⁻¹' ball x.val r
    refine ⟨U,isOpen_ball.preimage continuous_subtypeVal,mem_ball_self hr,?_⟩
    intro y hy
    have hz0 (z:E (n+2))(hz:z∈ball x.val r):z≠0:=by
      have hZ:(1/2:ℝ)<‖z‖:=(hSmall hz).2
      exact norm_ne_zero_iff.mp (show 0<‖z‖ by linarith).ne'
    have hD (z:E (n+2))(hz:z∈ball x.val r):
        DifferentiableAt ℝ (radialExtension F) z:=
      (contDiffAt_radialExtension (hz0 z hz) hF.contDiffAt).differentiableAt (by simp)
    have hD0 (z:E (n+2))(hz:z∈ball x.val r):‖fderiv ℝ (radialExtension F) z‖≤0:=by
      have hReg:radialRetraction z∈region M c s:=by
        rw[hRO]
        exact ⟨mem_sphere_zero_iff_norm.mpr (normalizedPhysicalChord_unit (hz0 z hz)),(hSmall hz).1⟩
      have hg:‖roundGradient F (radialRetraction z)‖≤(0:ℝ):=by rw[hGrad _ hReg,norm_zero]
      have he:fderiv ℝ (radialExtension F) z=0:=by
        ext v
        have hv:=fderiv_radialExtension_bound (hSmall hz).2 hF (le_refl (0:ℝ)) hg v
        simp only[mul_zero,zero_mul,abs_nonpos_iff] at hv
        simpa using hv
      rw[he,norm_zero]
    have hL:=Convex.norm_image_sub_le_of_norm_fderiv_le hD hD0
      (convex_ball x.val r) (mem_ball_self hr) hy
    have hyS:‖y.val‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s y.property).1
    rw[radialExtension_eq_on_unit _ hx,radialExtension_eq_on_unit _ hyS,zero_mul,
      norm_le_zero_iff,sub_eq_zero] at hL
    exact hL
  obtain ⟨q,hq⟩:R.Nonempty:=(hc.region_connected hM s).nonempty
  refine ⟨F q,closure_minimal ?_ (isClosed_eq hF.continuous continuous_const)⟩
  intro y hy
  exact hLoc.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨q,hq⟩

namespace ActualChamberExtension

variable {hM:Hypersurface M}{hc:GlobalSides (wall M) c}{a:E (n+2)→ℝ}
    {ha:ContDiff ℝ ∞ a}(A:ActualChamberExtension hM hc a ha)

/-- Monotone smooth test vanishing on the common trace vanishes on both
chambers. This is the weak maximum principle proved by the actual
two-sided energy identity, not a maximum-principle assumption. -/
theorem trace_monotone_zero {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hMono:Monotone φ)
    (hTrace:∀q∈M,φ (a q)=0):∀q∈unitSphere n,φ (A.value q)=0:=by
  obtain ⟨b,hb,_,hPair,_,_,_,_⟩:=
    normalPair_reilly_of_ae_valueSlot hM hc ha A.smooth A.rep
  have hPair':Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      (((1:ℝ)/1) • surfaceL2 hM b hb.continuous):=by simpa using hPair
  let g:E (n+2)→ℝ:=fun q=>deriv φ (A.value q)*‖glueSphereRegions M c (roundGradient∘A.chambers) q‖^2
  let G (s:Bool)(q:E (n+2)):ℝ:=deriv φ (A.chambers s q)*‖roundGradient (A.chambers s) q‖^2
  have hGn (q:E (n+2)):0≤g q:=mul_nonneg hMono.deriv_nonneg (sq_nonneg _)
  have hGcont (s:Bool):Continuous (G s):=
    ((hφ.continuous_deriv (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).comp (A.smooth s).continuous).mul
      ((continuous_roundGradient ((A.smooth s).of_le (by simp))).norm.pow 2)
  have hEq (s:Bool){q:E (n+2)}(hq:q∈region M c s):g q=G s q:=by
    have hA:A.value q=A.chambers s q:=eqOn_glueSphereRegions _ s hq
    dsimp[g,G]
    rw[hA,eqOn_glueSphereRegions _ s hq]
    rfl
  have hGi:Integrable g (sphereVolume n):=by
    rw[←sphereVolume_eq_twoSided hM]
    refine (integrableOn_glueSphereRegions hM hc (B:=G)
      (fun s=>(hGcont s).continuousOn)).congr_fun ?_
      (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    intro q hq
    rw[←region_union M c] at hq
    rcases hq with hq|hq
    · rw[eqOn_glueSphereRegions G false hq,hEq false hq]
    · rw[eqOn_glueSphereRegions G true hq,hEq true hq]
  have hB:∫ q,φ (a q)*b q∂surfaceMeasure M=0:=by
    refine (integral_congr_ae (g:=fun _=> (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (μ := μHE[n]) hM.1.measurableSet] with q hq
    simp [hTrace q hq]
  have hI:∫ q,g q∂sphereVolume n=0:=by
    have h:=actual_normalPair_bulk_primitive hM hc ha hb A (κ:=1) (σ:=1)
      (by norm_num) (by norm_num) hPair' hφ
    simpa only [one_mul,ENNReal.ofReal_one,one_smul,hB,g] using h
  have hAE:g=ᵐ[sphereVolume n] 0:=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hGn) hGi).mp hI
  have hGzero (s:Bool)(q:E (n+2))(hq:q∈region M c s):G s q=0:=by
    by_contra h
    have hpos:0<G s q:=lt_of_le_of_ne (mul_nonneg hMono.deriv_nonneg (sq_nonneg _)) (Ne.symm h)
    obtain ⟨O,hO,he⟩:=hc.region_open hM s
    let W:=O∩{x|0<G s x}
    have hW:IsOpen W:=hO.inter (isOpen_lt continuous_const (hGcont s))
    have hqs:q∈unitSphere n:=mem_sphere_zero_iff_norm.mp (region_subset M c s hq).1
    have hp:=sphereVolume_pos_of_mem_open hW hqs ⟨(he ▸ hq).2,hpos⟩
    have hz:sphereVolume n W=0:=by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards[hAE,(show ∀ᵐ x∂sphereVolume n,x∈unitSphere n from
        ae_restrict_mem (isCompact_unitSphere n).measurableSet)] with x hx hxs hxW
      have hxR:x∈region M c s:=he.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr hxs,hxW.1⟩
      exact (ne_of_gt hxW.2) ((hEq s hxR).symm.trans hx)
    exact (ne_of_gt hp) hz
  have hSide (s:Bool):EqOn (φ∘A.chambers s) 0 (closure (region M c s)):=by
    have hGrad:∀q∈region M c s,roundGradient (φ∘A.chambers s) q=0:=by
      intro q hq
      rw[YauGap.Normal.roundGradient_comp (hφ.differentiable (by simp))
        ((A.smooth s).differentiable (by simp))]
      rcases mul_eq_zero.mp (hGzero s q hq) with h|h
      · rw[show deriv φ (A.chambers s q)=0 from h,zero_smul]
      · have h' : ‖roundGradient (A.chambers s) q‖^2=0:=h
        rw[ sq_eq_zero_iff, norm_eq_zero] at h'
        rw[h',smul_zero]
    obtain ⟨t,ht⟩:=constant_on_region_of_roundGradient_zero hM hc s
      (hφ.comp (A.smooth s)) hGrad
    obtain ⟨x,hx⟩:=hM.2.1.nonempty
    have hxc:x∈closure (region M c s):=by rw[hc.region_closure hM];exact Or.inr hx
    have htr:φ (A.chambers s x)=0:=(congrArg φ (A.eqOn_chambers s hx)).trans (hTrace x hx)
    have ht0:t=0:=(ht hxc).symm.trans htr
    subst t
    exact ht
  intro q hq
  rcases A.cover_region_closures hq with h|h
  · exact (congrArg φ (A.eqOn_value_closure false h)).trans (hSide false h)
  · exact (congrArg φ (A.eqOn_value_closure true h)).trans (hSide true h)

/-- Actual harmonic chamber extension preserves every real trace
interval, pointwise on the entire unit sphere, including the interface. -/
theorem range_of_trace_range {lo hi:ℝ}(hTrace:∀q∈M,a q∈Icc lo hi):
    ∀q∈unitSphere n,A.value q∈Icc lo hi:=by
  let φ:ℝ→ℝ:=fun t=>Real.smoothTransition (t-hi)
  have hφ:ContDiff ℝ ∞ φ:=Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hMono:Monotone φ:=fun x y hxy=>Real.smoothTransition.monotone (sub_le_sub_right hxy _)
  have hUpper:=A.trace_monotone_zero hφ hMono (fun q hq=>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hTrace q hq).2))
  let ψ:ℝ→ℝ:=fun t=>-Real.smoothTransition (lo-t)
  have hψ:ContDiff ℝ ∞ ψ:=(Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).neg
  have hMono':Monotone ψ:=fun x y hxy=>neg_le_neg (Real.smoothTransition.monotone (sub_le_sub_left hxy _))
  have hLower:=A.trace_monotone_zero hψ hMono' (fun q hq=>by
    dsimp[ψ];rw[Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hTrace q hq).1),neg_zero])
  intro q hq
  have hU:φ (A.value q)=0:=hUpper q hq
  have hL:ψ (A.value q)=0:=hLower q hq
  change Real.smoothTransition (A.value q-hi)=0 at hU
  change -Real.smoothTransition (lo-A.value q)=0 at hL
  exact ⟨sub_nonpos.mp (Real.smoothTransition.zero_iff_nonpos.mp (neg_eq_zero.mp hL)),
    sub_nonpos.mp (Real.smoothTransition.zero_iff_nonpos.mp hU)⟩

end ActualChamberExtension
end YauGap.Limit
