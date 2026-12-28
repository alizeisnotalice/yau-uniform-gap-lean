module
public import YauGap.Limit.ActualMajorantSumEnergy
public import YauGap.Limit.PositivePowerDistribution
public import YauGap.Sampling.LocalChamberVolume

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
  {hM:Hypersurface M}{hc:GlobalSides (wall M) c}

namespace ActualChamberExtension

/-- The same trace on the actual surface determines the continuous
harmonic extension throughout the sphere and the one-sided spherical
gradient on both open chambers. -/
theorem value_eq_of_trace {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)
    (h:EqOn a b M):EqOn A.value B.value (unitSphere n):=
  fun q hq=>le_antisymm (A.mono_of_trace B (fun x hx=>(h hx).le) q hq)
    (B.mono_of_trace A (fun x hx=>(h hx).ge) q hq)

theorem grad_eq_of_value {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)
    (he:EqOn A.value B.value (unitSphere n))(s:Bool){q:E (n+2)}
    (hq:q∈region M c s):roundGradient (A.chambers s) q=roundGradient (B.chambers s) q:=by
  obtain ⟨O,hO,hEq⟩:=hc.region_open hM s
  have hqO:q∈O:=(hEq ▸ hq).2
  have hqS:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s hq).1
  have hNear:∀ᶠ y in 𝓝 q,‖y‖=1→A.chambers s y=B.chambers s y:=by
    filter_upwards[hO.mem_nhds hqO] with y hy hyS
    have hr:y∈region M c s:=hEq.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr hyS,hy⟩
    have hA:A.value y=A.chambers s y:=eqOn_glueSphereRegions _ s hr
    have hB:B.value y=B.chambers s y:=eqOn_glueSphereRegions _ s hr
    exact hA.symm.trans ((he hyS).trans hB)
  exact sphereVolumeGradient_eq_of_eventuallyEq_on_sphere q hqS _ _
    ((A.smooth s).differentiable (by simp) q) ((B.smooth s).differentiable (by simp) q) hNear

theorem grad_eq_of_trace {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)
    (h:EqOn a b M)(s:Bool){q:E (n+2)}(hq:q∈region M c s):
    roundGradient (A.chambers s) q=roundGradient (B.chambers s) q:=
  A.grad_eq_of_value B (A.value_eq_of_trace B h) s hq

theorem roundGradient_add_smooth {a b:E (n+2)→ℝ}
    (ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)(q:E (n+2)):
    roundGradient (fun x=>a x+b x) q=roundGradient a q+roundGradient b q:=by
  have hD:=((ha.differentiable (by simp) q).hasFDerivAt.add
    (hb.differentiable (by simp) q).hasFDerivAt).fderiv
  change fderiv ℝ (fun x=>a x+b x) q=fderiv ℝ a q+fderiv ℝ b q at hD
  simp only[roundGradient,gradient,hD,map_add,roundProjection,inner_add_left,add_smul]
  abel

theorem roundGradient_scale_smooth {a:E (n+2)→ℝ}
    (ha:ContDiff ℝ ∞ a)(t:ℝ)(q:E (n+2)):
    roundGradient (fun x=>t*a x) q=t•roundGradient a q:=by
  have hD:=((ha.differentiable (by simp) q).hasFDerivAt.const_mul t).fderiv
  simp only[roundGradient,gradient,hD,map_smul,roundProjection,real_inner_smul_left,smul_sub,smul_smul]

/-- The canonical extension of a finite sum equals the actual finite sum
of extensions, pointwise, and its one-sided gradient is their sum. -/
theorem traceSum_value_gradient {ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n)
    (A:∀j,ActualChamberExtension hM hc (a j).value (a j).smooth)
    (H:ActualChamberExtension hM hc (traceSum S a).value (traceSum S a).smooth):
    (∀q∈unitSphere n,H.value q=∑j∈S,(A j).value q) ∧
    (∀ s q,q∈region M c s → roundGradient (H.chambers s) q=
      ∑j∈S,roundGradient ((A j).chambers s) q):=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    have h0:∀q∈unitSphere n,H.value q=0:=fun q hq=>le_antisymm
      (H.range_of_trace_range (lo:=0) (hi:=0) (by intro x hx;change (∑j∈(∅:Finset ι),(a j).value x)∈Icc _ _;simp) q hq).2
      (H.range_of_trace_range (lo:=0) (hi:=0) (by intro x hx;change (∑j∈(∅:Finset ι),(a j).value x)∈Icc _ _;simp) q hq).1
    refine ⟨fun q hq=>by simpa using h0 q hq,?_⟩
    intro s q hq
    obtain ⟨O,hO,hEq⟩:=hc.region_open hM s
    have hnear:∀ᶠ y in 𝓝 q,‖y‖=1→H.chambers s y=0:=by
      filter_upwards[hO.mem_nhds (show q∈O from (hEq ▸ hq).2)] with y hy hs
      have hR:y∈region M c s:=hEq.symm ▸ ⟨mem_sphere_zero_iff_norm.mpr hs,hy⟩
      exact (eqOn_glueSphereRegions H.chambers s hR).symm.trans (h0 y hs)
    have h:=sphereVolumeGradient_eq_of_eventuallyEq_on_sphere q
      (mem_sphere_zero_iff_norm.mp (region_subset M c s hq).1) (H.chambers s) (fun _=>0)
      ((H.smooth s).differentiable (by simp) q) (differentiableAt_const 0) hnear
    change roundGradient (H.chambers s) q=roundGradient (fun _=>0) q at h
    rw[h,Finset.sum_empty]
    simp[roundGradient,gradient,roundProjection]
  | insert j S hj ih=>
    obtain ⟨J⟩:=exists_actualChamberExtension hM hc (traceSum S a).smooth
    have hJ:=ih J
    let B:=(A j).add J
    have hTrace:EqOn (traceSum (insert j S) a).value (fun x=>(a j).value x+(traceSum S a).value x) M:=by
      intro x hx
      change (∑k∈insert j S,(a k).value x)=(a j).value x+∑k∈S,(a k).value x
      exact Finset.sum_insert hj
    refine ⟨?_ ,?_⟩
    · intro q hq
      rw[H.value_eq_of_trace B hTrace hq]
      change ((A j).add J).value q=_
      rw[value_add,hJ.1 q hq,Finset.sum_insert hj]
    · intro s q hq
      rw[H.grad_eq_of_trace B hTrace s hq]
      change roundGradient (fun x=>(A j).chambers s x+J.chambers s x) q=_
      rw[roundGradient_add_smooth ((A j).smooth s) (J.smooth s),Finset.sum_insert hj]
      exact congrArg (roundGradient ((A j).chambers s) q+·) (hJ.2 s q hq)

end ActualChamberExtension
end YauGap.Limit
