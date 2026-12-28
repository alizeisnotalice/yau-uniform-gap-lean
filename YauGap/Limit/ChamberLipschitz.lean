module

public import YauGap.Limit.PhysicalChord

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology NNReal
open MeasureTheory Set Filter Function Metric
open YauGap.Harmonic YauGap.Geometry YauGap.Separation

namespace YauGap.Limit

namespace ActualChamberExtension

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool}
    {hM : Hypersurface M} {hc : GlobalSides (wall M) c} {a : E (n+2)→ℝ}
    {ha : ContDiff ℝ ∞ a} (A : ActualChamberExtension hM hc a ha)

theorem eqOn_value_closure (s : Bool) : EqOn A.value (A.chambers s) (closure (region M c s)) := by
  rw [hc.region_closure hM]
  intro q hq
  rcases hq with hq|hq
  · exact eqOn_glueSphereRegions A.chambers s hq
  · exact (A.eqOn_value hq).trans (A.eqOn_chambers s hq).symm

include A in
theorem cover_region_closures : unitSphere n⊆closure (region M c false) ∪ closure (region M c true) := by
  intro q hq
  by_cases hm : q∈M
  · exact Or.inl ((hc.region_closure hM false).symm ▸ (Or.inr hm : q∈region M c false∪M))
  · have hR:q∈region M c false∪region M c true:=by
      rw [region_union]; exact ⟨mem_sphere_zero_iff_norm.mpr hq,hm⟩
    exact hR.elim (fun h=>Or.inl (subset_closure h)) (fun h=>Or.inr (subset_closure h))

theorem continuousOn_value : ContinuousOn A.value (unitSphere n) := by
  have hSide (s:Bool):ContinuousOn A.value (closure (region M c s)) :=
    (A.smooth s).continuous.continuousOn.congr (A.eqOn_value_closure s)
  exact ((hSide false).union_of_isClosed (hSide true) isClosed_closure isClosed_closure).mono A.cover_region_closures

/-- The local bound on either one-sided classical spherical gradient gives
a chord Lipschitz bound for the actual continuous glued function. The
constant is uniform even if there are infinitely many interface crossings. -/
theorem lipschitzOn_cap {p:E (n+2)} (hp:‖p‖=1) {R:ℝ} (hR:0<R)(hR1:R≤1) (K:ℝ≥0)
    (hGrad:∀s q,q∈closure (region M c s)→q∈ball p R→‖roundGradient (A.chambers s) q‖≤K):
    LipschitzOnWith (2*K) A.value (ball p R∩unitSphere n) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let z:=physicalChord x y
  let u:=fun t:ℝ=>radialRetraction (z t)
  have hCap (t:ℝ)(ht:t∈Icc 0 1): 1/2<‖z t‖ ∧ ‖u t‖=1 ∧ dist (u t) p<R:=
    physicalChord_cap hp hx.2 hy.2 hR hR1 hx.1 hy.1 ht
  have hZ0 (t:ℝ)(ht:t∈Icc 0 1):z t≠0:=norm_ne_zero_iff.mp (show 0<‖z t‖ by linarith [(hCap t ht).1]).ne'
  have hDz (t:ℝ):HasDerivAt z (y-x) t:=by
    change HasDerivAt (fun t:ℝ=>x+t • (y-x)) (y-x) t
    apply (hasDerivAt_const_add_iff x).2
    simpa only[one_smul,id_eq] using (hasDerivAt_id t).smul_const (y-x)
  have hU:ContinuousOn u (Icc 0 1):=by
    intro t ht
    exact ((contDiffAt_radialRetraction (k:=1) (hZ0 t ht)).continuousAt.comp (hDz t).continuousAt).continuousWithinAt
  let S (s:Bool):Set ℝ:=Icc 0 1∩u ⁻¹' (closure (region M c s))
  have hS:∀s,IsClosed (S s):=fun s=>hU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hCover:Icc (0:ℝ) 1⊆S false∪S true:=by
    intro t ht
    exact (A.cover_region_closures (show u t∈unitSphere n from (hCap t ht).2.1)).elim
      (fun h=>Or.inl ⟨ht,h⟩) (fun h=>Or.inr ⟨ht,h⟩)
  let f:=A.value ∘ u
  let g (s:Bool):ℝ→ℝ:=(radialExtension (A.chambers s)) ∘ z
  let g' (s:Bool)(t:ℝ):ℝ:= fderiv ℝ (radialExtension (A.chambers s)) (z t) (y-x)
  have hEq:∀s,EqOn f (g s) (S s∩Icc 0 1):=by
    intro s t ht
    exact A.eqOn_value_closure s ht.1.2
  have hD (s:Bool)(t:ℝ)(ht:t∈Icc 0 1):HasDerivAt (g s) (g' s t) t:=by
    have hCD:=contDiffAt_radialExtension (hZ0 t ht) (A.smooth s).contDiffAt
    exact ((hCD.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t (hDz t)
  have hCont:∀s,ContinuousOn (g s) (S s∩Icc 0 1):=
    fun s t ht=>(hD s t ht.2).continuousAt.continuousWithinAt
  have hBd:∀s t,t∈S s∩Ico 0 1→|g' s t|≤2*(K:ℝ)*‖y-x‖:=by
    intro s t ht
    exact fderiv_radialExtension_bound (hCap t ht.1.1).1 (A.smooth s) K.coe_nonneg
      (hGrad s (u t) ht.1.2 (hCap t ht.1.1).2.2) (y-x)
  have h := gluedSegment_abs (by norm_num : (0:ℝ)≤1) S hS hCover f g g' hEq hCont
    (fun s t ht=>hD s t ht.1.1) hBd
  have hx0:u 0=x:=by simp [u,z,physicalChord,radialRetraction_eq_self_of_norm_eq_one hx.2]
  have hy1:u 1=y:=by
    change radialRetraction (x+(1:ℝ) • (y-x))=y
    rw [one_smul,show x+(y-x)=y by abel,radialRetraction_eq_self_of_norm_eq_one hy.2]
  change |A.value (u 1)-A.value (u 0)|≤_ at h
  rw [hx0,hy1,sub_zero,mul_one] at h
  rw [Real.dist_eq,abs_sub_comm,dist_comm x y,dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat]
  exact h

/-- Extend a one-sided pointwise bound from the open chambers to their
closures locally inside the same open chord ball. -/
theorem lipschitzOn_cap_of_open_gradient {p:E (n+2)} (hp:‖p‖=1) {R:ℝ} (hR:0<R)(hR1:R≤1) (K:ℝ≥0)
    (hGrad:∀s q,q∈region M c s→q∈ball p R→‖roundGradient (A.chambers s) q‖≤K):
    LipschitzOnWith (2*K) A.value (ball p R∩unitSphere n) := by
  apply A.lipschitzOn_cap hp hR hR1 K
  intro s q hq hB
  have hC:ContinuousAt (fun q=>‖roundGradient (A.chambers s) q‖) q:=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt (A.smooth s).contDiffAt).continuousAt.norm
  have hN:ball p R∈𝓝 q:=isOpen_ball.mem_nhds hB
  have hMem:NeBot (𝓝[region M c s] q):=mem_closure_iff_nhdsWithin_neBot.mp hq
  have hT : Tendsto (fun y=>‖roundGradient (A.chambers s) y‖) (𝓝[region M c s] q)
      (𝓝 ‖roundGradient (A.chambers s) q‖) := hC.continuousWithinAt
  apply le_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hN] with y hy hyB
  exact hGrad s y hy hyB

end ActualChamberExtension
end YauGap.Limit
