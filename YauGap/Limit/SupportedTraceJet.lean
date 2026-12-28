module

public import YauGap.Limit.SupportedTraceFace

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension

/-- The square integral of a genuine coordinate jet's norm is exactly
its L² norm squared. -/
theorem coordinateJet_norm_integral {n:ℕ}{K:Set (E n)}[CompactSpace K]
    (p:JetSpace K):‖p‖^2=∫x:K,‖p x‖^2∂jetMeasure K:=by
  rw[←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw[real_inner_self_eq_norm_sq]

/-- Strong value-slot identification yields actual L² convergence of the
smooth approximants to the classical representative on a compact box.
No identity of the first derivative of the representative is needed. -/
theorem coordinate_value_L2 {n:ℕ}{K:Set (E n)}[CompactSpace K]
    {s:ℕ→E n→ℝ}{F:E n→ℝ}
    (hs:∀j x,x∈K→ContDiffAt ℝ ∞ (s j) x)
    (hF:∀x∈K,ContDiffAt ℝ ∞ F x)
    {p:JetSpace K}(hp:Tendsto (fun j=>jetL2 K (s j)) atTop (𝓝 p))
    (hEq:∀ᵐ x:K∂jetMeasure K,valueSlot (p x)=F x.val):
    Tendsto (fun j=>∫x in K,(s j x-F x)^2) atTop (𝓝 0):=by
  let q:=jetL2 K F
  have he:jetValueL2 K p=jetValueL2 K q:=by
    apply Lp.ext
    filter_upwards[jetValueL2_ae p,jetValueL2_ae q,jetL2_ae hF,hEq] with x hx hy hq hxp
    rw[hx,hy,hq,hxp,valueSlot_jet]
  have hT:=((jetValueL2 K).continuous.tendsto _).comp hp
  rw[he] at hT
  have hD:Tendsto (fun j=>jetValueL2 K (jetL2 K (s j))-jetValueL2 K q) atTop (𝓝 0):=by
    simpa only[sub_self,Function.comp_apply] using hT.sub (tendsto_const_nhds (x:=jetValueL2 K q))
  have hN:=hD.norm.pow 2
  rw[norm_zero,zero_pow (by norm_num:2≠0)] at hN
  refine hN.congr ?_
  intro j
  rw[←real_inner_self_eq_norm_sq,L2.inner_def,←integral_jetMeasure K]
  apply integral_congr_ae
  filter_upwards[jetValueL2_ae (jetL2 K (s j)),jetValueL2_ae q,jetL2_ae (hs j),jetL2_ae hF,
    Lp.coeFn_sub (jetValueL2 K (jetL2 K (s j))) (jetValueL2 K q)] with x hx hy hj hq he
  rw[he,Pi.sub_apply,hx,hy,hj,hq,valueSlot_jet,valueSlot_jet,Real.inner_apply,pow_two]

/-- Uniform genuine gradient norm budget for the same strongly convergent
coordinate jets. -/
theorem coordinate_gradient_L2_bound {n:ℕ}{K:Set (E n)}[CompactSpace K]
    {s:ℕ→E n→ℝ}
    (hs:∀j x,x∈K→ContDiffAt ℝ ∞ (s j) x)
    {p:JetSpace K}(hp:Tendsto (fun j=>jetL2 K (s j)) atTop (𝓝 p)):
    ∃D:ℝ,0≤D∧∀ᶠ j in atTop,(∫x in K,‖gradient (s j) x‖^2)≤D:=by
  let D:=(‖p‖+1)^2
  refine ⟨D,sq_nonneg _,?_⟩
  filter_upwards[hp.norm.eventually_lt_const (show ‖p‖<‖p‖+1 by linarith)] with j hj
  have hInt:IntegrableOn (fun x=>‖gradient (s j) x‖^2) K:=
    (show ContinuousOn (fun x=>‖gradient (s j) x‖^2) K from
      fun x hx=>(((InnerProductSpace.toDual ℝ (E n)).symm.continuous.continuousAt.comp
        ((hs j x hx).fderiv_right (m:=1) (by simp)).continuousAt).norm.pow 2).continuousWithinAt).integrableOn_compact
      (isCompact_iff_compactSpace.mpr inferInstance)
  have hMass:IntegrableOn (fun x=>(s j x)^2) K:=
    (show ContinuousOn (fun x=>(s j x)^2) K from
      fun x hx=>((hs j x hx).continuousAt.pow 2).continuousWithinAt).integrableOn_compact
      (isCompact_iff_compactSpace.mpr inferInstance)
  calc
    _≤∫x in K,(s j x)^2+‖gradient (s j) x‖^2:=by
      rw[integral_add hMass hInt]
      exact le_add_of_nonneg_left (setIntegral_nonneg
        (isCompact_iff_compactSpace.mpr inferInstance).measurableSet (fun _ _=>sq_nonneg _))
    _=‖jetL2 K (s j)‖^2:=(jetL2_norm_sq (hs j)).symm
    _≤D:=pow_le_pow_left₀ (norm_nonneg _) hj.le _

end YauGap.Limit
