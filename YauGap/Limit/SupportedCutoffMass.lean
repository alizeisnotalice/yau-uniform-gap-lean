module

public import YauGap.Limit.SupportedContactCutoff
public import YauGap.Limit.SupportedGradientFull

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent

variable {n:ℕ}{M O:Set (E (n+2))}

/-- The literal cost estimate implies the small portion of the low set
where the smooth g cutoff is nonzero, with exact normalized surface
measure and no bound on total mass. -/
theorem contact_cutoff_low_mass (hM:Hypersurface M)(hO:MeasurableSet O)
    {κ:ℝ}(hκ:0≤κ){F v g:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)(hg:ContDiff ℝ ∞ g)
    (hIn:∀x∈O,v x=F x)(hOut:∀x∉O,v x=0)
    (hCut:∀x∈M,3/4≤v x→g x=0)
    {L:Set (E (n+2))}(hL:MeasurableSet L)(hLO:L⊆O):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    μ.real (L∩{x|0<g x}) ≤16*(∫x in O,(1-v x)^2∂μ):=by
  intro μ
  let S:=L∩{x|0<g x}
  have hS:MeasurableSet S:=hL.inter (measurableSet_lt measurable_const hg.continuous.measurable)
  have hμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) _
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hV:(∫x in O,(1-v x)^2∂μ)=∫x in O,(1-F x)^2∂μ:=
    setIntegral_congr_fun hO (fun x hx=>by change (1-v x)^2=(1-F x)^2;rw[hIn x hx])
  have hInt:Integrable (fun x=>(1-F x)^2) μ:=
    (surface_integrable_of_continuousOn hM ((continuous_const.sub hF.continuous).pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have h:=measureReal_le_integral_div μ (hS.inter hM.1.measurableSet)
    (show S∩M⊆O from fun x hx=>hLO hx.1.1) hInt.integrableOn
    (fun _=>sq_nonneg _) (by norm_num:(0:ℝ)<1/16)
    (fun x hx=>by
      have hF1:F x<3/4:=by
        rw[←hIn x (hLO hx.1.1)]
        by_contra hn
        exact (ne_of_gt hx.1.2) (hCut x hx.2 (le_of_not_gt hn))
      nlinarith [sq_nonneg (F x-3/4)])
  have he:μ.real (S∩M)=μ.real S:=by
    rw[inter_comm S M]
    exact congrArg ENNReal.toReal (Measure.measure_inter_eq_of_ae hμ)
  rw[he] at h
  rw[hV]
  exact h.trans (by ring_nf <;> exact le_rfl)

/-- The actual H¹ scalar part of g needs only the upper mass of the
complement of O and the low-set error. -/
theorem contact_cutoff_L2_bound (hM:Hypersurface M)(hO:MeasurableSet O)
    {κ:ℝ}(hκ:0≤κ){F v g:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)(hg:ContDiff ℝ ∞ g)
    (hIn:∀x∈O,v x=F x)(hOut:∀x∉O,v x=0)
    (hCut:∀x∈M,3/4≤v x→g x=0)(hRange:∀x∈M,g x∈Icc (0:ℝ) 1):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    κ*‖surfaceL2 hM g hg.continuous‖^2≤μ.real Oᶜ+16*(∫x in O,(1-v x)^2∂μ):=by
  intro μ
  let S:={x:E (n+2)|0<g x}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const hg.continuous.measurable
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) _
  have hG:Integrable (fun x=>g x^2) μ:=
    (surface_integrable_of_continuousOn hM (hg.continuous.pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  rw[surfaceL2_norm_sq,surfaceMass,mul_surface_integral_eq_scaled hM κ hκ]
  have hBd:(∫x,g x^2∂μ)≤μ.real S:=by
    rw[←show (∫x in S,(1:ℝ)∂μ)=μ.real S by simp[integral_const,smul_eq_mul],←integral_indicator hS]
    apply integral_mono_ae hG ((integrable_const _).indicator hS)
    filter_upwards[hμ] with x hx
    by_cases h:x∈S
    · rw[indicator_of_mem h]
      exact (pow_le_pow_left₀ (hRange x hx).1 (hRange x hx).2 2).trans_eq (one_pow _)
    · have hg0:g x=0:=le_antisymm (le_of_not_gt h) (hRange x hx).1
      rw[indicator_of_notMem h,hg0,zero_pow (by norm_num:2≠0)]
  have hU:S⊆Oᶜ∪(O∩S):=by
    intro x hx
    by_cases ho:x∈O
    · exact Or.inr ⟨ho,hx⟩
    · exact Or.inl ho
  have hSmall:=contact_cutoff_low_mass hM hO hκ hF hg hIn hOut hCut hO Subset.rfl
  exact hBd.trans ((measureReal_mono hU (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hSmall)))

end YauGap.Limit
