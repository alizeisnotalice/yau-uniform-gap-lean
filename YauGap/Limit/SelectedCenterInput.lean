module
public import YauGap.Normalization.SelectedPhysicalHodge
public import YauGap.Limit.ActualMajorantTail
public import YauGap.Limit.ActualCenterRegion
public import YauGap.Frequency.FilteredPhysicalBudgets

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The canonical full H on the exact selected surfaces, using their
already chosen smooth majorant and the original fixed power range. -/
def selectedPositiveH (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ):SmoothPhysicalTrace n:=
  positivePowerSum (hM (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i)
    (n+6) (2*(n+8))

theorem selectedPositiveH_tail (P:SelectedPhysicalData M hM)(hn:0<n):
    ∀c:ℝ,0<c→∃W:ℝ,0<W∧∀i,
      (∫q in {q|c≤ |(selectedPositiveH P hn i).value q|},|(selectedPositiveH P hn i).value q|^(3/2:ℝ)
      ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (M (P.k i))))≤W:=by
  let N i:=M (P.k i)
  let hN i:=hM (P.k i)
  have hK:UniformPhysicalTail N P.κ (fun i=>(P.H i).vec (hN i)):=by
    intro c hc
    obtain ⟨W,hW,hBound⟩:=P.majorant_tail c hc
    refine ⟨W,hW,fun i=>?_⟩
    rw[actual_smoothTail_eq (hN i)]
    have he:∀q,0≤(P.H i).value q:=fun q=>(abs_nonneg _).trans (P.majorant i q)
    simp_rw[abs_of_nonneg (he _)]
    exact hBound i
  have hH:=positivePowerSum_uniform_tail N hN hn (fun i=>P.σ i/P.κ i) P.κ
    (fun i=>div_pos (P.hσ i) (P.hκ i)) (fun i=>(P.hκ i).le) P.H hK (n+6) (2*(n+8))
  intro c hc
  obtain ⟨W,hW,hB⟩:=hH (c/2) (by positivity)
  refine ⟨W,hW,fun i=>?_⟩
  let A:=selectedPositiveH P hn i
  have hB':physicalTailMoment (ENNReal.ofReal (P.κ i)•surfaceMeasure (N i)) (c/2) (A.vec (hN i))≤W:=hB i
  rw[actual_smoothTail_eq (hN i)] at hB'
  have hInt:Integrable (fun q=>|A.value q|^(3/2:ℝ)) (ENNReal.ofReal (P.κ i)•surfaceMeasure (N i)):=
    (surface_integrable_of_continuousOn (hN i)
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp A.smooth.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  exact (setIntegral_mono_set hInt.integrableOn (Eventually.of_forall fun q=>Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun q hq=>(by change c/2< |A.value q|;linarith[show c≤ |A.value q| from hq]))).trans hB'

theorem selectedFilter_tail (P:SelectedPhysicalData M hM)(hn:0<n)(p a b:ℕ):
    ∀c:ℝ,0<c→∃W:ℝ,0<W∧∀i,
      let F:=physicalFilter (hM (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)
      (∫q in {q|c≤ |F.value q|},|F.value q|^(3/2:ℝ)
        ∂(ENNReal.ofReal (P.κ i)•surfaceMeasure (M (P.k i))))≤W:=by
  intro c hc
  obtain ⟨W,hW,hTail⟩:=physicalFilter_uniform_tail hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
    (fun i=>P.σ i/P.κ i) P.κ (fun i=>div_pos (P.hσ i) (P.hκ i))
    (fun i=>(P.hκ i).le) P.u P.tail p a b (c/2) (by positivity)
  refine ⟨W,hW,fun i=>?_⟩
  let F:=physicalFilter (hM (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)
  have hInt:Integrable (fun q=>|F.value q|^(3/2:ℝ)) (ENNReal.ofReal (P.κ i)•surfaceMeasure (M (P.k i))):=
    (surface_integrable_of_continuousOn (hM (P.k i))
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp F.smooth.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  exact (setIntegral_mono_set hInt.integrableOn (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun q hq=>(by change c/2< |F.value q|;linarith[show c≤ |F.value q| from hq]))).trans (hTail i)

/-- The original reflection error of the actual filtered trace tends to
zero on the same selected normalized area, by true L² filter closeness
and actual reflection contraction. -/
theorem selectedFilter_reflection_zero (P:SelectedPhysicalData M hM)(hn:0<n)
    {p a b:ℕ}(hab:a+b=2*p):
    Tendsto (fun i=>P.κ i*‖reflection (hM (P.k i)) (P.σ i/P.κ i)
      ((physicalFilter (hM (P.k i)) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)).vec (hM (P.k i)))‖^2)
      atTop (𝓝 0):=by
  let N i:=M (P.k i)
  let hN i:=hM (P.k i)
  let t i:=P.σ i/P.κ i
  let F i:=physicalFilter (hN i) hn (div_pos (P.hσ i) (P.hκ i)) p a b (P.u i)
  have hR:Tendsto (fun i=>P.κ i*‖reflection (hN i) (t i) ((P.u i).vec (hN i))‖^2) atTop (𝓝 0):=
    P.reflection_zero.congr fun i=>physical_area_reflection_identity (hN i) (P.hκ i).le (t i) (P.u i)
  have hE:=physicalFilter_scaled_error_tendsto hn N hN t P.κ
    (fun i=>div_pos (P.hσ i) (P.hκ i)) (fun i=>(P.hκ i).le) P.u hab P.reflection_zero
  have hClose:Tendsto (fun i=>P.κ i*‖(F i).vec (hN i)-(P.u i).vec (hN i)‖^2) atTop (𝓝 0):=
    hE.congr fun i=>actual_scaled_surface_sub_sq (hN i) (P.hκ i).le (F i) (P.u i)
  apply squeeze_zero (fun i=>mul_nonneg (P.hκ i).le (sq_nonneg _))
    (fun i=>show P.κ i*‖reflection (hN i) (t i) ((F i).vec (hN i))‖^2≤
       2*(P.κ i*‖(F i).vec (hN i)-(P.u i).vec (hN i)‖^2+
          P.κ i*‖reflection (hN i) (t i) ((P.u i).vec (hN i))‖^2) from ?_)
  · simpa only[zero_add,mul_zero] using (hClose.add hR).const_mul 2
  · let X:=(F i).vec (hN i)
    let Y:=(P.u i).vec (hN i)
    let R:=reflection (hN i) (t i)
    have hTri:‖R X‖≤‖X-Y‖+‖R Y‖:=by
      have he:=norm_add_le (R (X-Y)) (R Y)
      rw[←map_add,sub_add_cancel] at he
      exact he.trans (add_le_add (reflection_contract (hN i) (div_pos (P.hσ i) (P.hκ i)) (X-Y)) le_rfl)
    have hs:=pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hSq:‖R X‖^2≤2*(‖X-Y‖^2+‖R Y‖^2):=by nlinarith[hs,sq_nonneg (‖X-Y‖-‖R Y‖)]
    exact (mul_le_mul_of_nonneg_left hSq (P.hκ i).le).trans_eq (by ring)

end YauGap.Limit
