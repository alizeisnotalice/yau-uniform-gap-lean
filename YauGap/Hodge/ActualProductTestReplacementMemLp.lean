module
public import YauGap.Hodge.ActualProductTestReplacementPoint

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

theorem actualProduct_sphereLip_trace_memLp {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c){f:V→ℝ}{K:ℝ≥0}
    (hf:LipschitzOnWith K f (unitSphere n)):
    MemLp (intrinsicTraceGradient M f) 2 (surfaceMeasure M):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc f hf
  apply (memLp_const P.B).mono' (intrinsicTraceGradient_measurable hM f).aestronglyMeasurable
  filter_upwards[P.trace_limit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx hM
  exact le_of_tendsto hx.norm (Eventually.of_forall (fun j=>P.trace_bound j x hM))

theorem actualProduct_weak_value_memLp {M:Set V}(hM:Hypersurface M)
    {a:V→ℝ}(A:ActualProductWeakCoefficientData M a):
    MemLp a 2 (surfaceMeasure M):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hL:∀ᵐ x∂surfaceMeasure M,Tendsto (fun j=>A.u j x) atTop (𝓝 (a x)):=by
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
    exact A.value_limit x (hM.2.2.1 x hx)
  have hMeas:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>(A.smooth j).continuous.measurable.aestronglyMeasurable (μ:=surfaceMeasure M)) hL
  apply (memLp_const A.B).mono' hMeas
  filter_upwards[hL,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx hM'
  have h:=le_of_tendsto hx.norm (Eventually.of_forall (fun j=>A.value_bound j x (hM.2.2.1 x hM')))
  exact h

/-- Actual strong scalar/gradient L² of every product Hodge test.
Coefficients need only their previously constructed weak data. -/
theorem actualProduct_profile_fields_memLp {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (a b:ι→V→ℝ)(P:∀j,ActualProductWeakCoefficientData M (a j))
    (K:ι→ℝ≥0)(hb:∀j,LipschitzOnWith (K j) (b j) (unitSphere n)):
    MemLp (actualProductTrace M a b) 2 (surfaceMeasure M) ∧
    MemLp (actualProductScalarSum a b) 2 (surfaceMeasure M):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let B(j:ι):=Classical.choice (actualProduct_scalar_data_sphere hM hc (b j) (hb j))
  obtain ⟨_,_,_,η,_,hη,_,_,_⟩:=actualProduct_weak_form_approx_data hM a b P B
  refine ⟨(memLp_congr_ae hη).mp (Lp.memLp η),?_⟩
  have h(j:ι):MemLp (fun x=>a j x*b j x) 2 (surfaceMeasure M):=by
    have hm:=actualProduct_weak_value_memLp hM (P j)
    have hbL:∀ᵐ x∂surfaceMeasure M,Tendsto (fun k=>(B j).u k x) atTop (𝓝 (b j x)):=by
      filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
      exact (B j).value_limit x (hM.2.2.1 x hx)
    have hbM:=aestronglyMeasurable_of_tendsto_ae atTop
      (fun k=>((B j).smooth k).continuous.measurable.aestronglyMeasurable (μ:=surfaceMeasure M)) hbL
    apply (hm.norm.const_mul (B j).B).mono' (hm.aestronglyMeasurable.mul hbM)
    filter_upwards[hbL,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx hxM
    have hB:=le_of_tendsto hx.norm (Eventually.of_forall (fun k=>(B j).value_bound k x (hM.2.2.1 x hxM)))
    change ‖a j x*b j x‖≤(B j).B*‖a j x‖
    rw[norm_mul]
    exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq (mul_comm _ _)
  unfold actualProductScalarSum
  simpa only[Finset.sum_apply] using (memLp_finsetSum (μ:=surfaceMeasure M) (p:=2) (univ:Finset ι) (fun j _=>h j))

end YauGap.Hodge
