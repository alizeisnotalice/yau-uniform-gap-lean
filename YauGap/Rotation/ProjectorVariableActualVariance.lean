module

public import YauGap.Rotation.ProjectorVariableActualDiscard
public import YauGap.Rotation.ProjectorNormalMatrix
public import YauGap.Rotation.RootWedgePhysicalAngle
public import YauGap.Rotation.ProjectorGoodPairing

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" => CovariantTensor n

/-- Actual Euclidean normal projector with the same Borel representative as
the wedge term; zero off the physical interface. -/
def projectorVariableMatrix (M:Set V) (c:Round n→Bool) (q:V) : T :=
  normalProjectorMatrix (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (rootWedgeNormalExt M c q)

theorem projectorVariableMatrix_measurable {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) :
    Measurable (projectorVariableMatrix M c) := by
  unfold projectorVariableMatrix normalProjectorMatrix
  have hN:=root_wedge_normalExt_measurable hM hc
  apply (PiLp.continuous_toLp 2 (fun _ :Fin (n+2)×Fin (n+2)=>ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro ij
  have he := ((EuclideanSpace.basisFun (Fin (n+2)) ℝ).repr.continuous).measurable.comp hN
  exact ((PiLp.continuous_apply 2 (fun _ :Fin (n+2)=>ℝ) ij.1).measurable.comp he).mul
    ((PiLp.continuous_apply 2 (fun _ :Fin (n+2)=>ℝ) ij.2).measurable.comp he)

theorem projectorVariableMatrix_bound {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (q:V) :
    ‖projectorVariableMatrix M c q‖≤1 := by
  by_cases hq:q∈M
  · unfold projectorVariableMatrix
    rw [root_wedge_normalExt_eq hq,norm_normalProjectorMatrix _ (outwardSphereNormal_spec hM hc hq).1]
  · have hN:rootWedgeNormalExt M c q=0:=by simp [rootWedgeNormalExt,hq]
    unfold projectorVariableMatrix normalProjectorMatrix
    rw [hN]
    have he : WithLp.toLp 2 (fun _ :Fin (n+2)×Fin (n+2)=>(0:ℝ)) = (0:T) := rfl
    simp only [map_zero,PiLp.zero_apply,zero_mul,he,norm_zero,zero_le_one]

theorem projectorVariableMatrix_memLp {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (μ:Measure V) [IsFiniteMeasure μ] :
    MemLp (projectorVariableMatrix M c) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (projectorVariableMatrix_measurable hM hc).aestronglyMeasurable).2
  apply (integrable_const (1:ℝ)).mono'
    ((projectorVariableMatrix_measurable hM hc).aestronglyMeasurable.norm.pow 2)
  filter_upwards [] with q
  change ‖‖projectorVariableMatrix M c q‖^2‖≤1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (projectorVariableMatrix_bound hM hc q) 2

/-- Actual bad balls have positive physical mass; the pair-integral expense
has exactly the threshold squared, including small or zero patch masses. -/
theorem projectorVariable_actual_bad_pair {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (μ:Measure V) [IsFiniteMeasure μ]
    {δ:ℝ} (hδ:0<δ) (hbad:δ≤projectorVariance μ (projectorVariableMatrix M c)) :
    δ^2/2≤∫ x, (∫ y,‖projectorVariableMatrix M c x-projectorVariableMatrix M c y‖^2∂μ)∂μ := by
  have hP:=projectorVariableMatrix_memLp hM hc μ
  have hm:0<μ.real univ:=by
    by_contra hn
    have hz:μ.real univ=0:=le_antisymm (le_of_not_gt hn) (measureReal_nonneg)
    have hμ:μ=0:=Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff _).mp hz |>.elim id (fun h=>False.elim (measure_ne_top μ univ h)))
    simp [hμ,projectorVariance] at hbad
    exact (not_le_of_gt hδ) hbad
  have h:=projector_bad_patch_pair_cost (hP.integrable (by norm_num))
    (hP.integrable_norm_pow (by decide)) hm (K:=1) (by norm_num) hδ
    (Eventually.of_forall (projectorVariableMatrix_bound hM hc)) hbad
  simpa using h.2

theorem projectorVariable_actual_bad_cost {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (μ:Measure V) [IsFiniteMeasure μ]
    {ι:Type*} (I:Finset ι) (S:ι→Set V) (r:ι→ℝ) {σ η C:ℝ}
    (hσ:0<σ) (hη:0<η) (hr:∀i∈I,0<r i)
    (hbad:∀i∈I,η*(σ/r i)*(r i)^n≤projectorVariance (μ.restrict (S i)) (projectorVariableMatrix M c))
    (hpair:∑ i∈I,(∫ x in S i,∫ y in S i,‖projectorVariableMatrix M c x-projectorVariableMatrix M c y‖^2∂μ∂μ)/
      (σ*(r i)^(n+1))≤C) :
    ∑ i∈I,σ*(r i)^n/(r i)^3≤(2/η^2)*C := by
  let pair i := ∫ x in S i,∫ y in S i,‖projectorVariableMatrix M c x-projectorVariableMatrix M c y‖^2∂μ∂μ
  have hCost i (hi:i∈I) : (η*(σ/r i)*(r i)^n)^2/(2*(1:ℝ)^2)≤pair i := by
    have hri:=hr i hi
    have hδ:0<η*(σ/r i)*(r i)^n:=by positivity
    simpa only [one_pow,mul_one,pair] using projectorVariable_actual_bad_pair hM hc (μ.restrict (S i)) hδ (hbad i hi)
  simpa using sum_bad_patch_scale_cost I n hσ hη (K:=1) (by norm_num) hr hCost hpair

/-- The mean entry is a bounded actual scalar, also on zero-mass patches. -/
theorem projectorVariable_actual_mean_entry {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c) (μ:Measure V) [IsFiniteMeasure μ]
    (a b:Fin (n+2)) : |projectorMean μ (projectorVariableMatrix M c) (a,b)|≤1 := by
  have hP:=projectorVariableMatrix_memLp hM hc μ
  by_cases hm:0<μ.real univ
  · have h:=norm_projectorMean_le (hP.integrable (by norm_num)) hm
      (Eventually.of_forall (projectorVariableMatrix_bound hM hc))
    exact (PiLp.norm_apply_le (projectorMean μ (projectorVariableMatrix M c)) (a,b)).trans h
  · have hz:μ.real univ=0:=le_antisymm (le_of_not_gt hm) measureReal_nonneg
    simp [projectorMean,hz]

end YauGap.Rotation
