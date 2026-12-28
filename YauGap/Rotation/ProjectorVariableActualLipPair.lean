module
public import YauGap.Rotation.ProjectorVariableActualLipExtension

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Uniform scalar convergence of the genuine mollified coefficient gives
actual convergence of each surface pairing, including every measurable
normal projector entry. It uses the true physical surface measure. -/
theorem projectorVariable_lip_pair_limit {μ:Measure V} {D Y:V→V} (hD:MemLp D 2 μ) (hY:MemLp Y 2 μ)
    {p f:V→ℝ} (hp:Measurable p) (hpb:∀q,|p q|≤1)
    (g:ℕ→V→ℝ) (hG:∀j,Measurable (g j)) {B:ℝ} (hB:0≤B)
    (hBound:∀j q,|g j q|≤B) (hLim:∀ᵐ q∂μ,Tendsto (fun j=>g j q) atTop (𝓝 (f q))):
    Tendsto (fun j=>∫q,p q*g j q*⟪D q,Y q⟫_ℝ∂μ) atTop
      (𝓝 (∫q,p q*f q*⟪D q,Y q⟫_ℝ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun q=>B*(‖D q‖*‖Y q‖))
  · exact Eventually.of_forall fun j=>(hp.aestronglyMeasurable.mul (hG j).aestronglyMeasurable).mul
      (hD.aestronglyMeasurable.inner hY.aestronglyMeasurable)
  · exact Eventually.of_forall fun j=>Eventually.of_forall fun q=>by
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      have h:=mul_le_mul_of_nonneg_left (hBound j q) (abs_nonneg (p q))
      have h' := mul_le_mul_of_nonneg_right (hpb q) hB
      rw [one_mul] at h'
      exact (mul_le_mul_of_nonneg_right (h.trans h') (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hB)
  · exact (hD.norm.integrable_mul hY.norm).const_mul _
  · filter_upwards [hLim] with q hq
    exact (hq.const_mul (p q)).mul_const _

/-- Choose one approximation index for the whole active finite family
at each sequence index. The squared error is negligible after division
by the actual positive scale; no uniform limit in the changing surface
or active cardinality is asserted. -/
theorem projectorVariable_finite_pair_approx {ι:Type*} (I:ℕ→Finset ι) (σ:ℕ→ℝ) (hσ:∀i,0<σ i)
    (a:ℕ→ι→ℝ) (b:ℕ→ℕ→ι→ℝ)
    (h:∀i k,k∈I i→Tendsto (fun j=>b i j k) atTop (𝓝 (a i k))):
    ∃j:ℕ→ℕ,∀i,(∑k∈I i,(b i (j i) k-a i k)^2)/σ i≤1/((i:ℝ)+1) := by
  have hT i:Tendsto (fun j=>(∑k∈I i,(b i j k-a i k)^2)/σ i) atTop (𝓝 0):=by
    have hS:=tendsto_finsetSum (I i) (fun k hk=>((h i k hk).sub_const (a i k)).pow 2)
    have H:Tendsto (fun j=>∑k∈I i,(b i j k-a i k)^2) atTop (𝓝 0):=by
      simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero] using hS
    simpa only [zero_div] using H.div_const (σ i)
  choose j hj using fun i=>(hT i).eventually_lt_const (by positivity : 0<(1:ℝ)/((i:ℝ)+1)) |>.exists
  exact ⟨j,fun i=>(hj i).le⟩

theorem projectorVariable_pair_approx_receiver {ι:Type*} (I:ℕ→Finset ι) (σ:ℕ→ℝ) (hσ:∀i,0<σ i)
    (a z:ℕ→ι→ℝ) (h:Tendsto (fun i=>(∑k∈I i,(z i k)^2)/σ i) atTop (𝓝 0))
    (he:∀i,(∑k∈I i,(z i k-a i k)^2)/σ i≤1/((i:ℝ)+1)):
    Tendsto (fun i=>(∑k∈I i,(a i k)^2)/σ i) atTop (𝓝 0) := by
  have hU:Tendsto (fun i=>2*((∑k∈I i,(z i k)^2)/σ i)+2*(1/((i:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using (h.const_mul 2).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
  refine squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (hσ i).le) (fun i=>?_) hU
  calc
    _≤(∑k∈I i,(2*(z i k)^2+2*(z i k-a i k)^2))/σ i:=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _=>by nlinarith only [sq_nonneg (2*z i k-a i k)]) (hσ i).le
    _=2*((∑k∈I i,(z i k)^2)/σ i)+2*((∑k∈I i,(z i k-a i k)^2)/σ i):=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,add_div];ring
    _≤_:=add_le_add_right (mul_le_mul_of_nonneg_left (he i) (by norm_num : 0≤(2:ℝ))) _

end YauGap.Rotation
