module

public import YauGap.Rotation.ProjectorVariableActualLiteral

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation

/-- The finite collection of scalar-coordinate dual estimates implies
the finite tensor-contraction estimate with the same physical scale.
The tensor coordinate count is fixed, unlike the number of active radii. -/
theorem projectorVariable_fixed_tensor_components {ι α:Type*} [Fintype α]
    (I:ℕ→Finset ι) (σ:ℕ→ℝ) (hσ:∀i,0<σ i) (A:ℕ→ι→α→ℝ)
    (h:∀j,Tendsto (fun i=>(∑k∈I i,A i k j^2)/σ i) atTop (𝓝 0)):
    Tendsto (fun i=>(∑k∈I i,(∑j:α,A i k j)^2)/σ i) atTop (𝓝 0) := by
  let F i:ℝ:=(Fintype.card α:ℝ)*∑j:α,(∑k∈I i,A i k j^2)/σ i
  have hF:Tendsto F atTop (𝓝 0):=by
    have hS:=tendsto_finsetSum (Finset.univ:Finset α) (fun j _=>h j)
    simpa only [F,Finset.sum_const,smul_zero,mul_zero] using hS.const_mul (Fintype.card α:ℝ)
  refine squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (hσ i).le) (fun i=>?_) hF
  calc
    _ ≤ (∑k∈I i,(Fintype.card α:ℝ)*∑j:α,A i k j^2)/σ i:=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _=>by
        simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=A i k)) (hσ i).le
    _=F i:=by
      dsimp [F]
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_div,mul_div_assoc]

/-- Tensor-valued contraction written in a genuine fixed finite
orthonormal-coordinate expansion of its scalar integrand. Integrability
is the usual component integrability, not a dual-small premise. -/
theorem projectorVariable_tensor_integral_components {ι α X:Type*} [Fintype α]
    [MeasurableSpace X] (I:ℕ→Finset ι) (σ:ℕ→ℝ) (hσ:∀i,0<σ i)
    (μ:ℕ→Measure X) (g:ℕ→ι→α→X→ℝ)
    (hg:∀i k,k∈I i→∀j,Integrable (g i k j) (μ i))
    (h:∀j,Tendsto (fun i=>(∑k∈I i,(∫q,g i k j q∂μ i)^2)/σ i) atTop (𝓝 0)):
    Tendsto (fun i=>(∑k∈I i,(∫q,∑j:α,g i k j q∂μ i)^2)/σ i) atTop (𝓝 0) := by
  apply (projectorVariable_fixed_tensor_components I σ hσ (fun i k j=>∫q,g i k j q∂μ i) h).congr
  intro i
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finsetSum _ (fun j _=>hg i k hk j)]

end YauGap.Rotation
