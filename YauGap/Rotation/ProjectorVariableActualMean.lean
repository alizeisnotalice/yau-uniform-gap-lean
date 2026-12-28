module

public import YauGap.Rotation.ProjectorVariableActualVariance
public import YauGap.Rotation.ProjectorPairingSplit

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Genuine smooth mean-field bound from the partition and local overlap:
each retained entry is an actual bounded constant, not a differentiable normal. -/
theorem projectorVariable_meanField_bound {ι:Type*} (I G:Finset ι) (hGI:G⊆I)
    (χ:ι→V→ℝ) (hχ:∀j,ContDiff ℝ ∞ (χ j)) (S:ι→Set V) (m:ι→ℝ)
    {r D:ℝ} (hr:0<r) (hD:0≤D) (N:ℕ)
    (hSupp:∀j∈I,tsupport (χ j)⊆S j)
    (hOverlap:∀q∈unitSphere n,(I.filter fun j=>q∈S j).card≤N)
    (hRange:∀j∈I,∀q,0≤χ j q)
    (hPartition:∀q,∑ j∈I,χ j q≤1)
    (hM:∀j∈G,|m j|≤1)
    (hDer:∀j∈I,∀q∈unitSphere n,‖fderiv ℝ (χ j) q‖≤D/r) :
    ContDiff ℝ ∞ (projectorMeanField G χ m) ∧
      (∀q,|projectorMeanField G χ m q|≤1) ∧
      ∀q∈unitSphere n,‖roundGradient (projectorMeanField G χ m) q‖≤2*(N:ℝ)*D/r := by
  have hSm:ContDiff ℝ ∞ (projectorMeanField G χ m):=
    ContDiff.sum fun j _=>(hχ j).mul contDiff_const
  refine ⟨hSm,?_,?_⟩
  · intro q
    unfold projectorMeanField
    calc
      _≤∑ j∈G,|χ j q*m j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ j∈G,χ j q:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (hRange j (hGI hj) q)]
        exact mul_le_of_le_one_right (hRange j (hGI hj) q) (hM j hj)
      _≤∑ j∈I,χ j q:=Finset.sum_le_sum_of_subset_of_nonneg hGI fun j hj _=>hRange j hj q
      _≤_:=hPartition q
  · intro q hq
    have hq1:‖q‖=1:=hq
    let J:=G.filter fun j=>q∈S j
    have hF : fderiv ℝ (projectorMeanField G χ m) q=∑ j∈G,m j•fderiv ℝ (χ j) q := by
      unfold projectorMeanField
      rw [fderiv_fun_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        exact ((hχ j).differentiable (by simp) q).hasFDerivAt.mul_const (m j) |>.fderiv
      · intro j hj
        exact ((hχ j).mul contDiff_const).differentiable (by simp) q
    have hSum:‖fderiv ℝ (projectorMeanField G χ m) q‖≤(N:ℝ)*D/r:=by
      rw [hF]
      calc
        _≤∑ j∈G,‖m j•fderiv ℝ (χ j) q‖:=norm_sum_le _ _
        _=∑ j∈J,‖m j•fderiv ℝ (χ j) q‖:=by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hj hjJ
          have hOff:q∉tsupport (χ j):=fun h=>hjJ (Finset.mem_filter.mpr ⟨hj,hSupp j (hGI hj) h⟩)
          rw [fderiv_of_notMem_tsupport ℝ hOff,smul_zero,norm_zero]
        _≤∑ _j∈J,D/r:=by
          apply Finset.sum_le_sum
          intro j hj
          have hjG: j∈G:=(Finset.mem_filter.mp hj).1
          rw [norm_smul,Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hM j hjG)).trans (hDer j (hGI hjG) q hq)
        _=(J.card:ℝ)*(D/r):=by simp
        _≤(N:ℝ)*(D/r):=mul_le_mul_of_nonneg_right (by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hGI)).trans (hOverlap q hq))
          (div_nonneg hD hr.le)
        _=_:=by ring
    exact (projectorVariable_roundGradient_norm hq1).trans
      ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq (by ring))

end YauGap.Rotation
