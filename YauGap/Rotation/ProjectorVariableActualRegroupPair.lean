module

public import YauGap.Rotation.ProjectorRemovalBudget

@[expose] public noncomputable section
open Filter Function MeasureTheory Set
open scoped BigOperators InnerProductSpace Classical

namespace YauGap.Rotation
variable {X W ι:Type*} [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- True Cauchy--Schwarz after the spatial subpatch pairings have been
regrouped at their original single radius; no uncontrolled patch-count
factor is introduced. -/
theorem projectorVariable_regroup_sq {μ:Measure X} (I:Finset ι)
    (S:ι→Set X) (P:X→ℝ) (V:X→W) (Y:ι→X→W)
    (hP:Measurable P) (hP₁:∀x,|P x|≤1) (hV:MemLp V 2 μ)
    (hY:∀j∈I,MemLp (Y j) 2 μ)
    (hS:∀j∈I,MeasurableSet (S j))
    (hSupp:∀j∈I,∀ᵐ q∂μ,q∉S j → Y j q=0) :
    (∑ j∈I,∫ q,P q*⟪V q,Y j q⟫_ℝ∂μ)^2≤
      (∑ j∈I,∫ q in S j,‖V q‖^2∂μ)*(∑ j∈I,∫ q in S j,‖Y j q‖^2∂μ) := by
  let E j:=∫ q in S j,‖V q‖^2∂μ
  let A j:=∫ q in S j,‖Y j q‖^2∂μ
  let L j:=∫ q,P q*⟪V q,Y j q⟫_ℝ∂μ
  have hE j (hj:j∈I):0≤E j:=setIntegral_nonneg (hS j hj) fun _ _=>sq_nonneg _
  have hA j (hj:j∈I):0≤A j:=setIntegral_nonneg (hS j hj) fun _ _=>sq_nonneg _
  have hLocal j (hj:j∈I):|L j|≤Real.sqrt (E j)*Real.sqrt (A j):=by
    have hEq:L j=∫ q in S j,P q*⟪V q,Y j q⟫_ℝ∂μ:=by
      rw [←integral_indicator (hS j hj)]
      apply integral_congr_ae
      filter_upwards [hSupp j hj] with q hq
      by_cases h:q∈S j
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,hq h,inner_zero_right,mul_zero]
    have hh:=projector_bounded_pairing_sq (μ:=μ.restrict (S j)) (B:=1) (by norm_num)
      (hV.mono_measure Measure.restrict_le_self) ((hY j hj).mono_measure Measure.restrict_le_self)
      (Eventually.of_forall hP₁)
    rw [←hEq,one_pow,one_mul] at hh
    have hsq:|L j|^2≤(Real.sqrt (E j)*Real.sqrt (A j))^2:=by
      rw [sq_abs,mul_pow,Real.sq_sqrt (hE j hj),Real.sq_sqrt (hA j hj)]
      exact hh
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hBig:|∑ j∈I,L j|≤∑ j∈I,Real.sqrt (E j)*Real.sqrt (A j):=
    (by simpa only [Real.norm_eq_abs] using norm_sum_le I L : |∑ j∈I,L j|≤∑ j∈I,|L j|).trans
      (Finset.sum_le_sum hLocal)
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq I (fun j=>Real.sqrt (E j)) (fun j=>Real.sqrt (A j))
  have hc':(∑ j∈I,Real.sqrt (E j)*Real.sqrt (A j))^2≤(∑ j∈I,E j)*(∑ j∈I,A j):=by
    convert hc using 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
    · exact (Real.sq_sqrt (hE j hj)).symm
    · exact (Real.sq_sqrt (hA j hj)).symm
  change (∑ j∈I,L j)^2≤_
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hBig 2).trans hc'

end YauGap.Rotation
