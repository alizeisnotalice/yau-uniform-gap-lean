module

public import YauGap.Rotation.ProjectorVariableActualRegroupPair
public import YauGap.Rotation.ProjectorGoodPairing

@[expose] public noncomputable section
open Filter Function MeasureTheory Set
open scoped BigOperators InnerProductSpace Classical

namespace YauGap.Rotation
variable {X W ι β:Type*} [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Regroup the four actual projector errors after localizing each radius
into spatial pieces. This is the direct alternative to constructing
one globally smoothed field and another cover. -/
theorem projectorVariable_regroup_four_budget (n:ℕ) {μ:Measure X}[IsFiniteMeasure μ]
    (I:Finset ι) (J G:ι→Finset β) (L:ι→β→Set X)
    (Y:ι→X→W) (F Z:ι→β→X→W) (V:X→W) (P:X→ℝ) (m:ι→β→ℝ)
    (r:ι→ℝ) (supSq:ι→β→ℝ) {η σ C E Err Ret BadEnergy Mean:ℝ}
    (hη:0≤η) (hσ:0≤σ) (hC:0≤C) (hr:∀i∈I,0<r i)
    (hErr:0≤Err) (hRet:0≤Ret)
    (hP:Measurable P) (hPbound:∀q,|P q|≤1) (hV:MemLp V 2 μ)
    (hYG:∀i∈I,G i⊆J i)
    (hF:∀i∈I,∀j∈J i,MemLp (F i j) 2 μ)
    (hZ:∀i∈I,∀j∈J i,MemLp (Z i j) 2 μ)
    (hm:∀i∈I,∀j∈G i,|m i j|≤1)
    (hL:∀i∈I,∀j∈J i,MeasurableSet (L i j))
    (hSupportF:∀i∈I,∀j∈J i,∀ᵐ q∂μ,q∉L i j→F i j q=0)
    (hSupportZ:∀i∈I,∀j∈J i,∀ᵐ q∂μ,q∉L i j→Z i j q=0)
    (hSum:∀i∈I,∀ᵐ q∂μ,Y i q=∑j∈J i,F i j q)
    (hError:∀i∈I,(∑j∈J i,∫q in L i j,‖Z i j q-F i j q‖^2∂μ)≤Err)
    (hTrace:∀i∈I,(∑j∈J i,∫q in L i j,‖Z i j q‖^2∂μ)≤Ret)
    (hE:(∑i∈I,∑j∈J i,∫q in L i j,‖V q‖^2∂μ)≤E)
    (hBadEnergy:(∑i∈I,∑j∈J i\G i,∫q in L i j,‖V q‖^2∂μ)≤BadEnergy)
    (hVariance:∀i∈I,∀j∈G i,(∫q in L i j,‖P q-m i j‖^2∂μ)≤η*(σ/r i)*r i^n)
    (hSup:∀i∈I,∀j∈G i,0≤supSq i j)
    (hSupBound:∀i∈I,∀j∈G i,∀q∈L i j,‖Z i j q‖^2≤supSq i j)
    (hSupSum:∀i∈I,r i^(n+1)*∑j∈G i,supSq i j≤C*r i^2)
    (hMean:(∑i∈I,(∑j∈G i,m i j*(∫q,⟪V q,Z i j q⟫_ℝ∂μ))^2)≤Mean):
    ∑i∈I,(∫q,P q*⟪V q,Y i q⟫_ℝ∂μ)^2≤4*(Err*E+E*(C*η*σ)+Ret*BadEnergy+Mean) := by
  let A i:=∑j∈J i,∫q,P q*⟪V q,F i j q-Z i j q⟫_ℝ∂μ
  let B i:=∑j∈G i,∫q,(P q-m i j)*⟪V q,Z i j q⟫_ℝ∂μ
  let D i:=∑j∈J i\G i,∫q,P q*⟪V q,Z i j q⟫_ℝ∂μ
  let H i:=∑j∈G i,m i j*(∫q,⟪V q,Z i j q⟫_ℝ∂μ)
  have hPmem:MemLp P 2 μ:=by
    apply (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).2
    have h1:Integrable (fun _ :X=>(1:ℝ)) μ:=integrable_const 1
    apply h1.mono' (hP.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with q
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hPbound q) 2
  have hInt i (hi:i∈I) j (hj:j∈J i):Integrable (fun q=>P q*⟪V q,Z i j q⟫_ℝ) μ:=
    projector_bounded_pairing_integrable hV (hZ i hi j hj) hP.aestronglyMeasurable (Eventually.of_forall hPbound)
  have hFint i (hi:i∈I) j (hj:j∈J i):Integrable (fun q=>P q*⟪V q,F i j q⟫_ℝ) μ:=
    projector_bounded_pairing_integrable hV (hF i hi j hj) hP.aestronglyMeasurable (Eventually.of_forall hPbound)
  have hInner i (hi:i∈I) j (hj:j∈J i):Integrable (fun q=>⟪V q,Z i j q⟫_ℝ) μ:=by
    simpa only [one_mul] using projector_bounded_pairing_integrable (b:=fun _ :X=>(1:ℝ)) hV (hZ i hi j hj)
      aestronglyMeasurable_const (Eventually.of_forall fun _=>abs_one.le)
  have hAint i (hi:i∈I) j (hj:j∈J i):
      ∫q,P q*⟪V q,F i j q-Z i j q⟫_ℝ∂μ=(∫q,P q*⟪V q,F i j q⟫_ℝ∂μ)-(∫q,P q*⟪V q,Z i j q⟫_ℝ∂μ):=by
    simp_rw [inner_sub_right,mul_sub]
    exact integral_sub (hFint i hi j hj) (hInt i hi j hj)
  have hBint i (hi:i∈I) j (hj:j∈G i):
      ∫q,(P q-m i j)*⟪V q,Z i j q⟫_ℝ∂μ=(∫q,P q*⟪V q,Z i j q⟫_ℝ∂μ)-m i j*(∫q,⟪V q,Z i j q⟫_ℝ∂μ):=by
    simp_rw [sub_mul]
    rw [integral_sub (hInt i hi j (hYG i hi hj)) ((hInner i hi j (hYG i hi hj)).const_mul _),integral_const_mul]
  have hq i (hi:i∈I):(∫q,P q*⟪V q,Y i q⟫_ℝ∂μ)=A i+B i+D i+H i:=by
    have he:(∫q,P q*⟪V q,Y i q⟫_ℝ∂μ)=∑j∈J i,∫q,P q*⟪V q,F i j q⟫_ℝ∂μ:=by
      rw [←integral_finsetSum _ (hFint i hi)]
      apply integral_congr_ae
      filter_upwards [hSum i hi] with q h
      rw [h,inner_sum,Finset.mul_sum]
    rw [he]
    unfold A B D H
    rw [Finset.sum_congr rfl (hAint i hi),Finset.sum_sub_distrib,Finset.sum_congr rfl (hBint i hi),Finset.sum_sub_distrib]
    have hh:=Finset.sum_sdiff (f:=fun j=>∫q,P q*⟪V q,Z i j q⟫_ℝ∂μ) (hYG i hi)
    linarith
  have hA:∑i∈I,A i^2≤Err*E:=by
    refine (Finset.sum_le_sum (g:=fun i=>(∑j∈J i,∫q in L i j,‖V q‖^2∂μ)*Err) fun i hi=>?_).trans ?_
    · have hh:=projectorVariable_regroup_sq (J i) (L i) P V (fun j q=>F i j q-Z i j q) hP hPbound hV
        (fun j hj=>(hF i hi j hj).sub (hZ i hi j hj)) (hL i hi)
        (fun j hj=>by filter_upwards [hSupportF i hi j hj,hSupportZ i hi j hj] with q h₁ h₂ ho;rw [h₁ ho,h₂ ho,sub_self])
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j hj=>setIntegral_nonneg (hL i hi j hj) fun _ _=>sq_nonneg _))
      have hErrEq: (∑j∈J i,∫q in L i j,‖F i j q-Z i j q‖^2∂μ)=(∑j∈J i,∫q in L i j,‖Z i j q-F i j q‖^2∂μ):=by simp_rw [norm_sub_rev]
      exact (hErrEq.le.trans (hError i hi))
    rw [←Finset.sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hE hErr
  have hD:∑i∈I,D i^2≤Ret*BadEnergy:=by
    refine (Finset.sum_le_sum (g:=fun i=>(∑j∈J i\G i,∫q in L i j,‖V q‖^2∂μ)*Ret) fun i hi=>?_).trans ?_
    · have hSub: J i\G i⊆J i:=Finset.sdiff_subset
      have hh:=projectorVariable_regroup_sq (J i\G i) (L i) P V (Z i) hP hPbound hV
        (fun j hj=>hZ i hi j (hSub hj)) (fun j hj=>hL i hi j (hSub hj)) (fun j hj=>hSupportZ i hi j (hSub hj))
      exact hh.trans (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hSub fun j hj _=>setIntegral_nonneg (hL i hi j hj) fun _ _=>sq_nonneg _).trans (hTrace i hi))
        (Finset.sum_nonneg fun j hj=>setIntegral_nonneg (hL i hi j (hSub hj)) fun _ _=>sq_nonneg _))
    rw [←Finset.sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hBadEnergy hRet
  have hBg:∑i∈I,B i^2≤E*(C*η*σ):=by
    have h:=projector_goodPatch_pairing_budget n I G (fun i j=>μ.restrict (L i j)) (fun _ _=>V) Z
      (fun i j q=>P q-m i j) r supSq hη hσ hC hr
      (fun _ _ _ _=>hV.mono_measure Measure.restrict_le_self)
      (fun _ _ _ _=>(hPmem.sub (memLp_const _)).mono_measure Measure.restrict_le_self)
      (fun i hi j hj=>((hZ i hi j (hYG i hi hj)).mono_measure Measure.restrict_le_self).aestronglyMeasurable)
      hSup (fun i hi j hj=>by
        filter_upwards [ae_restrict_mem (hL i hi j (hYG i hi hj))] with q hq
        exact hSupBound i hi j hj q hq)
      hVariance hSupSum (by
        refine (Finset.sum_le_sum fun i hi=>Finset.sum_le_sum_of_subset_of_nonneg (hYG i hi) ?_).trans hE
        intro j hj _
        exact setIntegral_nonneg (hL i hi j hj) fun _ _=>sq_nonneg _)
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    symm
    rw [←integral_indicator (hL i hi j (hYG i hi hj))]
    apply integral_congr_ae
    filter_upwards [hSupportZ i hi j (hYG i hi hj)] with q hq
    by_cases hh:q∈L i j
    · rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh,hq hh,inner_zero_right,mul_zero]
  have hSq i (hi:i∈I):(∫q,P q*⟪V q,Y i q⟫_ℝ∂μ)^2≤4*(A i^2+B i^2+D i^2+H i^2):=by
    rw [hq i hi]
    nlinarith only [sq_nonneg (A i-B i),sq_nonneg (A i-D i),sq_nonneg (A i-H i),sq_nonneg (B i-D i),sq_nonneg (B i-H i),sq_nonneg (D i-H i)]
  calc
    _≤∑i∈I,4*(A i^2+B i^2+D i^2+H i^2):=Finset.sum_le_sum hSq
    _=4*((∑i∈I,A i^2)+(∑i∈I,B i^2)+(∑i∈I,D i^2)+(∑i∈I,H i^2)):=by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hBg) hD) hMean) (by norm_num)

end YauGap.Rotation
