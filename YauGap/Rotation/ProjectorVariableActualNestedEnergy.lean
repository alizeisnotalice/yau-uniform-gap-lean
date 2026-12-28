module

public import YauGap.Rotation.ProjectorVariableActualFlatCover

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped BigOperators Classical
open YauGap.Limit

namespace YauGap.Rotation
variable {X ι β:Type*}[MeasurableSpace X]

/-- The actual nested physical patch energies are summed with their two
overlap constants. Restricting to a true subunion preserves the bound. -/
theorem projectorVariable_nested_overlap_energy {μ:Measure X} (I:Finset ι) (J:ι→Finset β)
    (S:ι→Set X) (L:ι→β→Set X) {D:Set X} (hD:MeasurableSet D)
    (g:X→ℝ) (hInt:Integrable g μ) (hg:∀ᵐ q∂μ,0≤g q)
    (hS:∀i∈I,MeasurableSet (S i)) (hL:∀i∈I,∀j∈J i,MeasurableSet (L i j))
    (hSub:∀i∈I,∀j∈J i,L i j⊆S i∩D)
    (N N':ℕ) (hN:∀q,(I.filter fun i=>q∈S i).card≤N)
    (hN':∀i∈I,∀q,((J i).filter fun j=>q∈L i j).card≤N') :
    (∑i∈I,∑j∈J i,∫q in L i j,g q∂μ)≤(N:ℝ)*(N':ℝ)*(∫q in D,g q∂μ):=by
  have hInner i (hi:i∈I):
      (∑j∈J i,∫q in L i j,g q∂μ)≤(N':ℝ)*(∫q in S i∩D,g q∂μ):=by
    let ν:=μ.restrict (S i∩D)
    have hN'' :∀ᵐ q∂ν,∑j∈J i,(L i j).indicator (fun _=>(1:ℝ)) q≤(N':ℝ):=by
      filter_upwards [] with q
      simp only [indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hN' i hi q
    have h:=sum_setIntegral_le_of_ae_overlap (J i) ν (L i) g (N':ℝ) (hL i hi)
      hInt.integrableOn (ae_mono Measure.restrict_le_self hg) hN''
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Measure.restrict_restrict_of_subset (hSub i hi j hj)]
  have hOuter:(∑i∈I,∫q in S i∩D,g q∂μ)≤(N:ℝ)*(∫q in D,g q∂μ):=by
    let ν:=μ.restrict D
    have hN'' :∀ᵐ q∂ν,∑i∈I,(S i).indicator (fun _=>(1:ℝ)) q≤(N:ℝ):=by
      filter_upwards [] with q
      simp only [indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hN q
    have h:=sum_setIntegral_le_of_ae_overlap I ν S g (N:ℝ) hS hInt.integrableOn
      (ae_mono Measure.restrict_le_self hg) hN''
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Measure.restrict_restrict (hS i hi)]
  calc
    _≤∑i∈I,(N':ℝ)*(∫q in S i∩D,g q∂μ):=Finset.sum_le_sum hInner
    _≤(N':ℝ)*((N:ℝ)*(∫q in D,g q∂μ)):=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hOuter (by positivity)
    _=_:=by ring

end YauGap.Rotation
