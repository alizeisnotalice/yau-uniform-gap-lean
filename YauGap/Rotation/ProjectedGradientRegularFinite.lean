module
public import YauGap.Rotation.ProjectedGradientRegularCaseAHessian
public import YauGap.Rotation.ProjectedGradientRegularAngleBudget

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

/-- Actual finite aggregation of regular projected gradient budgets with
the original σ cancellation. The only remaining input is the weighted
angular sum itself. Charge-bound/area-growth cancellation retains the
actual B_i,κ_i, including small-density compensation. -/
theorem projectedRegular_finite_budget {ι:Type*} (I:Finset ι)
    (E G H:ι→ℝ≥0∞) (h κ κ₀ B T m e:ι→ℝ)
    {σ C A H₀ G₀ J₀ m₀ e₀ Z:ℝ}
    (hσ:0<σ) (hC:0≤C) (hA:0≤A) (hH₀:0≤H₀) (hG₀:0≤G₀) (hJ₀:0≤J₀)
    (hm₀:0≤m₀) (he₀:0≤e₀) (hZ:0≤Z)
    (hNonneg:∀i∈I,0≤h i∧0≤κ i∧0≤κ₀ i∧0≤B i∧0≤T i∧0≤m i∧0≤e i)
    (hBulkCoef:∀i∈I,κ₀ i*h i≤A*σ)
    (hChargeCoef:∀i∈I,B i*κ i*h i≤Z)
    (hErr:∀i∈I,e i≤e₀)
    (hTrace:∑ i∈I,G i≤ENNReal.ofReal G₀)
    (hBulk:∑ i∈I,H i≤ENNReal.ofReal (H₀/σ))
    (hMass:∑ i∈I,m i≤m₀)
    (hAngular:∑ i∈I,ENNReal.ofReal (B i^2*κ i*h i*T i)≤ENNReal.ofReal J₀)
    (hPoint:∀i∈I,E i≤ENNReal.ofReal C*(G i+ENNReal.ofReal ((e i)^2*m i)+
      ENNReal.ofReal (κ₀ i*h i)*H i+ENNReal.ofReal (κ i*h i*(2*B i^2*(T i+24*κ i*h i*m i))))) :
    (∑ i∈I,E i)≤ENNReal.ofReal (C*(G₀+e₀^2*m₀+A*H₀+2*J₀+48*Z^2*m₀)) := by
  have hErrPt(i:ι)(hi:i∈I):ENNReal.ofReal ((e i)^2*m i)≤ENNReal.ofReal (e₀^2*m i):=by
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hNonneg i hi).2.2.2.2.2.2 (hErr i hi) 2)
      (hNonneg i hi).2.2.2.2.2.1)
  have hBulkPt(i:ι)(hi:i∈I):ENNReal.ofReal (κ₀ i*h i)*H i≤ENNReal.ofReal (A*σ)*H i:=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (hBulkCoef i hi)) _
  have hAngPt(i:ι)(hi:i∈I):
      ENNReal.ofReal (κ i*h i*(2*B i^2*(T i+24*κ i*h i*m i)))≤
        2*ENNReal.ofReal (B i^2*κ i*h i*T i)+ENNReal.ofReal (48*Z^2*m i):=by
    obtain ⟨hh,hk,hk₀,hb,ht,hm,he⟩:=hNonneg i hi
    have heq:κ i*h i*(2*B i^2*(T i+24*κ i*h i*m i))=
        2*(B i^2*κ i*h i*T i)+48*(B i*κ i*h i)^2*m i:=by ring
    rw [heq,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_ofNat]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by
      have hPow:=pow_le_pow_left₀ (show 0≤B i*κ i*h i by positivity) (hChargeCoef i hi) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) hm))
  have hErrSum:(∑ i∈I,ENNReal.ofReal (e₀^2*m i))≤ENNReal.ofReal (e₀^2*m₀):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi=>by
      obtain ⟨hh,hk,hk₀,hb,ht,hm,he⟩:=hNonneg i hi
      positivity),←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMass (by positivity))
  have hGeomSum:(∑ i∈I,ENNReal.ofReal (48*Z^2*m i))≤ENNReal.ofReal (48*Z^2*m₀):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi=>by
      obtain ⟨hh,hk,hk₀,hb,ht,hm,he⟩:=hNonneg i hi
      positivity),←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMass (by positivity))
  have hBulkSum:(∑ i∈I,ENNReal.ofReal (A*σ)*H i)≤ENNReal.ofReal (A*H₀):=by
    rw [←Finset.mul_sum]
    refine (mul_le_mul_right hBulk _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hσ.ne']
  have hAngSum:(∑ i∈I,2*ENNReal.ofReal (B i^2*κ i*h i*T i))≤ENNReal.ofReal (2*J₀):=by
    rw [←Finset.mul_sum,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hAngular _
  calc
    _≤∑ i∈I,ENNReal.ofReal C*(G i+ENNReal.ofReal (e₀^2*m i)+
      ENNReal.ofReal (A*σ)*H i+(2*ENNReal.ofReal (B i^2*κ i*h i*T i)+ENNReal.ofReal (48*Z^2*m i))):=by
      apply Finset.sum_le_sum
      intro i hi
      exact (hPoint i hi).trans (mul_le_mul_right (add_le_add (add_le_add (add_le_add le_rfl
        (hErrPt i hi)) (hBulkPt i hi)) (hAngPt i hi)) _)
    _=ENNReal.ofReal C*((∑ i∈I,G i)+(∑ i∈I,ENNReal.ofReal (e₀^2*m i))+
      (∑ i∈I,ENNReal.ofReal (A*σ)*H i)+
      (∑ i∈I,2*ENNReal.ofReal (B i^2*κ i*h i*T i))+
      (∑ i∈I,ENNReal.ofReal (48*Z^2*m i))):=by
      rw [←Finset.mul_sum]
      simp only [Finset.sum_add_distrib,add_assoc]
    _≤ENNReal.ofReal C*(ENNReal.ofReal G₀+ENNReal.ofReal (e₀^2*m₀)+
      ENNReal.ofReal (A*H₀)+ENNReal.ofReal (2*J₀)+ENNReal.ofReal (48*Z^2*m₀)):=by
      exact mul_le_mul_right (add_le_add (add_le_add (add_le_add (add_le_add hTrace hErrSum) hBulkSum) hAngSum) hGeomSum) _
    _=_:=by
      repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [←ENNReal.ofReal_mul hC]

end YauGap.Rotation
