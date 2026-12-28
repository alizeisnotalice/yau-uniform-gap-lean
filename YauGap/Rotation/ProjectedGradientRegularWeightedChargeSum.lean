module
public import YauGap.Rotation.ProjectedGradientRegularWeightedCharge

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_weighted_charge_sum (μ τ:Measure X)[SFinite μ][SFinite τ]
    (n:ℕ){r κ B:ℝ}(hr:0<r)(hκ:0≤κ)(hB:0≤B)
    (hArea:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^n))
    (A θ:X→X→ℝ≥0∞)(hθ:Measurable (Function.uncurry θ))
    (hA:∀ᵐ y∂τ,∀ᵐ z∂μ,A y z≤ENNReal.ofReal B*(θ y z+ENNReal.ofReal (2*dist z y))):
    projectedRegular_weightedPair μ τ n A r≤ENNReal.ofReal (2*B^2)*
      (projectedRegular_weightedPair μ τ n θ r+ENNReal.ofReal (12*κ*r)*τ univ):=by
  let w(j:ℕ):ℝ≥0∞:=ENNReal.ofReal ((2/3:ℝ)^j)
  let E:=ENNReal.ofReal (2*B^2)
  let F(j:ℕ):ℝ≥0∞:=projectedRegular_normalPair μ τ n θ (rootWedgeDyadicRadius r j)
  let G:=ENNReal.ofReal (4*κ*r)*τ univ
  have hw:(∑'j,w j)≤3:=by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro I
    obtain ⟨N,hN⟩:=Finset.exists_nat_subset_range I
    refine (Finset.sum_le_sum_of_subset hN).trans ?_
    unfold w
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_ofNat 3]
    exact ENNReal.ofReal_le_ofReal (by
      convert root_wedge_geom_sum_le (2/3) (by norm_num) (by norm_num) N using 1 <;> norm_num)
  have hPoint(j:ℕ):w j*projectedRegular_normalPair μ τ n A (rootWedgeDyadicRadius r j)≤
      E*(w j*F j+w j*G):=by
    let s:=rootWedgeDyadicRadius r j
    have hs:0<s:=by unfold s rootWedgeDyadicRadius;positivity
    have hsr:s≤r:=root_wedge_dyadicRadius_le hr.le _
    have hP:=projectedRegular_normal_charge_exact μ τ n hs hκ hB (fun x=>hArea x s hs hsr) A θ hθ hA
    have hG:ENNReal.ofReal (4*κ*s)*τ univ≤G:=mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsr (by positivity))) _
    exact (mul_le_mul_right (hP.trans (mul_le_mul_right (add_le_add le_rfl hG) _)) _).trans_eq (by ring)
  unfold projectedRegular_weightedPair
  change (∑'j,w j*projectedRegular_normalPair μ τ n A (rootWedgeDyadicRadius r j))≤
    E*((∑'j,w j*F j)+ENNReal.ofReal (12*κ*r)*τ univ)
  calc
    _≤∑'j,E*(w j*F j+w j*G):=ENNReal.tsum_le_tsum hPoint
    _=E*((∑'j,w j*F j)+(∑'j,w j)*G):=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_right]
    _≤E*((∑'j,w j*F j)+3*G):=mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hw _)) _
    _=_:=by
      unfold G
      rw [←mul_assoc,←ENNReal.ofReal_ofNat 3,←ENNReal.ofReal_mul (by norm_num)]
      congr 4
      ring

end YauGap.Rotation
