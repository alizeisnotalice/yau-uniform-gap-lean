module
public import YauGap.Rotation.ProjectedGradientRegularAngularSchur

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Normalize each *actual* dyadic pair integral, without taking a
separate supremum on every patch: dyadic summation commutes with a finite
patch overlap budget. -/
def projectedRegular_normalPair (μ τ:Measure X)(d:ℕ)(A:X→X→ℝ≥0∞)(s:ℝ):ℝ≥0∞ :=
  ENNReal.ofReal (1/s^(d+1))*projectedRegular_pairMass μ τ A s

def projectedRegular_weightedPair (μ τ:Measure X)(d:ℕ)(A:X→X→ℝ≥0∞)(r:ℝ):ℝ≥0∞ :=
  (∑'j:ℕ,ENNReal.ofReal ((2/3:ℝ)^j)*
    projectedRegular_normalPair μ τ d A (rootWedgeDyadicRadius r j))

theorem projectedRegular_weighted_tsum_sq (τ:Measure X) (u:ℕ→X→ℝ≥0∞)(hm:∀j,Measurable (u j)):
    (∫⁻x,(∑'j,u j x)^2∂τ)≤4*(∑'j,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(∫⁻x,(u j x)^2∂τ)) :=by
  let B:=4*(∑'j,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(∫⁻x,(u j x)^2∂τ))
  have hFin (N:ℕ):(∫⁻ x,(∑ j∈Finset.range N,u j x)^2∂τ)≤B:=by
    calc
      _≤∫⁻ x,4*(∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2)∂τ:=
        lintegral_mono (fun x=>root_wedge_ennreal_weighted N (fun j=>u j x))
      _=4*(∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(∫⁻ x,(u j x)^2∂τ)):=by
        have hM (j:ℕ):Measurable (fun x=>(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2):=measurable_const.mul ((hm j).pow_const 2)
        have hS : Measurable (fun x=>∑ j∈Finset.range N,(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2) := Finset.measurable_sum _ (fun j _=>hM j)
        rw [lintegral_const_mul _ hS,lintegral_finsetSum _ (f:=fun j x=>(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(u j x)^2) (fun j _=>hM j)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        exact lintegral_const_mul _ ((hm j).pow_const 2)
      _≤B:=mul_le_mul_right (ENNReal.sum_le_tsum _) _
  let q (N:ℕ)(x:X):=(∑ j∈Finset.range N,u j x)^2
  have hQ(N:ℕ):Measurable (q N):=(Finset.measurable_sum _ (fun j _=>hm j)).pow_const 2
  have hLim(x:X):(∑' j,u j x)^2=liminf (fun N=>q N x) atTop:=
    ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp (ENNReal.tendsto_nat_tsum (fun j=>u j x))).liminf_eq.symm
  simp_rw [hLim]
  exact (lintegral_liminf_le hQ).trans (liminf_le_of_frequently_le' ((Eventually.of_forall hFin).frequently))

/-- The actual angular Riesz center estimate with a true weighted
dyadic-pair budget. Unlike the weaker uniform-patch supremum, the
right-hand side can be summed over arbitrarily many small patches. -/
theorem projectedRegular_angular_center_weighted (μ τ:Measure X) [SFinite μ][SFinite τ]
    (d:ℕ) {r κ:ℝ} (hr:0<r) (hκ:0≤κ)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (A:X→X→ℝ≥0∞)(hA:Measurable (Function.uncurry A)):
    (∫⁻x,(∫⁻y,rootWedgeMetricTruncated d r x y*A x y∂μ)^2∂τ)≤
      4*ENNReal.ofReal (((2:ℝ)^d)^2*κ*r)*projectedRegular_weightedPair μ τ d A r :=by
  let u(j:ℕ)(x:X):=∫⁻y,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y*A x y∂μ
  have hM(j:ℕ):Measurable (u j):=
    ((root_wedge_metric_annulus_measurable (X:=X) d _).mul hA).lintegral_prod_right'
  have hB(j:ℕ):(ENNReal.ofReal ((3/4:ℝ)^j))⁻¹*(∫⁻x,(u j x)^2∂τ)≤
      ENNReal.ofReal (((2:ℝ)^d)^2*κ*r)*(ENNReal.ofReal ((2/3:ℝ)^j)*
      projectedRegular_normalPair μ τ d A (rootWedgeDyadicRadius r j)):=by
    let s:=rootWedgeDyadicRadius r j
    have hs:0<s:=by unfold s rootWedgeDyadicRadius;positivity
    have hle:s≤r:=root_wedge_dyadicRadius_le hr.le _
    refine (mul_le_mul_right (projectedRegular_angular_annulus μ τ d hs hκ
      (fun x=>hRow x s hs hle) A hA) _).trans_eq ?_
    unfold projectedRegular_normalPair
    rw [←mul_assoc,←ENNReal.ofReal_inv_of_pos (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←mul_assoc,←ENNReal.ofReal_mul (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    congr 2
    change (((3/4:ℝ)^j)⁻¹*(((2:ℝ)^d)^2*κ/s^d))=
      (((2:ℝ)^d)^2*κ*r)*((2/3:ℝ)^j)*(1/s^(d+1))
    have hW:((3/4:ℝ)^j)⁻¹*(1/2:ℝ)^j=(2/3:ℝ)^j:=by
      rw [mul_comm (((3/4:ℝ)^j)⁻¹),←div_eq_mul_inv,←div_pow];norm_num
    have hsE:s=r*(1/2:ℝ)^j:=rfl
    have hW':(3/4:ℝ)^j*(2/3:ℝ)^j=(1/2:ℝ)^j:=by rw [←mul_pow];norm_num
    field_simp [hs.ne'] 
    rw [pow_succ, hsE]
    rw [←hW']
    ring
  have hEq(x:X):(∫⁻y,rootWedgeMetricTruncated d r x y*A x y∂μ)=∑'j,u j x:=by
    simp_rw [root_wedge_metric_truncated_tsum d hr,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>(((root_wedge_metric_annulus_measurable (X:=X) d _).comp
      (measurable_const.prodMk measurable_id)).mul (hA.comp (measurable_const.prodMk measurable_id))).aemeasurable)
  simp_rw [hEq]
  refine (projectedRegular_weighted_tsum_sq τ u hM).trans ?_
  unfold projectedRegular_weightedPair
  calc
    _≤4*(∑'j,ENNReal.ofReal (((2:ℝ)^d)^2*κ*r)*(ENNReal.ofReal ((2/3:ℝ)^j)*
      projectedRegular_normalPair μ τ d A (rootWedgeDyadicRadius r j))):=mul_le_mul_right (ENNReal.tsum_le_tsum hB) _
    _=_:=by rw [ENNReal.tsum_mul_left,←mul_assoc]

end YauGap.Rotation
