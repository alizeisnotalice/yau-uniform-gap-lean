module
public import YauGap.Rotation.ProjectedGradientRegularWeightedChargeSum
public import YauGap.Rotation.ProjectedGradientRegularWeightedCaseA
public import YauGap.Rotation.RootWedgeProjectedAverage

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Actual local charge cancellation using the summable angular
functional, which preserves compatibility with finite patch overlap. -/
theorem projectedRegular_weighted_charge_controls (μ τ:Measure X)[SFinite μ][SFinite τ]
    (n:ℕ){h κ B T m:ℝ}(hh:0<h)(hκ:0≤κ)(hB:0≤B)(hT:0≤T)(hm:0≤m)
    (hMass:τ univ≤ENNReal.ofReal m)
    (hArea:∀x s,0<s→s≤6*h→μ (ball x s)≤ENNReal.ofReal (κ*s^n))
    (A θ:X→X→ℝ≥0∞)(hAm:Measurable (Function.uncurry A))(hθ:Measurable (Function.uncurry θ))
    (hA:∀ᵐ y∂τ,∀ᵐ z∂μ,A y z≤ENNReal.ofReal B*(θ y z+ENNReal.ofReal (2*dist z y)))
    (hT₁:projectedRegular_weightedPair μ τ n θ (5*h)≤ENNReal.ofReal T)
    (hT₂:projectedRegular_normalPair μ τ n θ (h+5*h)≤ENNReal.ofReal T):
    let J:=2*B^2*(T+60*κ*h*m)
    ((∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated n (5*h) x y*A x y∂μ)^2∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^n)^2*κ*J*(5*h)))∧
    (projectedRegular_pairMass μ τ A (h+5*h)≤ENNReal.ofReal (J*(h+5*h)^(n+1))) :=by
  dsimp only
  let J:=2*B^2*(T+60*κ*h*m)
  have hJ:0≤J:=by dsimp[J];positivity
  have hW:=projectedRegular_weighted_charge_sum μ τ n (show 0<5*h by positivity) hκ hB
    (fun x s hs hsr=>hArea x s hs (by linarith)) A θ hθ hA
  have hW':projectedRegular_weightedPair μ τ n A (5*h)≤ENNReal.ofReal J:=by
    refine hW.trans ?_
    have hCoef:ENNReal.ofReal (12*κ*(5*h))*τ univ≤ENNReal.ofReal (60*κ*h*m):=by
      refine (mul_le_mul_right hMass _).trans_eq ?_
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1;ring
    refine (mul_le_mul_right (add_le_add hT₁ hCoef) _).trans_eq ?_
    rw [←ENNReal.ofReal_add hT (by positivity),←ENNReal.ofReal_mul (by positivity)]
  constructor
  · have hX:=projectedRegular_angular_center_weighted μ τ n (show 0<5*h by positivity) hκ
      (fun x s hs hsr=>hArea x s hs (by linarith)) A hAm
    refine hX.trans ((mul_le_mul_right hW' _).trans ?_)
    rw [mul_assoc,←ENNReal.ofReal_mul (by positivity),show ((2:ℝ)^n)^2*κ*(5*h)*J=((2:ℝ)^n)^2*κ*J*(5*h) by ring]
    exact mul_le_mul_left (by norm_num : (4:ℝ≥0∞)≤12) _
  · have hs:0<h+5*h:=by positivity
    have hN:=projectedRegular_normal_charge_exact μ τ n hs hκ hB
      (fun x=>hArea x (h+5*h) hs (by linarith)) A θ hθ hA
    have hCoef:ENNReal.ofReal (4*κ*(h+5*h))*τ univ≤ENNReal.ofReal (60*κ*h*m):=by
      refine (mul_le_mul_right hMass _).trans ?_
      rw [←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg (mul_nonneg hκ hh.le) hm])
    have hA':projectedRegular_normalPair μ τ n A (h+5*h)≤ENNReal.ofReal J:=by
      refine hN.trans ((mul_le_mul_right (add_le_add hT₂ hCoef) _).trans_eq ?_)
      rw [←ENNReal.ofReal_add hT (by positivity),←ENNReal.ofReal_mul (by positivity)]
    have hPair:=mul_le_mul_right hA' (ENNReal.ofReal ((h+5*h)^(n+1)))
    unfold projectedRegular_normalPair at hPair
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show (h+5*h)^(n+1)*(1/(h+5*h)^(n+1))=1 by field_simp [hs.ne'],
      ENNReal.ofReal_one,one_mul,←ENNReal.ofReal_mul (by positivity)] at hPair
    change projectedRegular_pairMass μ τ A (h+5*h)≤ENNReal.ofReal (J*(h+5*h)^(n+1))
    simpa only [mul_comm J] using hPair

end YauGap.Rotation
