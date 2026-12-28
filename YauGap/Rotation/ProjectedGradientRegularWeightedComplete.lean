module
public import YauGap.Rotation.ProjectedGradientRegularCompleteBudget

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- The genuine integrated six-term estimate, before substituting the
paper's radius/overlap and angular parameters. The hypotheses are the
literal pointwise regular/jump potential bound, the actual ball growth
and angle-pair masses. No norm estimate is assumed. -/
theorem projectedRegular_complete_ball_budget_custom (μ τ ν:Measure X) [SFinite μ][SFinite τ][SFinite ν]
    (d:ℕ) {h r κ κ₀ V T:ℝ} (hh:0<h) (hr:0<r) (hhr:h≤r)
    (hκ:0≤κ) (hκ₀:0≤κ₀) (hV:0≤V) (hT:0≤T)
    (hVol:∀x s,0<s→s≤r→ν (ball x s)≤ENNReal.ofReal (V*s^(d+1)))
    (hArea:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (hCenter:∀x s,0<s→s≤r→τ (ball x s)≤ENNReal.ofReal (κ₀*s^d))
    (g f:X→ℝ≥0∞) (e:ℝ≥0∞) (A:X→X→ℝ≥0∞)
    (hg:Measurable g) (hf:Measurable f) (hA:Measurable (Function.uncurry A))
    (hAngularCenter:(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d r x y*A x y ∂μ)^2∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r))
    (hAngularFar:projectedRegular_pairMass μ τ A (h+r)≤ENNReal.ofReal (T*(h+r)^(d+1)))
    (E:X→X→ℝ≥0∞) (C:ℝ≥0∞)
    (hE:∀ᵐ y∂τ,∀ᵐ x∂ν.restrict (ball y h),
      E y x≤C*(∑ i:Fin 6,projectedRegular_six μ ν d r g f e A i y x)) :
    projectedRegular_ballRaw τ ν h (fun y x=>E y x^2)≤
      8*C^2*(ENNReal.ofReal (V*h^(d+1))*(∫⁻ y,g y^2∂τ)+
        ENNReal.ofReal (V*h^(d+1))*(e^2*τ univ)+
        ENNReal.ofReal (V*h^(d+1))*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*V*κ₀*r)*(∫⁻ z,f z^2∂ν)))+
        ENNReal.ofReal (κ₀*h^d)*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*(V*r)*V*r)*(∫⁻ z,f z^2∂ν)))+
        ENNReal.ofReal (V*h^(d+1))*(12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r))+
        12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*ENNReal.ofReal (T*(h+r)^(d+1))) := by
  let F:=projectedRegular_six μ ν d r g f e A
  have hF:=projectedRegular_six_measurable μ ν d r g f e A hg hf hA
  have hPoint:∀ᵐ y∂τ,∀ᵐ x∂ν.restrict (ball y h),
      E y x^2≤(8*C^2)*(∑ i:Fin 6,(F i y x)^2) := by
    filter_upwards [hE] with y hy
    filter_upwards [hy] with x hx
    have hS:=pow_le_pow_left₀ (zero_le : 0≤E y x) hx 2
    rw [mul_pow] at hS
    refine hS.trans ?_
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
    change C^2*(F 0 y x+(F 1 y x+(F 2 y x+(F 3 y x+(F 4 y x+F 5 y x)))))^2 ≤
      8*C^2*((F 0 y x)^2+((F 1 y x)^2+((F 2 y x)^2+((F 3 y x)^2+((F 4 y x)^2+(F 5 y x)^2)))))
    calc
      _≤C^2*(8*((F 0 y x)^2+(F 1 y x)^2+(F 2 y x)^2+(F 3 y x)^2+(F 4 y x)^2+(F 5 y x)^2)):=by
        apply mul_le_mul_right
        simpa only [add_assoc] using projectedRegular_sq_six (F 0 y x) (F 1 y x) (F 2 y x) (F 3 y x) (F 4 y x) (F 5 y x)
      _=_:=by ring
  have h0 := projectedRegular_ballRaw_from_ae_sum τ ν h Finset.univ (fun i y x=>(F i y x)^2)
    (fun y x=>E y x^2) (8*C^2) (fun i=>(hF i).pow_const 2) hPoint
  refine h0.trans (mul_le_mul_right ?_ _)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
  have ht:=projectedRegular_ballRaw_center τ ν h (fun y=>g y^2) _ (hg.pow_const 2) (fun y=>hVol y h hh hhr)
  have he:=projectedRegular_ballRaw_center τ ν h (fun _=>e^2) _ measurable_const (fun y=>hVol y h hh hhr)
  rw [lintegral_const] at he
  have hbc:=projectedRegular_bulk_center_budget τ ν d hh hr hhr hκ₀ hV hVol hCenter f hf
  have hbv:=projectedRegular_bulk_volume_budget τ ν d hh hr hhr hκ₀ hV hVol hCenter f hf
  have hJMeas:Measurable (fun y=>(∫⁻ z,rootWedgeMetricTruncated d r y z*A y z∂μ)^2):=
    (((projectedRegular_truncated_measurable (X:=X) d r).mul hA).lintegral_prod_right').pow_const 2
  have hjc:projectedRegular_ballRaw τ ν h
      (fun y _=>(∫⁻ z,rootWedgeMetricTruncated d r y z*A y z∂μ)^2)≤
        ENNReal.ofReal (V*h^(d+1))*(12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r)):=
    (projectedRegular_ballRaw_center τ ν h _ _ hJMeas (fun y=>hVol y h hh hhr)).trans
      (mul_le_mul_right hAngularCenter _)
  have hjv:=projectedRegular_angular_volume_schur μ τ ν d hr hh hκ hV hArea hVol A hA
  have hjv' := hjv.trans (mul_le_mul_right hAngularFar _)
  -- Each component has the actual definition of the corresponding potential.
  change projectedRegular_ballRaw τ ν h (fun y _=>g y^2)+
    (projectedRegular_ballRaw τ ν h (fun _ _=>e^2)+
      (projectedRegular_ballRaw τ ν h (fun y _=>(∫⁻ z,rootWedgeMetricTruncated d r y z*f z∂ν)^2)+
      (projectedRegular_ballRaw τ ν h (fun _ x=>(∫⁻ z,rootWedgeMetricTruncated d r x z*f z∂ν)^2)+
      (projectedRegular_ballRaw τ ν h (fun y _=>(∫⁻ z,rootWedgeMetricTruncated d r y z*A y z∂μ)^2)+
      projectedRegular_ballRaw τ ν h (fun y x=>(∫⁻ z,rootWedgeMetricTruncated d r x z*A y z∂μ)^2)))))≤_
  simp only [add_assoc]
  exact add_le_add ht (add_le_add he (add_le_add hbc (add_le_add hbv (add_le_add hjc hjv'))))

end YauGap.Rotation
