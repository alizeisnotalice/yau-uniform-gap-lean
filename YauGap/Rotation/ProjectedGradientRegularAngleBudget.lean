module
public import YauGap.Rotation.ProjectedGradientRegularPatchScale

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- The physical scalar charge multiplying the exact angular defect. The
extra transport-frame error of order dist is retained and quantified.
This also gives the compensated small-density case with explicit dependence
on the true charge bound B and the true local source growth κ. -/
theorem projectedRegular_angle_charge_pair_budget (μ τ:Measure X)[SFinite μ][SFinite τ]
    (n:ℕ) {h κ B T m:ℝ} (hh:0<h) (hκ:0≤κ) (hB:0≤B) (hT:0≤T) (hm:0≤m)
    (hMass:τ univ≤ENNReal.ofReal m)
    (hArea:∀x s,0<s→s≤6*h→μ (ball x s)≤ENNReal.ofReal (κ*s^n))
    (A θ:X→X→ℝ≥0∞) (hθ:Measurable (Function.uncurry θ))
    (hA:∀ᵐ y∂τ,∀ᵐ z∂μ,A y z≤ENNReal.ofReal B*(θ y z+ENNReal.ofReal (2*dist z y)))
    (hAngle:∀s,0<s→s≤6*h→projectedRegular_pairMass μ τ θ s≤ENNReal.ofReal (T*s^(n+1))) :
    ∀s,0<s→s≤6*h→
      projectedRegular_pairMass μ τ A s≤ENNReal.ofReal ((2*B^2*(T+24*κ*h*m))*s^(n+1)) := by
  intro s hs hs6
  let C:=2*ENNReal.ofReal (B^2)
  let R:=ENNReal.ofReal (4*s^2)
  let q:=fun y=>∫⁻ z,(ball y s).indicator (fun z=>θ y z^2) z∂μ
  have hQ:Measurable q:=projectedRegular_pairMass_row_measurable μ θ hθ s
  have hPoint:∀ᵐ y∂τ,
      (∫⁻ z,(ball y s).indicator (fun z=>A y z^2) z∂μ)≤
        C*(q y+R*ENNReal.ofReal (κ*s^n)) := by
    filter_upwards[hA] with y hy
    have hθy:Measurable (θ y):=hθ.comp (measurable_const.prodMk measurable_id)
    have hInt: (∫⁻ z,(ball y s).indicator (fun z=>A y z^2) z∂μ)≤
        ∫⁻ z,C*((ball y s).indicator (fun z=>θ y z^2) z+(ball y s).indicator (fun _=>R) z)∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hy] with z hz
      by_cases hzB:z∈ball y s
      · rw [indicator_of_mem hzB,indicator_of_mem hzB,indicator_of_mem hzB]
        have hDist:ENNReal.ofReal (2*dist z y)^2≤R:=by
          rw [←ENNReal.ofReal_pow (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [mem_ball.mp hzB,dist_nonneg (x:=z) (y:=y)])
        have hSq:=pow_le_pow_left₀ (zero_le:0≤A y z) hz 2
        rw [mul_pow,←ENNReal.ofReal_pow hB] at hSq
        calc
          _≤ENNReal.ofReal (B^2)*(θ y z+ENNReal.ofReal (2*dist z y))^2:=hSq
          _≤ENNReal.ofReal (B^2)*(2*((θ y z)^2+(ENNReal.ofReal (2*dist z y))^2)):=by
            gcongr;exact projectedRegular_sq_add _ _
          _≤ENNReal.ofReal (B^2)*(2*(θ y z^2+R)):=by
            exact mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl hDist) _) _
          _=C*(θ y z^2+R):=by dsimp [C];ring
      · simp [indicator_of_notMem hzB]
    refine hInt.trans ?_
    have hsum:Measurable (fun z=>(ball y s).indicator (fun z=>θ y z^2) z+(ball y s).indicator (fun _=>R) z):=
      ((hθy.pow_const 2).indicator measurableSet_ball).add (measurable_const.indicator measurableSet_ball)
    rw [lintegral_const_mul _ hsum,
      lintegral_add_left ((hθy.pow_const 2).indicator measurableSet_ball),
      lintegral_indicator_const measurableSet_ball]
    exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (hArea y s hs hs6) _)) _
  have hME:Measurable (fun y=>q y+R*ENNReal.ofReal (κ*s^n)):=hQ.add measurable_const
  calc
    _≤∫⁻ y,C*(q y+R*ENNReal.ofReal (κ*s^n))∂τ:=lintegral_mono_ae hPoint
    _=C*(projectedRegular_pairMass μ τ θ s+(R*ENNReal.ofReal (κ*s^n))*τ univ):=by
      rw [lintegral_const_mul _ hME,lintegral_add_left hQ,lintegral_const]
      rfl
    _≤C*(ENNReal.ofReal (T*s^(n+1))+(R*ENNReal.ofReal (κ*s^n))*ENNReal.ofReal m):=by
      gcongr
      exact hAngle s hs hs6
    _=ENNReal.ofReal (2*B^2*(T*s^(n+1)+4*s^2*(κ*s^n)*m)):=by
      dsimp [R,C]
      rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      have he:4*s^2*(κ*s^n)*m≤(24*κ*h*m)*s^(n+1):=by
        rw [pow_succ]
        calc
          _=(4*κ*m*s^(n+1))*s:=by rw [pow_succ];ring
          _≤(4*κ*m*s^(n+1))*(6*h):=mul_le_mul_of_nonneg_left hs6 (by positivity)
          _=_:=by rw [pow_succ];ring
      calc
        _≤2*B^2*(T*s^(n+1)+(24*κ*h*m)*s^(n+1)):=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
        _=_:=by ring

end YauGap.Rotation
