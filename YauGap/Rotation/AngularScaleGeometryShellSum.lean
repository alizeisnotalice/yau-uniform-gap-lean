module
public import YauGap.Rotation.AngularScaleGeometryShell

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def angularScaleProjectionPotential (η:Measure S) (N:S→V) (t:ℝ) (y:S):ℝ≥0∞ :=
    ∫⁻ x,angularScaleGeoKernel n t y x*
      ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
      (angularScaleSineSq N y x)^(1/2:ℝ)∂η

/-- Exact outer-shell edge and inner-shell angular pair budgets produce
the full projected-normal error at fixed t. The pair input is the literal
edge pair at t, and the literal geodesic pair at each inner scale. -/
theorem angularScale_projection_shell_sum (η:Measure S)[SFinite η] (N:S→V) (hN:Measurable N)
    {t κ:ℝ} (ht:0<t) (hκ:0≤κ)
    (hRow:∀y s,0<s→s≤t→η (ball y s)≤ENNReal.ofReal (κ*s^n))
    (M:ℝ≥0∞) (B:ℝ) (hB:0≤B)
    (hOuter: (∫⁻ y,∫⁻ x,ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
        angularScaleSineSq N y x ∂η∂η)≤ENNReal.ofReal (B*t^(n+1))*M)
    (hInner:∀s,0<s→2*s≤t→
        (∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
          (fun x=>angularScaleSineSq N y x) x∂η∂η)≤ENNReal.ofReal (B*s^(n+1))*M):
    (∫⁻ y,(angularScaleProjectionPotential η N t y)^2∂η)≤
      12*(ENNReal.ofReal (((2:ℝ)^n)^2*κ*B*t)*M) := by
  let W:=fun (y x:S)=>ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))
  let Θ:=angularScaleSineSq N
  have hW:Measurable (Function.uncurry W):=angularScaleEdge_measurable n t
  have hΘ:Measurable (Function.uncurry Θ):=angularScaleSineSq_measurable N hN
  have hW1(y x:S):W y x≤1:=by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (edgeWeight_le_one n (div_nonneg (Real.arccos_nonneg _) ht.le))
  let u (j:ℕ)(y:S):=∫⁻ x,angularScaleGeoAnnulus n (rootWedgeDyadicRadius t j) y x*
    W y x*(Θ y x)^(1/2:ℝ)∂η
  have huM (j:ℕ):Measurable (u j):=
    (((angularScaleGeoAnnulus_measurable n _).mul hW).mul (ENNReal.continuous_rpow_const.measurable.comp hΘ)).lintegral_prod_right'
  have huB(j:ℕ):(∫⁻ y,(u j y)^2∂η)≤
      ENNReal.ofReal ((1/2:ℝ)^j)*(ENNReal.ofReal (((2:ℝ)^n)^2*κ*B*t)*M):=by
    let s:=rootWedgeDyadicRadius t j
    have hs:0<s:=by unfold s rootWedgeDyadicRadius;positivity
    have hst:s≤t:=root_wedge_dyadicRadius_le ht.le _
    have hG : ENNReal.ofReal (((2:ℝ)^n)^2*κ/s^n)*ENNReal.ofReal (B*s^(n+1))*M=
        ENNReal.ofReal ((1/2:ℝ)^j)*(ENNReal.ofReal (((2:ℝ)^n)^2*κ*B*t)*M) := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      rw [pow_succ]
      dsimp [s,rootWedgeDyadicRadius]
      field_simp [ht.ne'] <;> ring
    by_cases hj:j=0
    · subst j
      have he:s=t:=by simp [s,rootWedgeDyadicRadius]
      have hS:=angularScale_shell_weighted_sq η hs hκ (fun y=>hRow y s hs hst) W Θ hW hΘ hW1
      have hP:(∫⁻ y,∫⁻ x,({x:S|sphericalRotationDistance y x<s}).indicator
          (fun x=>W y x*Θ y x) x∂η∂η)≤ENNReal.ofReal (B*s^(n+1))*M:=by
        rw [he]
        refine le_trans ?_ hOuter
        apply lintegral_mono
        intro y
        apply lintegral_mono
        intro x
        by_cases hx:x∈{z:S|sphericalRotationDistance y z<t}
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx];exact zero_le
      exact (hS.trans (mul_le_mul_right hP _)).trans_eq (by rw [←mul_assoc];exact hG)
    · have hs2:2*s≤t:=by
        have hj':0<j:=Nat.pos_of_ne_zero hj
        obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj
        unfold s
        rw [root_wedge_dyadicRadius_succ]
        have h:=root_wedge_dyadicRadius_le ht.le k
        linarith
      let v:=fun y=>∫⁻ x,angularScaleGeoAnnulus n s y x*1*(Θ y x)^(1/2:ℝ)∂η
      have hUV(y:S):u j y≤v y:=by
        apply lintegral_mono
        intro x
        exact mul_le_mul_left (mul_le_mul_right (hW1 y x) _) _
      have hSq: (∫⁻ y,(u j y)^2∂η)≤∫⁻ y,(v y)^2∂η:=
        lintegral_mono (fun y=>pow_le_pow_left₀ zero_le (hUV y) 2)
      have hS:=angularScale_shell_weighted_sq η hs hκ (fun y=>hRow y s hs hst)
        (fun _ _=>1) Θ measurable_const hΘ (fun _ _=>le_rfl)
      simp only [mul_one,one_mul] at hS
      have heq:(∫⁻ y,(v y)^2∂η)=(∫⁻ y,(∫⁻ x,angularScaleGeoAnnulus n s y x*(Θ y x)^(1/2:ℝ)∂η)^2∂η):=by simp [v]
      rw [heq] at hSq
      exact (hSq.trans (hS.trans (mul_le_mul_right (hInner s hs hs2) _))).trans_eq (by rw [←mul_assoc];exact hG)
  have hEq(y:S):angularScaleProjectionPotential η N t y=∑' j,u j y:=by
    unfold angularScaleProjectionPotential angularScaleGeoKernel
    dsimp only [u,angularScaleGeoAnnulus,W,Θ]
    simp_rw [root_wedge_metric_truncated_tsum n ht,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>((((angularScaleGeoAnnulus_measurable n (rootWedgeDyadicRadius t j)).comp
      (measurable_const.prodMk measurable_id)).mul (hW.comp (measurable_const.prodMk measurable_id))).mul
      (ENNReal.continuous_rpow_const.measurable.comp (hΘ.comp (measurable_const.prodMk measurable_id)))).aemeasurable)
  simp_rw [hEq]
  exact root_wedge_ennreal_dyadic η u huM _ huB

end YauGap.Rotation
