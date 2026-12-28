module
public import YauGap.Rotation.AngularScaleGeometryFixedPoint
public import YauGap.Rotation.AngularScaleGeometryWeighted

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem angularScale_joint_pair_weighted (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    ENNReal.ofReal (angularScaleSharpIntegral μ ν w t η A N)=
      ∫⁻ y,∫⁻ x,ENNReal.ofReal (jointAngularReceiver μ ν w t y x (N x) (N y))
        ∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A := by
  let J(y x:S):=ENNReal.ofReal (jointAngularReceiver μ ν w t y x (N x) (N y))
  have hm:Measurable (uncurry J):=(angularScaleJoint_measurable μ ν w t hB N hN).ennreal_ofReal
  rw [angularScaleSharpIntegral_lintegral μ ν w t hB η A N hA hN hAb hNu]
  change _=(∫⁻ y,∫⁻ x,J y x∂angularScaleWeightedMeasure η A∂angularScaleWeightedMeasure η A)
  rw [angularScaleWeighted_pair η A hA (fun x=>(hAb x).1) J hm]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_mul (mul_nonneg (hAb y).1 (hAb x).1)

/-- Fixed-surface bound at every sufficiently small scale, with the
genuine Lipschitz constant of the actual smooth normal on its support.
This suffices for finiteness of the scale supremum. It is deliberately
not a sequence-uniform normal-Lipschitz estimate. -/
theorem angularScale_fixed_integral_bound (n:ℕ) (hn:2≤n) :
    ∃ δ C:ℝ,0<δ∧0<C∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {t:ℝ},0<t→t<δ→MeasurableSet (shortRotationBall (LocalAmbient n) t)→
    ∀ (η:Measure (RoundSphere n))[IsFiniteMeasure η] (A:RoundSphere n→ℝ) (N:RoundSphere n→LocalAmbient n)
      (hA:Measurable A) (hN:Measurable N) (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1)
      (Q:Set (RoundSphere n)) (L κ:ℝ),0≤L→0≤κ→
      (∀ᵐ y∂η,y∈Q)→(∀y∈Q,⟪y.val,N y⟫_ℝ=0)→
      (∀y∈Q,∀x∈Q,‖N x-N y‖≤L*dist y.val x.val)→
      (∀y,angularScaleWeightedMeasure η A (ball y t)≤ENNReal.ofReal (κ*t^n))→
      ENNReal.ofReal (angularScaleSharpIntegral μ ν w t η A N)≤
        ENNReal.ofReal (C*((L+2)^2+1)*κ*t)*angularScaleWeightedMeasure η A univ := by
  obtain ⟨δ,C,hδ,hC,hUpper⟩:=angularScale_joint_fixed_upper n hn
  refine ⟨δ,C,hδ,hC,?_⟩
  intro a w hw haw μ _ _ ν _ _ t ht htδ hBall η _ A N hA hN hAb hNu Q L κ hL hκ hQ hTan hLip hRow
  let ξ:=angularScaleWeightedMeasure η A
  have hξ:ξ≤η:=angularScaleWeightedMeasure_le η A (fun x=>(hAb x).2)
  have hQξ:∀ᵐ y∂ξ,y∈Q:=ae_mono hξ hQ
  let D:=ENNReal.ofReal (C*((L+2)^2+1)*t^2/t^(n+1))
  let E:=ENNReal.ofReal (C*((L+2)^2+1)*κ*t)
  rw [angularScale_joint_pair_weighted μ ν w t hBall η A N hA hN hAb hNu]
  change (∫⁻ y,∫⁻ x,ENNReal.ofReal (jointAngularReceiver μ ν w t y x (N x) (N y))∂ξ∂ξ)≤E*ξ univ
  have hPt:∀ᵐ y∂ξ,
      (∫⁻ x,ENNReal.ofReal (jointAngularReceiver μ ν w t y x (N x) (N y))∂ξ)≤E :=by
    filter_upwards [hQξ] with y hy
    calc
      _≤∫⁻ x,(ball y t).indicator (fun _=>D) x∂ξ:=by
        apply lintegral_mono_ae
        filter_upwards [hQξ] with x hx
        have hU:=hUpper a w hw haw (μ:=μ) (ν:=ν) ht htδ hBall y x (N x) (N y) L hL
          (hNu x) (hNu y) (hTan y hy) (hLip y hy x hx)
        by_cases hxB:x∈ball y t
        · rw [indicator_of_mem hxB]
          by_cases hl:sphericalRotationDistance y x<t
          · rw [if_pos hl] at hU
            exact ENNReal.ofReal_le_ofReal hU
          · rw [if_neg hl] at hU
            exact (ENNReal.ofReal_le_ofReal hU).trans (by simp)
        · rw [indicator_of_notMem hxB]
          have hl:¬sphericalRotationDistance y x<t:=by
            intro h
            exact hxB (mem_ball.mpr (by rw [dist_comm];exact (projectedRegular_chord_le_rotationDistance y x).trans_lt h))
          rw [if_neg hl] at hU
          simpa using ENNReal.ofReal_le_ofReal hU
      _=D*ξ (ball y t):=lintegral_indicator_const measurableSet_ball _
      _≤D*ENNReal.ofReal (κ*t^n):=mul_le_mul_right (hRow y) _
      _=E:=by
        dsimp [D,E]
        rw [←ENNReal.ofReal_mul (by positivity),pow_succ]
        congr 1
        field_simp [ht.ne'] <;> ring
  exact (lintegral_mono_ae hPt).trans_eq (lintegral_const _)

end YauGap.Rotation
