module
public import YauGap.Rotation.AngularScaleGeometryShellSum

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge
set_option maxHeartbeats 4000000

/-- The exact positive scalar projection-error potential in the original
local angular estimate, on weighted surface area A μ. From the literal
sharp angular energy and true local area growth the actual L² bound
is C κ t sup_{s≤t} I_s(A). Both outer edge weight and every inner shell
are retained. This is the geometric input to the angular upper argument. -/
theorem angularScale_projection_bound (n:ℕ) (hn:2≤n) :
    ∃ δ C:ℝ,0<δ∧0<C∧∀ (a:RoundSphere n) (w:LocalAmbient n),‖w‖=1→⟪(a:LocalAmbient n),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:LocalAmbient n))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:LocalAmbient n))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (η:Measure (RoundSphere n))[IsFiniteMeasure η] (A:RoundSphere n→ℝ) (N:RoundSphere n→LocalAmbient n),
    Measurable A→Measurable N→(∀x,0≤A x∧A x≤1)→(∀x,‖N x‖=1)→
    (∀ᵐ y:RoundSphere n ∂η,⟪y.val,N y⟫_ℝ=0)→
    ∀ {t κ:ℝ},0<t→t<δ→0≤κ→(∀s,0<s→s≤t→MeasurableSet (shortRotationBall (LocalAmbient n) s))→
    (∀y s,0<s→s≤t→(angularScaleWeightedMeasure η A) (ball y s)≤ENNReal.ofReal (κ*s^n))→
    ∀ M:ℝ≥0∞,(∀s,0<s→s≤t→ENNReal.ofReal (angularScaleSharpIntegral μ ν w s η A N)≤M)→
    (∫⁻ y,(angularScaleProjectionPotential (angularScaleWeightedMeasure η A) N t y)^2∂angularScaleWeightedMeasure η A)≤
      ENNReal.ofReal (C*κ*t)*M := by
  obtain ⟨δ,c,hδ,hc,hLower⟩:=angularScale_edge_lower n hn
  let k:ℝ:=(1/4:ℝ)^((n:ℝ)*(n+1)/4)
  have hk:0<k:=Real.rpow_pos_of_pos (by norm_num) _
  let B:=c*(1+k⁻¹*(2:ℝ)^(n+1))
  have hB:0<B:=by dsimp [B]; positivity
  let C:=12*((2:ℝ)^n)^2*B
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro a w hw haw μ _ _ ν _ _ η _ A N hA hN hAb hNu hTan t κ ht htδ hκ hBall hRow M hM
  let ηA:=angularScaleWeightedMeasure η A
  let : IsFiniteMeasure ηA:=isFiniteMeasure_of_le _ (angularScaleWeightedMeasure_le η A (fun x=>(hAb x).2))
  have hcb:c≤B:=by dsimp [B];nlinarith [mul_nonneg hc.le (mul_nonneg (inv_nonneg.mpr hk.le) (pow_nonneg (by norm_num : (0:ℝ)≤2) (n+1)))]
  have hcb':k⁻¹*c*(2:ℝ)^(n+1)≤B:=by dsimp [B];nlinarith
  have hO: (∫⁻ y,∫⁻ x,ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
        angularScaleSineSq N y x∂ηA∂ηA)≤ENNReal.ofReal (B*t^(n+1))*M := by
    rw [←angularScale_edgePair_weighted η A N hA hN (fun x=>(hAb x).1) t]
    refine (hLower a w hw haw (μ:=μ) (ν:=ν) η A N hA hN hAb hNu hTan ht htδ (hBall t ht le_rfl)).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcb (by positivity))) (hM t ht le_rfl)
  have hI(s:ℝ)(hs:0<s)(hs2:2*s≤t):
      (∫⁻ y,∫⁻ x,({x:RoundSphere n|sphericalRotationDistance y x<s}).indicator
        (fun x=>angularScaleSineSq N y x) x∂ηA∂ηA)≤ENNReal.ofReal (B*s^(n+1))*M := by
    rw [←angularScale_geoPair_weighted η A N hA hN (fun x=>(hAb x).1) s]
    have hst:0<2*s:=by positivity
    have hE:=hLower a w hw haw (μ:=μ) (ν:=ν) η A N hA hN hAb hNu hTan hst (hs2.trans_lt htδ) (hBall _ hst hs2)
    calc
      _≤ENNReal.ofReal k⁻¹*angularScaleEdgePair η A N (2*s):=angularScale_geoPair_le_edge η A N hA hN hs
      _≤ENNReal.ofReal k⁻¹*(ENNReal.ofReal (c*(2*s)^(n+1))*M):=
        mul_le_mul_right (hE.trans (mul_le_mul_right (hM _ hst hs2) _)) _
      _=ENNReal.ofReal ((k⁻¹*c*(2:ℝ)^(n+1))*s^(n+1))*M:=by
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),mul_pow]
        congr 2 <;> ring
      _≤_:=mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcb' (by positivity))) _
  refine (angularScale_projection_shell_sum ηA N hN ht hκ hRow M B hB.le hO hI).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_ofNat 12,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤12)]
  congr 2
  dsimp [C]
  ring

end YauGap.Rotation
