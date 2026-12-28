module
public import YauGap.Rotation.ExponentialAngularLimit
public import YauGap.Rotation.ExponentialAngularEnergyLower

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
set_option maxHeartbeats 4000000
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

def angularScaleSharpIntegral (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) (w:V) (t:ℝ) (η:Measure S) (A:S→ℝ) (N:S→V) : ℝ :=
  ∫ p:AngularPairDomain a,sharpShortHaarDensity (n:=n) μ t (gaugeRotation a w p.1.1 p.1.2 p.2)*
    angularPairCharge (a:=a) w A A N N p∂(η.prod η).prod ν

/-- Exact scalar Fubini crosswalk for the same fixed, genuine sharp
Haar gauge of the mixed Poisson identity. No alteration of the boundary
indicator or of the normal pair. -/
theorem angularScaleSharpFiber_eq (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) (w:V) (t:ℝ) (A:S→ℝ) (N:S→V) (y x:S) :
    (∫ U,sharpShortHaarDensity (n:=n) μ t (gaugeRotation a w y x U)*
        angularPairCharge (a:=a) w A A N N ((y,x),U)∂ν)=
      A y*A x*jointAngularReceiver μ ν w t y x (N x) (N y) := by
  let B:=shortRotationBall V t
  let Q:=fun U=>1-⟪N x,stabilizerValue (0:V) (gaugeRotation a w y x U) (N y)⟫_ℝ^2
  let C:=(A y*A x)*((μ B).toReal)⁻¹
  have he:(fun U=>sharpShortHaarDensity (n:=n) μ t (gaugeRotation a w y x U)*
        angularPairCharge (a:=a) w A A N N ((y,x),U))=
    (fun U=>C*B.indicator (fun R:G=>1-⟪N x,stabilizerValue (0:V) R (N y)⟫_ℝ^2)
      (gaugeRotation a w y x U)):=by
    funext U
    unfold sharpShortHaarDensity angularPairCharge
    by_cases h:gaugeRotation a w y x U∈B
    · rw [indicator_of_mem h,indicator_of_mem h]
      dsimp [C]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,mul_zero]
  rw [he,integral_const_mul,jointAngularReceiver]
  dsimp [C,B]
  ring

theorem angularScaleSharpTriple_integrable (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    Integrable (fun p:AngularPairDomain a=>sharpShortHaarDensity (n:=n) μ t
      (gaugeRotation a w p.1.1 p.1.2 p.2)*angularPairCharge (a:=a) w A A N N p) ((η.prod η).prod ν) := by
  have hAb' (x:S):‖A x‖≤1:=by rw [Real.norm_eq_abs,abs_of_nonneg (hAb x).1];exact (hAb x).2
  have hI:=angularPairCharge_integrable w η η ν hA hA hN hN (by norm_num : 0≤(1:ℝ)) hAb' hAb' hNu hNu
  have hD:Measurable (sharpShortHaarDensity (n:=n) μ t):=measurable_const.indicator hB
  have hBound(U:G):‖sharpShortHaarDensity (n:=n) μ t U‖≤((μ (shortRotationBall V t)).toReal)⁻¹:=by
    unfold sharpShortHaarDensity
    by_cases hu:U∈shortRotationBall V t
    · rw [indicator_of_mem hu,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    · rw [indicator_of_notMem hu,norm_zero]
      exact inv_nonneg.mpr ENNReal.toReal_nonneg
  have hDcomp:Measurable (fun p:AngularPairDomain a=>sharpShortHaarDensity (n:=n) μ t
      (gaugeRotation a w p.1.1 p.1.2 p.2)):=hD.comp (gaugeRotation_measurable a w)
  exact hI.bdd_mul hDcomp.aestronglyMeasurable (ae_of_all _ fun p=>hBound _)

theorem angularScaleSharpIntegral_pair (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    angularScaleSharpIntegral μ ν w t η A N=
      ∫ p:S×S,A p.1*A p.2*jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)∂η.prod η := by
  unfold angularScaleSharpIntegral
  rw [integral_prod _ (angularScaleSharpTriple_integrable μ ν w t hB η A N hA hN hAb hNu)]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>angularScaleSharpFiber_eq μ ν w t A N p.1 p.2)

theorem angularScale_measurable_comp_pair {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (J:(X×X)×(Y×Y)→ℝ) (hJ:Measurable J) (N:X→Y) (hN:Measurable N) :
    Measurable (fun p:X×X=>J (p,(N p.2,N p.1))) := by
  exact hJ.comp (measurable_id.prodMk ((hN.comp measurable_snd).prodMk (hN.comp measurable_fst)))

theorem angularScaleJoint_measurable (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsFiniteMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (N:S→V) (hN:Measurable N) :
    Measurable (fun p:S×S=>jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)) := by
  let J:=fun p:(S×S)×(V×V)=>jointAngularReceiver μ ν w t p.1.1 p.1.2 p.2.1 p.2.2
  have hJ:Measurable J:=jointAngularReceiver_measurable (μ:=μ) (ν:=ν) w hB
  exact angularScale_measurable_comp_pair J hJ N hN

theorem angularScaleSharpPair_integrable (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    Integrable (fun p:S×S=>A p.1*A p.2*jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)) (η.prod η) := by
  have hR:Measurable (fun p:S×S=>jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)):=angularScaleJoint_measurable μ ν w t hB N hN
  apply Integrable.of_bound ((hA.comp measurable_fst).mul (hA.comp measurable_snd) |>.mul hR).aestronglyMeasurable
    (((μ (shortRotationBall V t)).toReal)⁻¹)
  apply ae_of_all
  intro p
  have hRng:=jointAngularReceiver_bounds (μ:=μ) (ν:=ν) w hB p.1 p.2 (hNu p.2) (hNu p.1)
  change ‖A p.1*A p.2*jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (hAb _).1 (hAb _).1) hRng.1)]
  refine (mul_le_of_le_one_left hRng.1 ?_).trans hRng.2
  exact (mul_le_mul (hAb p.1).2 (hAb p.2).2 (hAb p.2).1 zero_le_one).trans_eq (one_mul _)

/-- Nonnegative pair version of the *same* sharp mixed angular integral,
suitable for exact scale and shell estimates. -/
theorem angularScaleSharpIntegral_lintegral (μ:Measure G) {a:S}
    (ν:Measure (orthogonalStabilizer (a:V))) [IsProbabilityMeasure ν]
    (w:V) (t:ℝ) (hB:MeasurableSet (shortRotationBall V t)) (η:Measure S)[IsFiniteMeasure η]
    (A:S→ℝ) (N:S→V) (hA:Measurable A) (hN:Measurable N)
    (hAb:∀x,0≤A x∧A x≤1) (hNu:∀x,‖N x‖=1) :
    ENNReal.ofReal (angularScaleSharpIntegral μ ν w t η A N)=
      ∫⁻ y,∫⁻ x,ENNReal.ofReal (A y*A x*jointAngularReceiver μ ν w t y x (N x) (N y))∂η∂η := by
  rw [angularScaleSharpIntegral_pair μ ν w t hB η A N hA hN hAb hNu,
    ofReal_integral_eq_lintegral_ofReal (angularScaleSharpPair_integrable μ ν w t hB η A N hA hN hAb hNu)
      (ae_of_all _ (fun p=>mul_nonneg (mul_nonneg (hAb _).1 (hAb _).1)
        (jointAngularReceiver_bounds (μ:=μ) (ν:=ν) w hB p.1 p.2 (hNu p.2) (hNu p.1)).1))]
  have hR:Measurable (fun p:S×S=>jointAngularReceiver μ ν w t p.1 p.2 (N p.2) (N p.1)):=angularScaleJoint_measurable μ ν w t hB N hN
  exact lintegral_prod _ (((hA.comp measurable_fst).mul (hA.comp measurable_snd) |>.mul hR).ennreal_ofReal).aemeasurable

end YauGap.Rotation
