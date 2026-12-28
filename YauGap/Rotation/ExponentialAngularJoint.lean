module
public import YauGap.Rotation.ExponentialAngularGauge

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation
set_option maxHeartbeats 1000000

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local notation "S" => sphere (0:F) 1
local notation "G" => orthogonalStabilizer (0:F)

/-- One globally measurable gauge for the actual angular density on *both*
spherical variables. The base-stabilizer law is fixed, so that all later
Bochner/Fubini operations are on fixed measure spaces. -/
def jointAngularReceiver (μ:Measure G) {a:S} (ν:Measure (orthogonalStabilizer (a:F)))
    (w:F) (t:ℝ) (y x:S) (u z:F):ℝ:=
  (∫ U,(shortRotationBall F t).indicator (fun R:G=>1-⟪u,stabilizerValue 0 R z⟫_ℝ^2)
    (gaugeRotation a w y x U)∂ν)/(μ (shortRotationBall F t)).toReal

theorem jointAngularReceiver_eq {μ:Measure G} {a:S} {w:F} (hw:‖w‖=1) (haw:⟪(a:F),w⟫_ℝ=0)
    {νa:Measure (orthogonalStabilizer (a:F))} [IsHaarMeasure νa] [IsProbabilityMeasure νa]
    (y x:S) {v:F} (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {νy:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure νy] [IsProbabilityMeasure νy]
    {t:ℝ} (hB:MeasurableSet (shortRotationBall F t)) (u z:F):
    jointAngularReceiver μ νa w t y x u z=sphericalAngularReceiver μ νy v t x u z:=by
  let f:G→ℝ:=(shortRotationBall F t).indicator (fun R=>1-⟪u,stabilizerValue 0 R z⟫_ℝ^2)
  have hcont:Continuous (fun R:G=>1-⟪u,stabilizerValue 0 R z⟫_ℝ^2):=
    continuous_const.sub ((continuous_const.inner ((isometry_stabilizerValue (0:F)).continuous.clm_apply
      continuous_const)).pow 2)
  have hf:Measurable f:=hcont.measurable.indicator hB
  change (∫ U,f (gaugeRotation a w y x U)∂νa)/_ = _
  rw [gaugeRotation_integral a hw haw y x hv hyv (νy:=νy) hf]
  unfold sphericalAngularReceiver
  congr 1
  have hFib:MeasurableSet (sphericalShortFiber y v t x):=
    hB.preimage (measurable_const.mul (measurable_stabilizerInclusion (y:F)))
  rw [←integral_indicator hFib]
  rfl

/-- True joint measurability of all arguments of the global density. -/
theorem jointAngularReceiver_measurable {μ:Measure G} {a:S}
    {ν:Measure (orthogonalStabilizer (a:F))} [IsFiniteMeasure ν]
    (w:F) {t:ℝ} (hB:MeasurableSet (shortRotationBall F t)):
    Measurable (fun p:(S×S)×(F×F)=>jointAngularReceiver μ ν w t p.1.1 p.1.2 p.2.1 p.2.2):=by
  let P:=((S×S)×(F×F))×orthogonalStabilizer (a:F)
  let R(p:P):G:=gaugeRotation a w p.1.1.1 p.1.1.2 p.2
  have hR:Measurable R:=(gaugeRotation_measurable a w).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hU:Measurable (fun p:P=>stabilizerValue 0 (R p) p.1.2.2):=
    (show Continuous (fun p:(F→L[ℝ]F)×F=>p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      (((isometry_stabilizerValue (0:F)).continuous.measurable.comp hR).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hF:Measurable (fun p:P=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2):=
    measurable_const.sub (((show Continuous (fun p:F×F=>⟪p.1,p.2⟫_ℝ) from
      continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hU)).pow_const 2)
  have hM:Measurable (fun p:P=>(R⁻¹' shortRotationBall F t).indicator
      (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) p):=
    hF.indicator (hB.preimage hR)
  have H:Measurable (fun p:(S×S)×(F×F)=>∫ U,
      (R⁻¹' shortRotationBall F t).indicator
        (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) (p,U)∂ν):=
    hM.stronglyMeasurable.integral_prod_right'.measurable
  exact H.div_const _

/-- Upper and lower elementary absolute budgets for the actual joint kernel. -/
theorem jointAngularReceiver_bounds {μ:Measure G} {a:S}
    {ν:Measure (orthogonalStabilizer (a:F))} [IsProbabilityMeasure ν] (w:F) {t:ℝ}
    (hB:MeasurableSet (shortRotationBall F t)) (y x:S) {u z:F} (hu:‖u‖=1) (hz:‖z‖=1):
    0≤jointAngularReceiver μ ν w t y x u z ∧
      jointAngularReceiver μ ν w t y x u z≤((μ (shortRotationBall F t)).toReal)⁻¹:=by
  let f(U:orthogonalStabilizer (a:F)):ℝ:=(shortRotationBall F t).indicator
    (fun R:G=>1-⟪u,stabilizerValue 0 R z⟫_ℝ^2) (gaugeRotation a w y x U)
  have hF(U:orthogonalStabilizer (a:F)):0≤f U∧f U≤1:=by
    let R:=gaugeRotation a w y x U
    by_cases h:R∈shortRotationBall F t
    · dsimp [f]
      change 0≤(shortRotationBall F t).indicator _ R ∧ (shortRotationBall F t).indicator _ R≤1
      rw [indicator_of_mem h]
      have hN:‖stabilizerValue 0 R z‖=1:=(ContinuousLinearMap.norm_map_of_mem_unitary R.1.property z).trans hz
      have H:=abs_real_inner_le_norm u (stabilizerValue 0 R z)
      rw [hu,hN,one_mul] at H
      constructor <;> nlinarith [abs_nonneg ⟪u,stabilizerValue 0 R z⟫_ℝ,
        sq_abs ⟪u,stabilizerValue 0 R z⟫_ℝ]
    · have he:f U=0:=indicator_of_notMem h _
      simp [he]
  have hR : Measurable (gaugeRotation a w y x) := by
    have hP : Measurable (fun U : orthogonalStabilizer (a:F) => ((y,x),U)) :=
      measurable_const.prodMk measurable_id
    exact (gaugeRotation_measurable a w).comp hP
  have hm:Measurable f:=
    (((continuous_const.sub ((continuous_const.inner ((isometry_stabilizerValue (0:F)).continuous.clm_apply
      continuous_const)).pow 2)):Continuous (fun R:G=>1-⟪u,stabilizerValue 0 R z⟫_ℝ^2)).measurable.indicator hB).comp
        hR
  have hi:Integrable f ν:=Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun U=>by rw [Real.norm_of_nonneg (hF U).1];exact (hF U).2)
  have hIle:(∫ U,f U∂ν)≤1:=by
    have h:=integral_mono hi (integrable_const (1:ℝ)) (fun U=>(hF U).2)
    simpa using h
  change 0≤(∫ U,f U∂ν)/_ ∧ (∫ U,f U∂ν)/_≤_
  refine ⟨div_nonneg (integral_nonneg fun U=>(hF U).1) ENNReal.toReal_nonneg,?_⟩
  rw [←one_div]
  exact div_le_div_of_nonneg_right hIle ENNReal.toReal_nonneg

end YauGap.Rotation
