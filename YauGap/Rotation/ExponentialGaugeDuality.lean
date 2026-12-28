module
public import YauGap.Rotation.ExponentialGaugeMeasure
public import YauGap.Rotation.ExponentialTensorAction

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

/-- Genuine compact-parameter integrability helper for bounded measurable
data, including arbitrary finite measures. -/
theorem integrable_continuous_comp_bounded {α Y H:Type*}[MeasurableSpace α]{m:Measure α}[IsFiniteMeasure m]
    [NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y][MeasurableSpace Y][BorelSpace Y]
    [NormedAddCommGroup H][NormedSpace ℝ H][CompleteSpace H]
    {T:α→Y}(hT:Measurable T){A:ℝ}(hb:∀a,‖T a‖≤A){f:Y→H}(hf:Continuous f):
    Integrable (fun a=>f (T a)) m:=by
  obtain ⟨B,hB⟩:=(isCompact_closedBall (0:Y) A).bddAbove_image (f:=fun z=>‖f z‖) hf.norm.continuousOn
  exact Integrable.of_bound (hf.stronglyMeasurable.comp_measurable hT).aestronglyMeasurable B
    (ae_of_all _ fun a=>hB (mem_image_of_mem _ (by simpa [mem_closedBall,dist_zero_right] using hb a)))

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "B" => V→L[ℝ]V

variable {E E':Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
  [NormedAddCommGroup E'][NormedSpace ℝ E'][FiniteDimensional ℝ E'][MeasurableSpace E'][BorelSpace E']

/-- True Fubini identity for a fixed source measure and arbitrary
continuous functions of the rotation label and both bounded measurable
field samples. This is the distributional rotation transport receiver. -/
theorem gauge_integral_duality {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{f:S→E}{g:S→E'}
    (hf:Measurable f)(hg:Measurable g){A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A)
    {K:B×(E×E')→ℝ}(hK:Continuous K):
    (∫ x:S,(∫ p:S×orthogonalStabilizer (a:V),
      K (stabilizerValue 0 (gaugeRotation a w p.1 x p.2),(f p.1,g x))∂m.prod ν)∂ρ)=
      ∫ y:S,(∫ U:G,K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))∂μ)∂m:=by
  let H:=orthogonalStabilizer (a:V)
  let P(p:(S×S)×H):G:=gaugeRotation a w p.1.2 p.1.1 p.2
  let T(p:(S×S)×H):B×(E×E'):=(stabilizerValue 0 (P p),(f p.1.2,g p.1.1))
  let L(p:(S×S)×H):ℝ:=K (T p)
  have hP:Measurable P:=(gaugeRotation_measurable a w).comp
    (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hT:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hP).prodMk
    ((hf.comp (measurable_snd.comp measurable_fst)).prodMk (hg.comp (measurable_fst.comp measurable_fst)))
  have hBds(p:(S×S)×H):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 (P p),(f p.1.2,g p.1.1))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one (P p).1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  have hI:Integrable L ((Measure.prod ρ m).prod ν):=integrable_continuous_comp_bounded hT hBds hK
  have hJ:Integrable (fun q:S×S=>∫ U,L (q,U)∂ν) (Measure.prod ρ m):=hI.integral_prod_left
  have hI1(x:S):Integrable (fun p:S×H=>L ((x,p.1),p.2)) (m.prod ν):=
    integrable_continuous_comp_bounded (hT.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (fun p=>hBds ((x,p.1),p.2)) hK
  have hI2(y:S):Integrable (fun p:S×H=>L ((p.1,y),p.2)) (Measure.prod ρ ν):=
    integrable_continuous_comp_bounded (hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
      (fun p=>hBds ((p.1,y),p.2)) hK
  calc
    _=∫ x:S,(∫ y:S,∫ U:H,L ((x,y),U)∂ν∂m)∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>integral_prod _ (hI1 x)
    _=∫ y:S,(∫ x:S,∫ U:H,L ((x,y),U)∂ν∂ρ)∂m:=integral_integral_swap hJ
    _=∫ y:S,(∫ p:S×H,L ((p.1,y),p.2)∂Measure.prod ρ ν)∂m:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>(integral_prod _ (hI2 y)).symm
    _=_:=by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      let F(U:G):ℝ:=K (stabilizerValue 0 U,(f y,g (rotationEvaluation y U)))
      have hF:Measurable F:=hK.measurable.comp ((isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
        (measurable_const.prodMk (hg.comp (measurable_rotationEvaluation y))))
      have he:=gaugeRotation_integral_source hw haw (μ:=μ) (ν:=ν) y hF
      change (∫ p,L ((p.1,y),p.2)∂Measure.prod ρ ν)=∫ U,F U∂μ
      rw [he]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change K (stabilizerValue 0 (gaugeRotation a w y p.1 p.2),(f y,g p.1))=
        K (stabilizerValue 0 (gaugeRotation a w y p.1 p.2),(f y,g (rotationEvaluation y (gaugeRotation a w y p.1 p.2))))
      rw [gaugeRotation_sends hw haw]

end YauGap.Rotation
