module
public import YauGap.Rotation.ExponentialAngularGauge
public import YauGap.Rotation.ExponentialHaarDisintegration

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
local notation "S" => sphere (0:F) 1
local notation "G" => orthogonalStabilizer (0:F)
local notation "ρ" => sphericalProbability F

theorem gaugeRotation_sends {a:S}{w:F}(hw:‖w‖=1)(haw:⟪(a:F),w⟫_ℝ=0)
    (y x:S)(U:orthogonalStabilizer (a:F)):
    rotationEvaluation y (gaugeRotation a w y x U)=x:=by
  let Ry:=sphericalRotationRepresentative a w y
  let Rx:=sphericalRotationRepresentative a w x
  have hRy:rotationEvaluation a Ry=y:=rotationEvaluation_sphericalRotationRepresentative a hw haw y
  have hyinv:rotationEvaluation y Ry⁻¹=a:=hRy ▸ rotationEvaluation_inv a Ry
  change rotationEvaluation y (Rx*stabilizerInclusion (a:F) U*Ry⁻¹)=x
  rw [rotationEvaluation_mul,hyinv,rotationEvaluation_mul]
  have he:rotationEvaluation a (stabilizerInclusion (a:F) U)=a:=Subtype.ext U.property
  rw [he]
  exact rotationEvaluation_sphericalRotationRepresentative a hw haw x

/-- Exact disintegration as a measure equality, so signed and Bochner
tests need not be reconstructed from positive integrals each time. -/
theorem sphericalRepresentative_map_haar (a:S) {w:F}(hw:‖w‖=1)(haw:⟪(a:F),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:F))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]:
    Measure.map (fun p:S×orthogonalStabilizer (a:F)=>
      sphericalRotationRepresentative a w p.1*stabilizerInclusion (a:F) p.2) (Measure.prod ρ ν)=μ:=by
  let R(p:S×orthogonalStabilizer (a:F)):G:=
    sphericalRotationRepresentative a w p.1*stabilizerInclusion (a:F) p.2
  have hR:Measurable R:=((measurable_sphericalRotationRepresentative a w).comp measurable_fst).mul
    ((measurable_stabilizerInclusion (a:F)).comp measurable_snd)
  ext s hs
  let f:G→ℝ≥0∞:=s.indicator 1
  have hf:Measurable f:=measurable_const.indicator hs
  have he:(∫⁻ U,f U∂μ)=∫⁻ p,f (R p)∂Measure.prod ρ ν:=by
    rw [lintegral_rotation_haar a hw haw (ν:=ν) hf]
    exact (lintegral_prod _ (hf.comp hR).aemeasurable).symm
  have hmap : (∫⁻ U,f U∂Measure.map R (Measure.prod ρ ν))=∫⁻ p,f (R p)∂Measure.prod ρ ν:=lintegral_map hf hR
  have H:=hmap.trans he.symm
  simpa only [f,lintegral_indicator_one hs] using H

theorem gaugeRotation_measurePreserving {a:S}{w:F}(hw:‖w‖=1)(haw:⟪(a:F),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:F))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (y:S):
    MeasurePreserving (fun p:S×orthogonalStabilizer (a:F)=>gaugeRotation a w y p.1 p.2) (Measure.prod ρ ν) μ:=by
  let R(p:S×orthogonalStabilizer (a:F)):G:=
    sphericalRotationRepresentative a w p.1*stabilizerInclusion (a:F) p.2
  have hR:Measurable R:=((measurable_sphericalRotationRepresentative a w).comp measurable_fst).mul
    ((measurable_stabilizerInclusion (a:F)).comp measurable_snd)
  have hP:MeasurePreserving R (Measure.prod ρ ν) μ:=⟨hR,sphericalRepresentative_map_haar a hw haw⟩
  exact (measurePreserving_mul_right μ (sphericalRotationRepresentative a w y)⁻¹).comp hP

/-- Actual signed dual Haar integral for a fixed source and a variable
receiver under the same joint gauge. -/
theorem gaugeRotation_integral_source {a:S}{w:F}(hw:‖w‖=1)(haw:⟪(a:F),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:F))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (y:S){f:G→ℝ}(hf:Measurable f):
    (∫ U,f U∂μ)=∫ p:S×orthogonalStabilizer (a:F),f (gaugeRotation a w y p.1 p.2)∂Measure.prod ρ ν:=by
  have hP:=gaugeRotation_measurePreserving hw haw (μ:=μ) (ν:=ν) y
  rw [←hP.map_eq]
  exact integral_map hP.measurable.aemeasurable hf.aestronglyMeasurable

end YauGap.Rotation
