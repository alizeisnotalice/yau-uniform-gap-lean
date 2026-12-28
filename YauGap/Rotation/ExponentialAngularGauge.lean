module
public import YauGap.Rotation.ExponentialAngularReceiver
public import YauGap.Rotation.ExponentialHaarConjugacy
public import YauGap.Rotation.ExponentialTangentOrbit

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local notation "S" => sphere (0:F) 1
local notation "G" => orthogonalStabilizer (0:F)

theorem rotationEvaluation_mul (a:S) (U V:G):
    rotationEvaluation a (U*V)=rotationEvaluation (rotationEvaluation a V) U:=rfl

theorem rotationEvaluation_inv (a:S) (U:G):
    rotationEvaluation (rotationEvaluation a U) U⁻¹=a:=by
  rw [←rotationEvaluation_mul,inv_mul_cancel]
  rfl

/-- A single fixed stabilizer probability gauges every actual fiber. This
avoids implicitly treating the variable source stabilizers as independent. -/
def gaugeRotation (a:S) (w:F) (y x:S) (U:orthogonalStabilizer (a:F)):G:=
  sphericalRotationRepresentative a w x*stabilizerInclusion (a:F) U*
    (sphericalRotationRepresentative a w y)⁻¹

theorem gaugeRotation_measurable (a:S) (w:F):
    Measurable (fun p:(S×S)×orthogonalStabilizer (a:F)=>gaugeRotation a w p.1.1 p.1.2 p.2):=
  (((measurable_sphericalRotationRepresentative a w).comp (measurable_snd.comp measurable_fst)).mul
    ((measurable_stabilizerInclusion (a:F)).comp measurable_snd)).mul
    (((measurable_sphericalRotationRepresentative a w).comp (measurable_fst.comp measurable_fst)).inv)

/-- The conjugacy of the true stabilizer embeds into the ambient group by
ordinary group conjugation, with the same physical orientation. -/
theorem stabilizerInclusion_conjugacy (a y:S) (R:G) (h:rotationEvaluation a R=y)
    (U:orthogonalStabilizer (a:F)):
    stabilizerInclusion (y:F)
      (stabilizerConjugacy (Unitary.linearIsometryEquiv R.1)
        (show Unitary.linearIsometryEquiv R.1 (a:F)=(y:F) from congrArg Subtype.val h) U)=
      R*stabilizerInclusion (a:F) U*R⁻¹:=by
  apply (isometry_stabilizerValue (0:F)).injective
  ext z
  change (Unitary.linearIsometryEquiv R.1).conjStarAlgEquiv (stabilizerValue (a:F) U) z=
    (R.1:F→L[ℝ]F) ((U.1:F→L[ℝ]F) ((((R⁻¹).1):F→L[ℝ]F) z))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rfl

/-- Every gauge cross-fiber integral equals its central short-rotation
integral by an actual Haar-preserving affine change of stabilizer. -/
theorem gaugeRotation_integral (a:S) {w:F} (hw:‖w‖=1) (haw:⟪(a:F),w⟫_ℝ=0)
    (y x:S) {v:F} (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {νa:Measure (orthogonalStabilizer (a:F))} [IsHaarMeasure νa] [IsProbabilityMeasure νa]
    {νy:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure νy] [IsProbabilityMeasure νy]
    {f:G→ℝ} (hf:Measurable f):
    (∫ U,f (gaugeRotation a w y x U)∂νa)=
      ∫ U,f (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U)∂νy:=by
  let Ry:=sphericalRotationRepresentative a w y
  let Rx:=sphericalRotationRepresentative a w x
  let C:=sphericalRotationRepresentative y v x
  let Qg:G:=Ry⁻¹*C⁻¹*Rx
  have hRy:rotationEvaluation a Ry=y:=rotationEvaluation_sphericalRotationRepresentative a hw haw y
  have hRx:rotationEvaluation a Rx=x:=rotationEvaluation_sphericalRotationRepresentative a hw haw x
  have hC:rotationEvaluation y C=x:=rotationEvaluation_sphericalRotationRepresentative y hv hyv x
  have hQ:rotationEvaluation a Qg=a:=by
    dsimp only [Qg]
    rw [rotationEvaluation_mul,hRx,rotationEvaluation_mul,←hC,rotationEvaluation_inv,
      ←hRy,rotationEvaluation_inv]
  let Q:orthogonalStabilizer (a:F):=⟨Qg.1,congrArg Subtype.val hQ⟩
  have hQincl:stabilizerInclusion (a:F) Q=Qg:=Subtype.ext rfl
  let e:=Unitary.linearIsometryEquiv Ry.1
  have he:e (a:F)=(y:F):=congrArg Subtype.val hRy
  let J:=stabilizerConjugacy e he
  have hJ:=stabilizerConjugacy_measurePreserving e he (μ:=νa) (ν:=νy)
  have hP:=hJ.comp (measurePreserving_mul_left νa Q)
  let g(U:orthogonalStabilizer (y:F)):ℝ:=f (C*stabilizerInclusion (y:F) U)
  have hg:Measurable g:=hf.comp (measurable_const.mul (measurable_stabilizerInclusion (y:F)))
  have hEq(U:orthogonalStabilizer (a:F)):
      gaugeRotation a w y x U=C*stabilizerInclusion (y:F) (J (Q*U)):=by
    rw [show stabilizerInclusion (y:F) (J (Q*U))=
      Ry*stabilizerInclusion (a:F) (Q*U)*Ry⁻¹ from stabilizerInclusion_conjugacy a y Ry hRy (Q*U)]
    rw [map_mul,hQincl]
    unfold gaugeRotation
    change Rx*stabilizerInclusion (a:F) U*Ry⁻¹=
      C*(Ry*(Qg*stabilizerInclusion (a:F) U)*Ry⁻¹)
    dsimp only [Qg]
    group
  simp_rw [hEq]
  change (∫ U,g (J (Q*U))∂νa)=∫ U,g U∂νy
  rw [←hP.map_eq]
  exact (integral_map hP.measurable.aemeasurable hg.aestronglyMeasurable).symm

end YauGap.Rotation
