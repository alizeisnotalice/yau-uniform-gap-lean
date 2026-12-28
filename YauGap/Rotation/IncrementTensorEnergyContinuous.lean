module
public import YauGap.Rotation.IncrementTensorEnergyL2

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

theorem incrementTensorPairEval_preserving (I:Measure G)[IsProbabilityMeasure I]:
    MeasurePreserving (fun p:G×S=>rotationEvaluation p.2 p.1⁻¹) (I.prod ρ) ρ:=by
  refine ⟨measurable_rotation_pullback,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_rotation_pullback hs,Measure.prod_apply (measurable_rotation_pullback hs)]
  have hSec(U:G):ρ (Prod.mk U ⁻¹' ((fun p:G×S=>rotationEvaluation p.2 p.1⁻¹) ⁻¹' s))=ρ s:=by
    change ρ ((fun x:S=>rotationEvaluation x U⁻¹)⁻¹' s)=ρ s
    have h:=measurePreserving_rotationProbability U⁻¹
    rw [←Measure.map_apply h.measurable hs,h.map_eq]
  simp_rw [hSec]
  rw [lintegral_const,measure_univ,mul_one]

theorem incrementTensorRotatedLp_sub (I:Measure G)[IsProbabilityMeasure I](T U:Lp H 2 ρ):
    incrementTensorRotatedLp I (T-U)=incrementTensorRotatedLp I T-incrementTensorRotatedLp I U:=by
  apply Lp.ext
  have hSub:=((incrementTensorPairEval_preserving I).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub T U))
  filter_upwards [incrementTensorRotatedLp_ae I (T-U),incrementTensorRotatedLp_ae I T,
    incrementTensorRotatedLp_ae I U,Lp.coeFn_sub (incrementTensorRotatedLp I T) (incrementTensorRotatedLp I U),hSub] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
  unfold incrementTensorPairRotate
  change incrementTensorAction z.1 ((T-U) (rotationEvaluation z.2 z.1⁻¹))=_
  change (T-U) (rotationEvaluation z.2 z.1⁻¹)=T (rotationEvaluation z.2 z.1⁻¹)-U (rotationEvaluation z.2 z.1⁻¹) at h₅
  rw [h₅,map_sub]

theorem incrementTensorRotatedLp_isometry (I:Measure G)[IsProbabilityMeasure I]:
    Isometry (incrementTensorRotatedLp (n:=n) I):=by
  apply Isometry.of_dist_eq
  intro T U
  rw [dist_eq_norm,dist_eq_norm,←incrementTensorRotatedLp_sub,incrementTensorRotatedLp_norm]

def incrementTensorUnrotatedLp (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):Lp H 2 (I.prod ρ):=
  Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ:=I) (ν:=ρ)) T

theorem incrementTensorUnrotatedLp_ae (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):
    (incrementTensorUnrotatedLp I T:G×S→H)=ᵐ[I.prod ρ] T ∘ Prod.snd:=
  Lp.coeFn_compMeasurePreserving _ _

def incrementTensorEnergy (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):ℝ:=
  ‖incrementTensorUnrotatedLp I T-incrementTensorRotatedLp I T‖^2

theorem incrementTensorEnergy_continuous (I:Measure G)[IsProbabilityMeasure I]:
    Continuous (incrementTensorEnergy (n:=n) I):=
  ((Lp.isometry_compMeasurePreserving (E:=H) (p:=2)
    (measurePreserving_snd (μ:=I) (ν:=ρ))).continuous.sub (incrementTensorRotatedLp_isometry I).continuous).norm.pow _

theorem incrementTensorEnergy_actual (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):
    incrementTensorEnergy I T=
      ∫U:G,∫x:S,‖T x-incrementTensorPairRotate T (U,x)‖^2∂ρ∂I:=by
  let D:=incrementTensorUnrotatedLp I T-incrementTensorRotatedLp I T
  unfold incrementTensorEnergy
  change ‖D‖^2=_
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have hAe:(fun z:G×S=>D z)=ᵐ[I.prod ρ] fun z=>T z.2-incrementTensorPairRotate T z:=by
    filter_upwards [Lp.coeFn_sub (incrementTensorUnrotatedLp I T) (incrementTensorRotatedLp I T),
      incrementTensorUnrotatedLp_ae I T,incrementTensorRotatedLp_ae I T] with z hx h₁ h₂
    change D z=incrementTensorUnrotatedLp I T z-incrementTensorRotatedLp I T z at hx
    rw [hx,h₁,h₂,Function.comp_apply]
  have hEq:(∫z:G×S,⟪D z,D z⟫_ℝ∂I.prod ρ)=
      ∫z:G×S,‖T z.2-incrementTensorPairRotate T z‖^2∂I.prod ρ:=
    integral_congr_ae (hAe.mono fun z hz=>by
      change D z=T z.2-incrementTensorPairRotate T z at hz
      change ⟪D z,D z⟫_ℝ=‖T z.2-incrementTensorPairRotate T z‖^2
      rw [hz,real_inner_self_eq_norm_sq])
  rw [hEq]
  have hmem:MemLp (fun z:G×S=>T z.2-incrementTensorPairRotate T z) 2 (I.prod ρ):=
    MemLp.ae_eq hAe (Lp.memLp D)
  exact integral_prod _ ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)

end YauGap.Rotation
