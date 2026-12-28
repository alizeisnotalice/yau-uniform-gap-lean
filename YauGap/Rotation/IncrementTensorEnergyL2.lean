module
public import YauGap.Rotation.IncrementTensorCoordinates
public import YauGap.Limit.ActualPoissonSmoothChargeNormalize
public import YauGap.Rotation.ExponentialRotationAdjoint

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

def incrementTensorPairRotate (T:S→H)(z:G×S):H:=
  incrementTensorAction z.1 (T (rotationEvaluation z.2 z.1⁻¹))

theorem incrementTensorPairRotate_measurable {T:S→H}(hT:Measurable T):
    Measurable (incrementTensorPairRotate T):=by
  let E:G×S→S:=fun z=>rotationEvaluation z.2 z.1⁻¹
  have hE:Measurable E:=measurable_rotation_pullback
  let F:G×S→G×H:=fun z=>(z.1,T (E z))
  have hF:Measurable F:=measurable_fst.prodMk (hT.comp hE)
  have hC:Continuous (fun p:G×H=>incrementTensorAction p.1 p.2):=incrementTensorAction_continuous
  change Measurable ((fun p:G×H=>incrementTensorAction p.1 p.2) ∘ F)
  exact hC.measurable.comp hF

theorem incrementTensorPairRotate_norm (T:S→H)(z:G×S):
    ‖incrementTensorPairRotate T z‖=‖T (rotationEvaluation z.2 z.1⁻¹)‖:=
  incrementTensorAction_norm _ _

/-- Fubini over the real short-rotation law preserves the full Hilbert
square norm of a tensor. Both coordinate pullbacks are actual L² maps. -/
theorem incrementTensorPairRotate_memLp (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):
    MemLp (incrementTensorPairRotate T) 2 (I.prod ρ):=by
  have hm:Measurable T:=(Lp.stronglyMeasurable T).measurable
  have hi:Integrable (fun x:S=>‖T x‖^2) ρ:=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable T)).mp (Lp.memLp T)
  have hF:∫x:S,‖T x‖^2∂ρ=‖T‖^2:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def];simp only [real_inner_self_eq_norm_sq]
  have hShift(U:G):(∫x:S,‖incrementTensorPairRotate T (U,x)‖^2∂ρ)=‖T‖^2:=by
    simp_rw [incrementTensorPairRotate_norm]
    have hP:=measurePreserving_rotationProbability U⁻¹
    have hc:=integral_map (μ:=ρ) hP.measurable.aemeasurable (hm.norm.pow_const 2).aestronglyMeasurable
    rw [hP.map_eq,hF] at hc
    exact hc.symm
  have hSi(U:G):Integrable (fun x:S=>‖incrementTensorPairRotate T (U,x)‖^2) ρ:=by
    simp_rw [incrementTensorPairRotate_norm]
    exact (measurePreserving_rotationProbability U⁻¹).integrable_comp_of_integrable hi
  apply (memLp_two_iff_integrable_sq_norm (incrementTensorPairRotate_measurable hm).aestronglyMeasurable).mpr
  apply (integrable_prod_iff ((incrementTensorPairRotate_measurable hm).norm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hSi,?_⟩
  have he:(fun U:G=>∫x:S,‖(‖incrementTensorPairRotate T (U,x)‖^2:ℝ)‖∂ρ)=
      fun U:G=>‖T‖^2:=by
    funext U
    calc
      _=∫x:S,‖incrementTensorPairRotate T (U,x)‖^2∂ρ:=integral_congr_ae (ae_of_all _ fun _=>Real.norm_of_nonneg (sq_nonneg _))
      _=_:=hShift U
  rw [he]
  exact integrable_const _

def incrementTensorRotatedLp (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):Lp H 2 (I.prod ρ):=
  (incrementTensorPairRotate_memLp I T).toLp _

theorem incrementTensorRotatedLp_ae (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):
    (incrementTensorRotatedLp I T:G×S→H)=ᵐ[I.prod ρ]incrementTensorPairRotate T:=
  (incrementTensorPairRotate_memLp I T).coeFn_toLp

theorem incrementTensorRotatedLp_norm (I:Measure G)[IsProbabilityMeasure I](T:Lp H 2 ρ):
    ‖incrementTensorRotatedLp I T‖=‖T‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have hEq:(∫z:G×S,⟪incrementTensorRotatedLp I T z,incrementTensorRotatedLp I T z⟫_ℝ∂I.prod ρ)=
      ∫z:G×S,‖incrementTensorPairRotate T z‖^2∂I.prod ρ:=integral_congr_ae (by
        filter_upwards [incrementTensorRotatedLp_ae I T] with z hz
        rw [hz,real_inner_self_eq_norm_sq])
  rw [hEq,integral_prod _ ((memLp_two_iff_integrable_sq_norm (incrementTensorPairRotate_memLp I T).aestronglyMeasurable).mp
    (incrementTensorPairRotate_memLp I T))]
  have he(U:G):(∫x:S,‖incrementTensorPairRotate T (U,x)‖^2∂ρ)=‖T‖^2:=by
    simp_rw [incrementTensorPairRotate_norm]
    have hP:=measurePreserving_rotationProbability U⁻¹
    have hm:Measurable T:=(Lp.stronglyMeasurable T).measurable
    have h:=integral_map (μ:=ρ) hP.measurable.aemeasurable (hm.norm.pow_const 2).aestronglyMeasurable
    rw [hP.map_eq] at h
    rw [←h,←real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  simp_rw [he]
  simp

end YauGap.Rotation
