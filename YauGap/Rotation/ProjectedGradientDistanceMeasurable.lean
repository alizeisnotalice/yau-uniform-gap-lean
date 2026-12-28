module

public import YauGap.Rotation.ProjectedGradientDistanceDensity
public import YauGap.Sampling.VolumeCanonicalTraceMeasure
public import YauGap.Hodge.TraceField

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace BigOperators
namespace YauGap.Rotation

variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem surfaceTangent_zero_off_projDist {y:V} (hy:y∉M) :
    surfaceTangent M y=0 := by
  unfold surfaceTangent
  split
  · rename_i h
    obtain ⟨P,O,X,u,hX,hu,he,_⟩:=h
    exact (hy (he ▸ Area.patch_image_subset hX Subset.rfl ⟨u,hu,rfl⟩)).elim
  · rfl

theorem surfaceTangent_apply_measurable_projDist (hM:Hypersurface M) (z:V) :
    Measurable (fun y=>surfaceTangent M y z) := by
  classical
  have hC : ContinuousOn (fun y=>surfaceTangent M y z) M := continuousOn_surfaceTangent_apply hM continuousOn_const
  have hP:=hC.measurable_piecewise (g:=fun _=>0) continuousOn_const hM.1.measurableSet
  convert hP using 1
  funext y
  by_cases hy:y∈M
  · simp [hy]
  · simp [hy,surfaceTangent_zero_off_projDist hy]

theorem surfaceTangent_joint_measurable_projDist (hM:Hypersurface M) :
    Measurable (fun p:V×V=>surfaceTangent M p.1 p.2) := by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hEq (p:V×V): surfaceTangent M p.1 p.2=
      ∑ i,⟪b i,p.2⟫_ℝ • surfaceTangent M p.1 (b i):=by
    conv_lhs => rw [←b.sum_repr p.2,_root_.map_sum]
    simp only [OrthonormalBasis.repr_apply_apply,map_smul]
  simp_rw [hEq]
  apply Finset.measurable_sum
  intro i hi
  have h1 : Measurable (fun p:V×V=>⟪b i,p.2⟫_ℝ):=(continuous_const.inner continuous_snd).measurable
  have h2 : Measurable (fun p:V×V=>surfaceTangent M p.1 (b i)):=
    (surfaceTangent_apply_measurable_projDist hM (b i)).comp measurable_fst
  exact h1.smul h2

theorem gradient_measurable_projDist (ψ:V→ℝ) : Measurable (gradient ψ) :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_fderiv ℝ ψ)

theorem directSphereTransport_joint_measurable :
    Measurable (fun p:V×V×V=>directSphereTransport p.1 p.2.1 p.2.2) := by
  have h1 : Measurable (fun p:V×V×V=>⟪p.2.1,p.2.2⟫_ℝ):=
    (continuous_snd.fst.inner continuous_snd.snd).measurable
  have h2 : Measurable (fun p:V×V×V=>(1:ℝ)+⟪p.2.1,p.1⟫_ℝ):=
    measurable_const.add (continuous_snd.fst.inner continuous_fst).measurable
  have h3 : Measurable (fun p:V×V×V=>p.2.1+p.1):=(continuous_snd.fst.add continuous_fst).measurable
  exact measurable_snd.snd.sub ((h1.div h2).smul h3)

theorem projectedGradient_eval_measurable :
    Measurable (fun p:S×G=>rotationEvaluation p.1 p.2) :=
  ((((isometry_stabilizerValue (0:V)).continuous.comp continuous_snd).clm_apply
    (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).measurable

theorem projectedGradient_transport_measurable (hM:Hypersurface M) (ψ:V→ℝ) :
    Measurable (fun p:S×S=>‖surfaceTangent M p.1
      (directSphereTransport p.2 p.1 (gradient (radialExtension ψ) p.2))‖^2) := by
  have hP := surfaceTangent_joint_measurable_projDist hM
  have hy : Measurable (fun p:S×S=>(p.1:V)):=measurable_subtypeVal.comp measurable_fst
  have hx : Measurable (fun p:S×S=>(p.2:V)):=measurable_subtypeVal.comp measurable_snd
  exact (hP.comp (hy.prodMk ((directSphereTransport_joint_measurable (n:=n)).comp
    (hx.prodMk (hy.prodMk ((gradient_measurable_projDist (radialExtension ψ)).comp hx)))))).norm.pow_const 2

theorem projectedGradient_rotation_measurable (hM:Hypersurface M) (ψ:V→ℝ) :
    Measurable (fun p:S×G=>‖surfaceTangent M p.1
      ((Unitary.linearIsometryEquiv p.2.1).symm (gradient (radialExtension ψ) (rotationEvaluation p.1 p.2)))‖^2) := by
  have hP:=surfaceTangent_joint_measurable_projDist hM
  have hy : Measurable (fun p:S×G=>(p.1:V)):=measurable_subtypeVal.comp measurable_fst
  have hx : Measurable (fun p:S×G=>(rotationEvaluation p.1 p.2:V)):=
    measurable_subtypeVal.comp projectedGradient_eval_measurable
  have hZ : Measurable (fun p:S×G=>gradient (radialExtension ψ) (rotationEvaluation p.1 p.2)):=
    (gradient_measurable_projDist (radialExtension ψ)).comp hx
  have hU : Measurable (fun p:S×G=>stabilizerValue 0 p.2⁻¹) :=
    (isometry_stabilizerValue (0:V)).continuous.measurable.comp (measurable_inv.comp measurable_snd)
  have hEval : Continuous (fun q:(V→L[ℝ]V)×V=>q.1 q.2):=continuous_fst.clm_apply continuous_snd
  have hUZ : Measurable (fun p:S×G=>stabilizerValue 0 p.2⁻¹
      (gradient (radialExtension ψ) (rotationEvaluation p.1 p.2))) := hEval.measurable.comp (hU.prodMk hZ)
  have h := (hP.comp (hy.prodMk hUZ)).norm.pow_const 2
  exact h

theorem projectedGradient_goodSphereSet {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ) :
    ∃ A:Set S, MeasurableSet A ∧ ρ Aᶜ=0 ∧
      ∀ x∈A,DifferentiableAt ℝ (radialExtension ψ) (x:V) := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (projectedDistance_ae_radialDiff hψ))
  let A : Set S := Subtype.val ⁻¹' Nᶜ
  have hA : MeasurableSet A := hNm.compl.preimage measurable_subtypeVal
  have hAnull : (roundVolume n) Aᶜ=0 := by
    have hEq : Aᶜ=Subtype.val ⁻¹' N:=by simp [A]
    rw [hEq,←Measure.map_apply measurable_subtypeVal hNm,map_roundVolume,hN0]
  refine ⟨A,hA,?_,fun x hx=>?_⟩
  · rw [sphericalProbability_eq_roundProbability_all,roundProbability,smul_apply,smul_eq_mul,hAnull,mul_zero]
  · by_contra h
    exact hx (hN h)

theorem projectedGradient_traceSphere_map (hM:Hypersurface M) (a:ℝ≥0∞) :
    (volumeSphereTraceMeasure M a).map Subtype.val=a•surfaceMeasure M := by
  rw [←map_volumeIntrinsicTraceMeasure_inclusion hM a,Measure.map_map measurable_subtypeVal
    (measurable_volumeTraceInclusion hM)]
  exact map_volumeIntrinsicTraceMeasure_val hM a

theorem projectedGradient_traceSphere_ae (hM:Hypersurface M) (a:ℝ≥0∞) :
    ∀ᵐ y:S∂volumeSphereTraceMeasure M a,(y:V)∈M := by
  have h:=ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) a
  change ∀ᵐ x∂a•surfaceMeasure M,x∈M at h
  rw [←projectedGradient_traceSphere_map hM a] at h
  exact (ae_map_iff measurable_subtypeVal.aemeasurable hM.1.measurableSet).mp h

theorem projectedGradient_traceSphere_finite (hM:Hypersurface M) {a:ℝ≥0∞} (ha:a≠⊤) :
    IsFiniteMeasure (volumeSphereTraceMeasure M a) := by
  rw [←map_volumeIntrinsicTraceMeasure_inclusion hM a]
  let : IsFiniteMeasure (volumeIntrinsicTraceMeasure M a):=volumeIntrinsicTraceMeasure_isFinite hM ha
  let : IsFiniteMeasure ((volumeIntrinsicTraceMeasure M a).map (volumeTraceInclusion hM)) := MeasureTheory.Measure.isFiniteMeasure_map (volumeIntrinsicTraceMeasure M a) (volumeTraceInclusion hM)
  infer_instance

end YauGap.Rotation
