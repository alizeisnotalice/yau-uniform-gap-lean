module
public import YauGap.Rotation.ExponentialTensorAction
public import YauGap.Rotation.ExponentialBallInversion
public import YauGap.Rotation.ExponentialGreenHaarAverage

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem shortHaarProbability_isProbability (μ:Measure G) [IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(h0:μ (shortRotationBall V t)≠0):
    IsProbabilityMeasure (shortHaarProbability μ t):=by
  constructor
  rw [shortHaarProbability,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem measurePreserving_rotationProbability (U:G):
    MeasurePreserving (fun x:S=>rotationEvaluation x U) ρ ρ:=by
  rw [sphericalProbability_eq_roundProbability_all,roundProbability]
  exact (measurePreserving_roundVolume (Unitary.linearIsometryEquiv U.1)).smul_measure _

theorem continuous_rotation_eval_joint:
    Continuous (fun p:G×S=>rotationEvaluation p.2 p.1):=
  (((isometry_stabilizerValue (0:V)).continuous.comp continuous_fst).clm_apply
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

theorem measurable_rotation_pullback:
    Measurable (fun p:G×S=>rotationEvaluation p.2 p.1⁻¹):=
  continuous_rotation_eval_joint.measurable.comp (measurable_fst.inv.prodMk measurable_snd)

def rotateSphereVector (U:G) (W:S→V) (x:S):V:=
  stabilizerValue 0 U (W (rotationEvaluation x U⁻¹))

def rotateSphereTensor (U:G) (T:S→V→L[ℝ]V) (x:S):CovariantTensor n:=
  covariantCoordinates ((Unitary.linearIsometryEquiv U.1).conjStarAlgEquiv (T (rotationEvaluation x U⁻¹)))

theorem rotateSphereVector_measurable {W:S→V}(hW:Measurable W):
    Measurable (fun p:G×S=>rotateSphereVector p.1 W p.2):=by
  unfold rotateSphereVector
  exact (show Continuous (fun p:(V→L[ℝ]V)×V=>p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
    (((isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst).prodMk
      (hW.comp measurable_rotation_pullback))

theorem rotateSphereVector_norm (U:G)(W:S→V)(x:S):
    ‖rotateSphereVector U W x‖=‖W (rotationEvaluation x U⁻¹)‖:=
  ContinuousLinearMap.norm_map_of_mem_unitary U.1.property _

theorem covariantCoordinates_continuous:
    Continuous (covariantCoordinates (n:=n)):=by
  unfold covariantCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+2)×Fin (n+2)=>ℝ)).comp
  apply continuous_pi
  intro ij
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem rotateSphereTensor_measurable {T:S→V→L[ℝ]V}(hT:Measurable T):
    Measurable (fun p:G×S=>rotateSphereTensor p.1 T p.2):=by
  let R(p:G×S):V→L[ℝ]V:=stabilizerValue 0 p.1
  let I(p:G×S):V→L[ℝ]V:=stabilizerValue 0 p.1⁻¹
  let A(p:G×S):V→L[ℝ]V:=T (rotationEvaluation p.2 p.1⁻¹)
  have hR:Measurable R:=(isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst
  have hI:Measurable I:=(isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst.inv
  have hA:Measurable A:=hT.comp measurable_rotation_pullback
  have hM:Measurable (fun p=>R p * (A p * I p)):=hR.mul (hA.mul hI)
  change Measurable (fun p=>covariantCoordinates (R p * (A p * I p)))
  exact covariantCoordinates_continuous.measurable.comp hM

theorem rotateSphereTensor_norm (U:G)(T:S→V→L[ℝ]V)(x:S):
    ‖rotateSphereTensor U T x‖=‖covariantCoordinates (T (rotationEvaluation x U⁻¹))‖:=
  covariantCoordinates_conjugate_norm (Unitary.linearIsometryEquiv U.1) _

/-- Exact Hilbert energy receiver for true spatial rotations. The family Z
may be the vector or covariant tensor action; the only required property
is the explicitly verified pointwise norm pullback. -/
theorem rotationEnergy_receiver {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (m:Measure G) [IsProbabilityMeasure m] {W:S→H} {Z:G→S→H}
    (hW:Measurable W) (hZ:Measurable (fun p:G×S=>Z p.1 p.2))
    {B:ℝ}(hB:0≤B)(hb:∀x,‖W x‖≤B)
    (hn:∀ (U:G)(x:S),‖Z U x‖=‖W (rotationEvaluation x U⁻¹)‖):
    (1/2:ℝ)*(∫ U,(∫ x,‖W x-Z U x‖^2∂ρ)∂m)=
      (∫ x,‖W x‖^2∂ρ)-
      ∫ U,(∫ x,⟪W x,Z U x⟫_ℝ∂ρ)∂m:=by
  let E:=∫ x,‖W x‖^2∂ρ
  have hWi:Integrable (fun x=>‖W x‖^2) ρ:=Integrable.of_bound (hW.norm.pow_const 2).aestronglyMeasurable (B^2)
    (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _)
  have hZm(U:G):Measurable (Z U):=hZ.comp (measurable_const.prodMk measurable_id)
  have hZi(U:G):Integrable (fun x=>‖Z U x‖^2) ρ:=Integrable.of_bound ((hZm U).norm.pow_const 2).aestronglyMeasurable (B^2)
    (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _),hn];exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
  have hInner(U:G):Integrable (fun x=>⟪W x,Z U x⟫_ℝ) ρ:=by
    have h:= (continuous_fst.inner continuous_snd : Continuous (fun p:H×H=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      (hW.prodMk (hZm U))
    exact Integrable.of_bound h.aestronglyMeasurable (B^2) (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [pow_two,hn];exact mul_le_mul (hb _) (hb _) (norm_nonneg _) hB))
  have hpair:Integrable (fun U=>∫ x,⟪W x,Z U x⟫_ℝ∂ρ) m:=by
    have hJ:Measurable (fun p:G×S=>⟪W p.2,Z p.1 p.2⟫_ℝ):=
      (continuous_fst.inner continuous_snd : Continuous (fun p:H×H=>⟪p.1,p.2⟫_ℝ)).measurable.comp
        ((hW.comp measurable_snd).prodMk hZ)
    apply Integrable.of_bound hJ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (B^2)
    apply ae_of_all
    intro U
    refine (norm_integral_le_integral_norm _).trans ?_
    have hd(x:S):‖⟪W x,Z U x⟫_ℝ‖≤B^2:=by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [pow_two,hn];exact mul_le_mul (hb _) (hb _) (norm_nonneg _) hB)
    have H1:=integral_mono (hInner U).norm (integrable_const (B^2)) hd
    simpa using H1
  have hEq(U:G):(∫ x,‖W x-Z U x‖^2∂ρ)=2*E-2*(∫ x,⟪W x,Z U x⟫_ℝ∂ρ):=by
    have he:(∫ x,‖Z U x‖^2∂ρ)=E:=by
      simp_rw [hn U]
      have hP:=measurePreserving_rotationProbability U⁻¹
      exact (integral_map (μ:=ρ) hP.measurable.aemeasurable (hW.norm.pow_const 2).aestronglyMeasurable).symm.trans (by rw [hP.map_eq])
    let aTerm (x : S) : ℝ := ‖W x‖^2
    let cTerm (x : S) : ℝ := 2 * ⟪W x,Z U x⟫_ℝ
    let lTerm (x : S) : ℝ := ‖Z U x‖^2
    have hAi:Integrable aTerm ρ:=hWi
    have hCi:Integrable cTerm ρ:=(hInner U).const_mul 2
    have hLi:Integrable lTerm ρ:=hZi U
    simp_rw [norm_sub_sq_real]
    change (∫ x,(aTerm-cTerm) x+lTerm x∂ρ)=_
    rw [integral_add (hAi.sub hCi) hLi]
    change (∫ x,aTerm x-cTerm x∂ρ)+(∫ x,lTerm x∂ρ)=_
    rw [integral_sub hAi hCi]
    change (∫x,aTerm x∂ρ)-(∫x,2*⟪W x,Z U x⟫_ℝ∂ρ)+(∫x,lTerm x∂ρ)=_
    rw [integral_const_mul]
    change E-2*(∫x,⟪W x,Z U x⟫_ℝ∂ρ)+(∫x,‖Z U x‖^2∂ρ)=_
    rw [he]
    ring
  simp_rw [hEq]
  rw [integral_sub (integrable_const (2*E)) (hpair.const_mul 2),integral_const_mul]
  simp
  rw [integral_const_mul]
  unfold E
  ring

theorem rotationVectorEnergy (m:Measure G) [IsProbabilityMeasure m] {W:S→V}
    (hW:Measurable W){B:ℝ}(hB:0≤B)(hb:∀x,‖W x‖≤B):
    (1/2:ℝ)*(∫ U,(∫ x,‖W x-rotateSphereVector U W x‖^2∂ρ)∂m)=
      (∫ x,‖W x‖^2∂ρ)-
      ∫ U,(∫ x,⟪W x,rotateSphereVector U W x⟫_ℝ∂ρ)∂m:=
  rotationEnergy_receiver m hW (rotateSphereVector_measurable hW) hB hb
    (fun U x=>rotateSphereVector_norm U W x)

theorem rotationTensorEnergy (m:Measure G) [IsProbabilityMeasure m] {T:S→V→L[ℝ]V}
    (hT:Measurable T){B:ℝ}(hB:0≤B)(hb:∀x,‖covariantCoordinates (T x)‖≤B):
    (1/2:ℝ)*(∫ U,(∫ x,‖covariantCoordinates (T x)-rotateSphereTensor U T x‖^2∂ρ)∂m)=
      (∫ x,‖covariantCoordinates (T x)‖^2∂ρ)-
      ∫ U,(∫ x,⟪covariantCoordinates (T x),rotateSphereTensor U T x⟫_ℝ∂ρ)∂m:=
  rotationEnergy_receiver m (covariantCoordinates_continuous.measurable.comp hT)
    (rotateSphereTensor_measurable hT) hB hb (fun U x=>rotateSphereTensor_norm U T x)

end YauGap.Rotation
