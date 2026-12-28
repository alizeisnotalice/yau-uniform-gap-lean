module
public import YauGap.Rotation.ExponentialRotationEnergy
public import YauGap.Rotation.ExponentialAngularGauge

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem covariantCoordinates_sub (A B:V→L[ℝ]V):
    covariantCoordinates (A-B)=covariantCoordinates A-covariantCoordinates B:=by
  unfold covariantCoordinates
  rw [← WithLp.toLp_sub]
  apply congrArg (WithLp.toLp 2)
  funext ij
  change ⟪coordinateVector ij.1,A (coordinateVector ij.2)-B (coordinateVector ij.2)⟫_ℝ=
    ⟪coordinateVector ij.1,A (coordinateVector ij.2)⟫_ℝ-⟪coordinateVector ij.1,B (coordinateVector ij.2)⟫_ℝ
  exact inner_sub_right _ _ _

theorem covariantCoordinates_conjugate_inner (e:V≃ₗᵢ[ℝ]V)(A B:V→L[ℝ]V):
    ⟪covariantCoordinates (e.conjStarAlgEquiv A),covariantCoordinates (e.conjStarAlgEquiv B)⟫_ℝ=
      ⟪covariantCoordinates A,covariantCoordinates B⟫_ℝ:=by
  have h:=covariantCoordinates_conjugate_norm e (A-B)
  rw [map_sub,covariantCoordinates_sub,covariantCoordinates_sub] at h
  have he:=congrArg (fun a:ℝ=>a^2) h
  simp only [norm_sub_sq_real,covariantCoordinates_conjugate_norm] at he
  linarith

theorem rotationVector_pair_fixed (U:G)(W Z:S→V)
    (hW:Measurable W)(hZ:Measurable Z):
    (∫ x,⟪W x,rotateSphereVector U Z x⟫_ℝ∂ρ)=
      ∫ y,⟪rotateSphereVector U⁻¹ W y,Z y⟫_ℝ∂ρ:=by
  let F(x:S):ℝ:=⟪W x,rotateSphereVector U Z x⟫_ℝ
  have hF:Measurable F:=
    (continuous_fst.inner continuous_snd : Continuous (fun p:V×V=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      (hW.prodMk ((rotateSphereVector_measurable hZ).comp (measurable_const.prodMk measurable_id)))
  have hP:=measurePreserving_rotationProbability U
  have hEq:(∫ x,F x∂ρ)=∫ y,F (rotationEvaluation y U)∂ρ:=by
    have h:=integral_map (μ:=ρ) hP.measurable.aemeasurable hF.aestronglyMeasurable
    rw [hP.map_eq] at h
    exact h
  change (∫ x,F x∂ρ)=_
  rw [hEq]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let e:=Unitary.linearIsometryEquiv U.1
  dsimp only [F,rotateSphereVector]
  rw [rotationEvaluation_inv,inv_inv]
  change ⟪W (rotationEvaluation y U),e (Z y)⟫_ℝ=⟪e.symm (W (rotationEvaluation y U)),Z y⟫_ℝ
  rw [←e.inner_map_map (e.symm (W (rotationEvaluation y U))) (Z y),e.apply_symm_apply]

theorem rotationTensor_pair_fixed (U:G)(W Z:S→V→L[ℝ]V)
    (hW:Measurable W)(hZ:Measurable Z):
    (∫ x,⟪covariantCoordinates (W x),rotateSphereTensor U Z x⟫_ℝ∂ρ)=
      ∫ y,⟪rotateSphereTensor U⁻¹ W y,covariantCoordinates (Z y)⟫_ℝ∂ρ:=by
  let H:=CovariantTensor n
  let F(x:S):ℝ:=⟪covariantCoordinates (W x),rotateSphereTensor U Z x⟫_ℝ
  have hF:Measurable F:=
    (continuous_fst.inner continuous_snd : Continuous (fun p:H×H=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      ((covariantCoordinates_continuous.measurable.comp hW).prodMk
        ((rotateSphereTensor_measurable hZ).comp (measurable_const.prodMk measurable_id)))
  have hP:=measurePreserving_rotationProbability U
  have hEq:(∫ x,F x∂ρ)=∫ y,F (rotationEvaluation y U)∂ρ:=by
    have h:=integral_map (μ:=ρ) hP.measurable.aemeasurable hF.aestronglyMeasurable
    rw [hP.map_eq] at h
    exact h
  change (∫ x,F x∂ρ)=_
  rw [hEq]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let e:=Unitary.linearIsometryEquiv U.1
  dsimp only [F,rotateSphereTensor]
  rw [rotationEvaluation_inv,inv_inv]
  have heInv : Unitary.linearIsometryEquiv (U⁻¹).1=e.symm:=by
    change Unitary.linearIsometryEquiv (U.1⁻¹)=(Unitary.linearIsometryEquiv U.1)⁻¹
    rw [map_inv]
  rw [heInv]
  change ⟪covariantCoordinates (W (rotationEvaluation y U)),covariantCoordinates (e.conjStarAlgEquiv (Z y))⟫_ℝ=
    ⟪covariantCoordinates (e.symm.conjStarAlgEquiv (W (rotationEvaluation y U))),covariantCoordinates (Z y)⟫_ℝ
  have h:=covariantCoordinates_conjugate_inner e (e.symm.conjStarAlgEquiv (W (rotationEvaluation y U))) (Z y)
  have he:e.conjStarAlgEquiv (e.symm.conjStarAlgEquiv (W (rotationEvaluation y U)))=W (rotationEvaluation y U):=by
    apply ContinuousLinearMap.ext
    intro z
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_symm,
      e.apply_symm_apply]
  rwa [he] at h

theorem rotationVector_correlation_symm (m:Measure G)[IsFiniteMeasure m]
    (hInv:MeasurePreserving (Inv.inv:G→G) m m)(W Z:S→V)(hW:Measurable W)(hZ:Measurable Z):
    (∫ U,(∫ x,⟪W x,rotateSphereVector U Z x⟫_ℝ∂ρ)∂m)=
      ∫ U,(∫ y,⟪Z y,rotateSphereVector U W y⟫_ℝ∂ρ)∂m:=by
  let F(U:G):ℝ:=∫ y,⟪rotateSphereVector U W y,Z y⟫_ℝ∂ρ
  have hF:Measurable F:=
    ((continuous_fst.inner continuous_snd : Continuous (fun p:V×V=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      ((rotateSphereVector_measurable hW).prodMk (hZ.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [rotationVector_pair_fixed _ W Z hW hZ]
  change (∫ U,F U⁻¹∂m)=_
  have h:=integral_map (μ:=m) hInv.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hInv.map_eq] at h
  rw [←h]
  apply integral_congr_ae
  exact ae_of_all _ fun U=>integral_congr_ae (ae_of_all _ fun y=>real_inner_comm _ _)

theorem rotationTensor_correlation_symm (m:Measure G)[IsFiniteMeasure m]
    (hInv:MeasurePreserving (Inv.inv:G→G) m m)(W Z:S→V→L[ℝ]V)(hW:Measurable W)(hZ:Measurable Z):
    (∫ U,(∫ x,⟪covariantCoordinates (W x),rotateSphereTensor U Z x⟫_ℝ∂ρ)∂m)=
      ∫ U,(∫ y,⟪covariantCoordinates (Z y),rotateSphereTensor U W y⟫_ℝ∂ρ)∂m:=by
  let H:=CovariantTensor n
  let F(U:G):ℝ:=∫ y,⟪rotateSphereTensor U W y,covariantCoordinates (Z y)⟫_ℝ∂ρ
  have hF:Measurable F:=
    ((continuous_fst.inner continuous_snd : Continuous (fun p:H×H=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      ((rotateSphereTensor_measurable hW).prodMk
        ((covariantCoordinates_continuous.measurable.comp hZ).comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [rotationTensor_pair_fixed _ W Z hW hZ]
  change (∫ U,F U⁻¹∂m)=_
  have h:=integral_map (μ:=m) hInv.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hInv.map_eq] at h
  rw [←h]
  apply integral_congr_ae
  exact ae_of_all _ fun U=>integral_congr_ae (ae_of_all _ fun y=>real_inner_comm _ _)

end YauGap.Rotation
