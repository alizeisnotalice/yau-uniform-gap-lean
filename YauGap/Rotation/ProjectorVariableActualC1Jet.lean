module

public import YauGap.Rotation.ProjectorVariableActualC1Approx
public import YauGap.Rotation.ProjectorVariableActualCutoffJet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_C1_covariant_formula {Y:V→V} {q:V} (hq:‖q‖=1)
    (hY:DifferentiableAt ℝ Y q) (v:V) :
    covariantDerivative Y q v =
      sphereTangentProjection q (fderiv ℝ Y q (sphereTangentProjection q v))-
        ⟪Y q,q⟫_ℝ•sphereTangentProjection q v := by
  let P:=sphereTangentProjection q
  let W:=fun y=>⟪Y y,y⟫_ℝ
  have hW:=hY.inner ℝ differentiableAt_id
  have hPr:HasFDerivAt (fun y=>roundProjection y (Y y))
      (fderiv ℝ Y q-(W q•ContinuousLinearMap.id ℝ V+(fderiv ℝ W q).smulRight q)) q:=
    hY.hasFDerivAt.sub (hW.hasFDerivAt.smul (hasFDerivAt_id q))
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hR:radialRetraction q=q:=radialRetraction_eq_self_of_norm_eq_one hq
  have hPr':HasFDerivAt (fun y=>roundProjection y (Y y))
      (fderiv ℝ Y q-(W q•ContinuousLinearMap.id ℝ V+(fderiv ℝ W q).smulRight q)) (radialRetraction q):=by rwa [hR]
  have hDer: fderiv ℝ (radialTangentField Y) q=
      (fderiv ℝ Y q-(W q•ContinuousLinearMap.id ℝ V+(fderiv ℝ W q).smulRight q)).comp
        (fderiv ℝ radialRetraction q):=
    (hPr'.comp q ((contDiffAt_radialRetraction (k:=1) hq0).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hProj (w:V):fderiv ℝ radialRetraction q w=P w:=by
    rw [fderiv_radialRetraction_eq_roundProjection hq,sphereTangentProjection_apply,roundProjection,real_inner_comm]
  have hPq:P q=0:=by rw [sphereTangentProjection_apply,real_inner_self_eq_norm_sq,hq,one_pow,one_smul,sub_self]
  have hPP:P (P v)=P v:=by
    rw [sphereTangentProjection_apply q (P v),show ⟪q,P v⟫_ℝ=0 from (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hq v),zero_smul,sub_zero]
  rw [covariantDerivative,hDer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hProj]
  change P (fderiv ℝ Y q (P v)-(W q•P v+fderiv ℝ W q (P v)•q))=_
  rw [map_sub,map_add,map_smul,map_smul,hPP,hPq,smul_zero,add_zero]

theorem projectorVariable_C1_covariant_sub {Y Z:V→V} (hY:ContDiff ℝ 1 Y) (hZ:ContDiff ℝ 1 Z)
    {q:V} (hq:‖q‖=1) :
    covariantDerivative (fun y=>Y y-Z y) q=covariantDerivative Y q-covariantDerivative Z q:=by
  apply ContinuousLinearMap.ext;intro v
  have hy:=hY.differentiable_one q
  have hz:=hZ.differentiable_one q
  rw [projectorVariable_C1_covariant_formula hq (show DifferentiableAt ℝ (fun y=>Y y-Z y) q from hy.sub hz),
    show (covariantDerivative Y q-covariantDerivative Z q) v=
      covariantDerivative Y q v-covariantDerivative Z q v from rfl,
    projectorVariable_C1_covariant_formula hq hy,projectorVariable_C1_covariant_formula hq hz,
    show fderiv ℝ (fun y=>Y y-Z y) q=fderiv ℝ Y q-fderiv ℝ Z q from (hy.hasFDerivAt.sub hz.hasFDerivAt).fderiv]
  change sphereTangentProjection q (fderiv ℝ Y q (sphereTangentProjection q v)-fderiv ℝ Z q (sphereTangentProjection q v))-
    ⟪Y q-Z q,q⟫_ℝ•sphereTangentProjection q v=_
  rw [map_sub,inner_sub_left,sub_smul]
  abel

theorem projectorVariable_C1_jet_sub {Y Z:V→V} (hY:ContDiff ℝ 1 Y) (hZ:ContDiff ℝ 1 Z)
    {q:V} (hq:‖q‖=1) :
    oneFormJetRep (fun y=>Y y-Z y) q=oneFormJetRep Y q-oneFormJetRep Z q:=by
  rw [oneFormJetRep,oneFormJetRep,oneFormJetRep,radialTangentField_sub,
    projectorVariable_C1_covariant_sub hY hZ hq,←covariantCoordinatesCLM_apply,map_sub,
    covariantCoordinatesCLM_apply,covariantCoordinatesCLM_apply]
  rfl

/-- C¹ ambient differences control their actual covariant jet error. -/
theorem projectorVariable_C1_jet_bound {Y:V→V} (hY:ContDiff ℝ 1 Y) {q:V} (hq:‖q‖=1) :
    ‖oneFormJetRep Y q‖^2≤4*‖Y q‖^2+
      (n+2:ℝ)^2*(4*‖fderiv ℝ Y q‖+2*‖Y q‖)^2 := by
  have hP(v:V):‖sphereTangentProjection q v‖≤2*‖v‖:=by
    have he: sphereTangentProjection q v=roundProjection q v:=by
      change v-⟪q,v⟫_ℝ•q=v-⟪v,q⟫_ℝ•q
      rw [real_inner_comm q v]
    rw [he]
    exact projectorVariable_roundProjection_norm hq v
  have hV:‖radialTangentField Y q‖≤2*‖Y q‖:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq]
    exact projectorVariable_roundProjection_norm hq _
  have hCov(v:V):‖covariantDerivative Y q v‖≤
      (4*‖fderiv ℝ Y q‖+2*‖Y q‖)*‖v‖:=by
    rw [projectorVariable_C1_covariant_formula hq (hY.differentiable_one q)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hI:=abs_real_inner_le_norm (Y q) q
    rw [hq,mul_one] at hI
    calc
      _≤2*‖fderiv ℝ Y q (sphereTangentProjection q v)‖+‖Y q‖*(2*‖v‖):=
        add_le_add (hP _) (mul_le_mul hI (hP _) (norm_nonneg _) (norm_nonneg _))
      _≤2*(‖fderiv ℝ Y q‖*(2*‖v‖))+‖Y q‖*(2*‖v‖):=add_le_add_left
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _))) (by norm_num)) _
      _=_:=by ring
  have hD : covariantEnergy Y q≤(n+2:ℝ)^2*(4*‖fderiv ℝ Y q‖+2*‖Y q‖)^2:=by
    unfold covariantEnergy tensorNormSquared
    calc
      _≤∑ _i:Fin (n+2),∑ _j:Fin (n+2),(4*‖fderiv ℝ Y q‖+2*‖Y q‖)^2:=by
        apply Finset.sum_le_sum;intro i _
        apply Finset.sum_le_sum;intro j _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hI:=abs_real_inner_le_norm (coordinateVector i) (covariantDerivative Y q (coordinateVector j))
        have hi:‖coordinateVector i‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
        have hj:‖coordinateVector j‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j
        rw [hi,one_mul] at hI
        exact hI.trans (by simpa only [hj,mul_one] using hCov (coordinateVector j))
      _=_:=by simp;ring
  rw [oneFormJetRep_norm_sq]
  have hV':=pow_le_pow_left₀ (norm_nonneg _) hV 2
  nlinarith only [hV',hD]

theorem projectorVariable_C1_jet_continuous {Y:V→V} (hY:ContDiff ℝ 1 Y) :
    ContinuousOn (oneFormJetRep Y) (sphere (0:V) 1) := by
  intro q hq
  have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
  have hq0:q≠0:=by intro h; simp [h] at hq1
  have hW:=contDiffAt_radialTangentField hq0 (hY.contDiffAt:ContDiffAt ℝ 1 Y _)
  have hCov:ContinuousAt (fun y=>covariantCoordinates (covariantDerivative Y y)) q:=by
    apply (PiLp.continuous_toLp 2 (fun _ :Fin (n+2)×Fin (n+2)=>ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro ij
    let D:=fun y=>fderiv ℝ (radialTangentField Y) y (coordinateVector ij.2)
    have hD:ContinuousAt D q:=(hW.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have hID:ContinuousAt (fun y:V=>y) q:=continuousAt_id
    have hDot:ContinuousAt (fun y=>⟪y,D y⟫_ℝ) q:=hID.inner hD
    have hP:ContinuousAt (fun y=>D y-⟪y,D y⟫_ℝ•y) q:=hD.sub (hDot.smul hID)
    exact continuousAt_const.inner hP
  apply ContinuousAt.continuousWithinAt
  apply (WithLp.prod_continuous_toLp 2 V (CovariantTensor n)).continuousAt.comp
  exact hW.continuousAt.prodMk hCov

theorem projectorVariable_C1_jet_memLp {Y:V→V} (hY:ContDiff ℝ 1 Y) :
    MemLp (oneFormJetRep Y) 2 (sphereVolume n):=by
  rw [sphereVolume_eq_hausdorff_restrict]
  apply (memLp_two_iff_integrable_sq_norm ((projectorVariable_C1_jet_continuous hY).aestronglyMeasurable isClosed_sphere.measurableSet)).2
  exact ((projectorVariable_C1_jet_continuous hY).norm.pow 2).integrableOn_of_subset_isCompact
    (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top

end YauGap.Rotation
