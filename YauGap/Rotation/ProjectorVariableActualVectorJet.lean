module

public import YauGap.Rotation.ProjectorVariableActualCutoffJet

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The genuine ambient smoothed vector supplies the covariant jet budget
after radial tangent projection. A dimensional constant times the actual
ambient value and derivative energies suffices. -/
theorem projectorVariable_ambient_vectorJet {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {q:V} (hq:‖q‖=1):
    ‖radialTangentField Y q‖^2≤4*‖Y q‖^2 ∧
    ‖oneFormJetRep Y q‖^2 ≤ (4+128*(n+2:ℝ)^2)*(‖Y q‖^2+‖fderiv ℝ Y q‖^2) := by
  let W y:=roundProjection y (Y y)
  have hW:ContDiff ℝ ∞ W:=hY.sub ((hY.inner ℝ contDiff_id).smul contDiff_id)
  have hD : DifferentiableAt ℝ Y q:=hY.differentiable (by simp) q
  have hWD (v:V): fderiv ℝ W q v=fderiv ℝ Y q v-
      ((⟪fderiv ℝ Y q v,q⟫_ℝ+⟪Y q,v⟫_ℝ)•q+⟪Y q,q⟫_ℝ•v):=by
    have h:=hD.hasFDerivAt.sub ((hD.hasFDerivAt.inner ℝ (hasFDerivAt_id q)).smul (hasFDerivAt_id q))
    have hh:=congrArg (fun L:V→L[ℝ] V=>L v) h.fderiv
    change fderiv ℝ W q v=_ at hh
    change fderiv ℝ W q v=fderiv ℝ Y q v-
      (⟪Y q,q⟫_ℝ•v+(⟪Y q,v⟫_ℝ+⟪fderiv ℝ Y q v,q⟫_ℝ)•q) at hh
    rw [hh,add_comm ⟪Y q,v⟫_ℝ]
    congr 1
    exact add_comm _ _
  have hNormD:‖fderiv ℝ W q‖≤2*(‖Y q‖+‖fderiv ℝ Y q‖):=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hWD]
    have h₁:=abs_real_inner_le_norm (fderiv ℝ Y q v) q
    have h₂:=abs_real_inner_le_norm (Y q) v
    have h₃:=abs_real_inner_le_norm (Y q) q
    rw [hq,mul_one] at h₁ h₃
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs,hq,mul_one]
    have hs:=ContinuousLinearMap.le_opNorm (fderiv ℝ Y q) v
    have ha:=abs_add_le (⟪fderiv ℝ Y q v,q⟫_ℝ) (⟪Y q,v⟫_ℝ)
    nlinarith only [hs,ha,h₁,h₂,mul_le_mul_of_nonneg_right h₃ (norm_nonneg v)]
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hr:=radialRetraction_eq_self_of_norm_eq_one hq
  have hrad:radialTangentField Y=W∘radialRetraction:=rfl
  have hD' : fderiv ℝ (radialTangentField Y) q=
      (fderiv ℝ W q).comp (fderiv ℝ radialRetraction q):=by
    rw [hrad,fderiv_comp q (hW.differentiable (by simp) _) ((contDiffAt_radialRetraction (k:=1) hq0).differentiableAt (by simp)),hr]
  have hValue :‖radialTangentField Y q‖^2≤4*‖Y q‖^2:=by
    rw [radialTangentField,hr]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (projectorVariable_roundProjection_norm hq (Y q)) 2]
  have hCov (v:V):‖covariantDerivative Y q v‖≤8*(‖Y q‖+‖fderiv ℝ Y q‖)*‖v‖:=by
    have hP (z:V):sphereTangentProjection q z=roundProjection q z:=by
      rw [sphereTangentProjection_apply,roundProjection,real_inner_comm q z]
    rw [covariantDerivative,hD',ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hP,
      fderiv_radialRetraction_eq_roundProjection hq]
    calc
      _≤2*‖fderiv ℝ W q (roundProjection q v)‖:=projectorVariable_roundProjection_norm hq _
      _≤2*(‖fderiv ℝ W q‖*‖roundProjection q v‖):=mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
      _≤2*((2*(‖Y q‖+‖fderiv ℝ Y q‖))*(2*‖v‖)):=mul_le_mul_of_nonneg_left
        (mul_le_mul hNormD (projectorVariable_roundProjection_norm hq v) (norm_nonneg _) (by positivity)) (by norm_num)
      _=_:=by ring
  have hT:covariantEnergy Y q≤(n+2:ℝ)^2*(8*(‖Y q‖+‖fderiv ℝ Y q‖))^2:=by
    unfold covariantEnergy tensorNormSquared
    calc
      _≤∑ _i:Fin (n+2),∑ _j:Fin (n+2),(8*(‖Y q‖+‖fderiv ℝ Y q‖))^2:=by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hI:=abs_real_inner_le_norm (coordinateVector i) (covariantDerivative Y q (coordinateVector j))
        have hi:‖coordinateVector i‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
        have hj:‖coordinateVector j‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j
        rw [hi,one_mul] at hI
        exact hI.trans (by simpa only [hj,mul_one] using hCov (coordinateVector j))
      _=_:=by simp;ring
  refine ⟨hValue,?_⟩
  rw [oneFormJetRep_norm_sq]
  have hSq:(‖Y q‖+‖fderiv ℝ Y q‖)^2≤2*(‖Y q‖^2+‖fderiv ℝ Y q‖^2):=by
    nlinarith only [sq_nonneg (‖Y q‖-‖fderiv ℝ Y q‖)]
  nlinarith only [hT,hValue,mul_le_mul_of_nonneg_left hSq (show 0≤64*(n+2:ℝ)^2 by positivity),
    sq_nonneg ‖fderiv ℝ Y q‖]

end YauGap.Rotation
