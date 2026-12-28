module

public import YauGap.Rotation.ProjectorVariableActualPiecewise
public import YauGap.Rotation.ProjectorCutoffCrossField
public import YauGap.Spectral.NormalChainCentralData

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Regularity YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_roundProjection_norm {q:V} (hq:‖q‖=1) (v:V) :
    ‖roundProjection q v‖≤2*‖v‖ := by
  unfold roundProjection
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hq,mul_one]
  have h:=abs_real_inner_le_norm v q
  rw [hq,mul_one] at h
  linarith only [h]

theorem projectorVariable_cutoffGradient_jet {ψ:V→ℝ} (hψ:ContDiff ℝ ∞ ψ) {q:V} (hq:‖q‖=1) :
    ‖radialTangentField (gradient ψ) q‖≤2*‖fderiv ℝ ψ q‖ ∧
    covariantEnergy (gradient ψ) q≤
      (n+2:ℝ)^2*(8*(‖fderiv ℝ (fderiv ℝ ψ) q‖+‖fderiv ℝ ψ q‖))^2 := by
  let W:=sphereProjectedGradient ψ
  have hW:ContDiff ℝ ∞ W:=by
    unfold W sphereProjectedGradient roundProjection
    have hG:ContDiff ℝ ∞ (gradient ψ):=contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereGradient_of_contDiffAt hψ.contDiffAt
    exact hG.sub ((hG.inner ℝ contDiff_id).smul contDiff_id)
  have hψ2:ContDiffAt ℝ 2 ψ q:=hψ.contDiffAt.of_le (by simp)
  obtain ⟨hW0,hW1⟩:=projector_cutoff_cross_field_bounds (ψ:=ψ) hq
    (show DifferentiableAt ℝ (fun _ :V=>(1:ℝ)) q from differentiableAt_const _) hψ2
  have he:projectorCutoffCrossField (fun _ :V=>(1:ℝ)) ψ=W:=by funext x; simp [projectorCutoffCrossField,W]
  rw [he] at hW0 hW1
  simp only [abs_one,mul_one] at hW0 hW1
  rw [show fderiv ℝ (fun _ :V=>(1:ℝ)) q=0 from (hasFDerivAt_const (𝕜:=ℝ) 1 q).fderiv,norm_zero,mul_zero,zero_mul,zero_add] at hW1
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hr:=radialRetraction_eq_self_of_norm_eq_one hq
  have hrad:radialTangentField (gradient ψ)=W∘radialRetraction:=rfl
  have hD : fderiv ℝ (radialTangentField (gradient ψ)) q=
      (fderiv ℝ W q).comp (fderiv ℝ radialRetraction q):=by
    rw [hrad,fderiv_comp q (hW.differentiable (by simp) _) ((contDiffAt_radialRetraction (k:=1) hq0).differentiableAt (by simp)),hr]
  constructor
  · rw [hrad,Function.comp_apply,hr]
    exact hW0
  · have hCov (v:V):‖covariantDerivative (gradient ψ) q v‖≤
        8*(‖fderiv ℝ (fderiv ℝ ψ) q‖+‖fderiv ℝ ψ q‖)*‖v‖:=by
      have hP (z:V):sphereTangentProjection q z=roundProjection q z:=by
        rw [sphereTangentProjection_apply,roundProjection,real_inner_comm q z]
      rw [covariantDerivative,hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hP,
        fderiv_radialRetraction_eq_roundProjection hq]
      calc
        _≤2*‖fderiv ℝ W q (roundProjection q v)‖:=projectorVariable_roundProjection_norm hq _
        _≤2*(‖fderiv ℝ W q‖*‖roundProjection q v‖):=mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
        _≤2*((2*(‖fderiv ℝ (fderiv ℝ ψ) q‖+‖fderiv ℝ ψ q‖))*(2*‖v‖)):=
          mul_le_mul_of_nonneg_left (mul_le_mul hW1 (projectorVariable_roundProjection_norm hq v)
            (norm_nonneg _) (by positivity)) (by norm_num)
        _=_:=by ring
    unfold covariantEnergy tensorNormSquared
    calc
      _≤∑ _i:Fin (n+2),∑ _j:Fin (n+2),(8*(‖fderiv ℝ (fderiv ℝ ψ) q‖+‖fderiv ℝ ψ q‖))^2:=by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hI:=abs_real_inner_le_norm (coordinateVector i) (covariantDerivative (gradient ψ) q (coordinateVector j))
        have hi:‖coordinateVector i‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
        have hj:‖coordinateVector j‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j
        rw [hi,one_mul] at hI
        exact hI.trans (by simpa only [hj,mul_one] using hCov (coordinateVector j))
      _=_:=by simp;ring

theorem projectorVariable_roundGradient_norm {ψ:V→ℝ} {q:V} (hq:‖q‖=1) :
    ‖roundGradient ψ q‖≤2*‖fderiv ℝ ψ q‖:=by
  unfold roundGradient
  exact (projectorVariable_roundProjection_norm hq _).trans_eq (by
    change 2*‖(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ ψ q)‖=_
    rw [LinearIsometryEquiv.norm_map])

theorem projectorVariable_cutoffGradient_support {ψ:V→ℝ} :
    tsupport (gradient ψ)⊆tsupport ψ:=by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro q hq
  by_contra hn
  exact (mem_support.mp hq) (by rw [gradient,fderiv_of_notMem_tsupport ℝ hn,map_zero])

theorem projectorVariable_radialGradient_eq {ψ:V→ℝ} {q:V} (hq:‖q‖=1) :
    radialTangentField (gradient ψ) q=roundGradient ψ q:=by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq]
  rfl

end YauGap.Rotation
