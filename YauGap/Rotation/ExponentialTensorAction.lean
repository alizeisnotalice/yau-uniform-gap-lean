module
public import YauGap.Hodge.HessianNorm
public import YauGap.Hodge.OneFormJet
public import YauGap.Rotation.ExponentialSphereHausdorff

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual isometric pushforward on ambient representatives. -/
def rotateVector (e:V≃ₗᵢ[ℝ]V) (W:V→V) (q:V):V:=e (W (e.symm q))

def rotateTensor (e:V≃ₗᵢ[ℝ]V) (T:V→V→L[ℝ]V) (q:V):V→L[ℝ]V:=
  e.conjStarAlgEquiv (T (e.symm q))

theorem roundProjection_rotation (e:V≃ₗᵢ[ℝ]V) (q w:V):
    roundProjection (e q) (e w)=e (roundProjection q w):=by
  rw [roundProjection,roundProjection,e.inner_map_map,map_sub,map_smul]

theorem radialRetraction_rotation (e:V≃ₗᵢ[ℝ]V) (q:V):
    radialRetraction (e q)=e (radialRetraction q):=by
  rw [radialRetraction,radialRetraction,e.norm_map,map_smul]

theorem radialTangentField_rotate (e:V≃ₗᵢ[ℝ]V) (W:V→V):
    radialTangentField (rotateVector e W)=rotateVector e (radialTangentField W):=by
  funext q
  rw [←e.apply_symm_apply q]
  simp only [radialTangentField,rotateVector,radialRetraction_rotation,e.symm_apply_apply,
    roundProjection_rotation]

theorem sphereTangentProjection_rotation (e:V≃ₗᵢ[ℝ]V) (q w:V):
    sphereTangentProjection (e q) (e w)=e (sphereTangentProjection q w):=by
  rw [sphereTangentProjection_apply,sphereTangentProjection_apply,e.inner_map_map,map_sub,map_smul]

/-- Genuine covariant first derivative commutes with every orthogonal action,
using the actual radial tangent extension and the actual Fréchet chain rule. -/
theorem covariantDerivative_rotate (e:V≃ₗᵢ[ℝ]V) {W:V→V}
    (hW:ContDiff ℝ ∞ W) {q:V} (hq:q≠0):
    covariantDerivative (rotateVector e W) q=rotateTensor e (covariantDerivative W) q:=by
  have hq':e.symm q≠0:=fun h=>hq (by simpa using congrArg e h)
  have hC:=contDiffAt_radialTangentField hq' (hW.contDiffAt:ContDiffAt ℝ ∞ W (radialRetraction (e.symm q)))
  have hd:HasFDerivAt (rotateVector e (radialTangentField W))
      (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (radialTangentField W) (e.symm q)).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) q:=
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
      ((hC.differentiableAt (by simp)).hasFDerivAt.comp q e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro w
  rw [covariantDerivative,radialTangentField_rotate,hd.fderiv]
  change sphereTangentProjection q (e (fderiv ℝ (radialTangentField W) (e.symm q) (e.symm w)))=
    e (sphereTangentProjection (e.symm q) (fderiv ℝ (radialTangentField W) (e.symm q) (e.symm w)))
  conv_lhs=> rw [←e.apply_symm_apply q,sphereTangentProjection_rotation]
  simp only [e.symm_apply_apply]

theorem tensorNormSquared_conjugate (e:V≃ₗᵢ[ℝ]V) (T:V→L[ℝ]V):
    tensorNormSquared (e.conjStarAlgEquiv T)=tensorNormSquared T:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [tensorNormSquared_eq_basis _ (b.map e),tensorNormSquared_eq_basis T b]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [OrthonormalBasis.map_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    e.symm_apply_apply,e.inner_map_map]

theorem covariantCoordinates_conjugate_norm (e:V≃ₗᵢ[ℝ]V) (T:V→L[ℝ]V):
    ‖covariantCoordinates (e.conjStarAlgEquiv T)‖=‖covariantCoordinates T‖:=by
  have h:=tensorNormSquared_conjugate e T
  rw [←covariantCoordinates_norm_sq,←covariantCoordinates_norm_sq] at h
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h.le
  · exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h.ge

end YauGap.Rotation
