module
public import YauGap.Rotation.ExponentialSmoothTests
public import YauGap.Rotation.ExponentialPhysicalWeak
public import YauGap.Hodge.PoissonFullTensorCovariance

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace MeasureTheory
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem covariantDerivative_continuousOn_sphere {W:V→V}(hW:ContDiff ℝ ∞ W):
    ContinuousOn (covariantDerivative W) (sphere 0 1):=by
  intro q hq
  have h1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
  have h0:q≠0:=by intro h; simp [h] at h1
  exact (covariantDerivative_contDiffAt_nonzero hW h0).continuousAt.continuousWithinAt

theorem poissonFullTensorDiv_continuousOn_sphere {H:V→B}(hH:ContDiff ℝ ∞ H):
    ContinuousOn (poissonFullTensorDiv H) (sphere 0 1):=by
  intro q hq
  exact (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt

theorem radialTangentField_of_tangent_on_sphere {W:V→V}{q:V}(hq:‖q‖=1)
    (hTan:⟪q,W q⟫_ℝ=0):radialTangentField W q=W q:=by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq,roundProjection]
  rw [show ⟪W q,q⟫_ℝ=0 from (real_inner_comm _ _).trans hTan,zero_smul,sub_zero]

/-- True spherical tensor Stokes normalized by ambient sphere volume. -/
theorem normalized_fullTensor_stokes {H:V→B}(hH:ContDiff ℝ ∞ H)
    (hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0){W:V→V}(hW:ContDiff ℝ ∞ W)
    (hWt:∀q,‖q‖=1→⟪q,W q⟫_ℝ=0):
    (∫ x:S,⟪covariantCoordinates (H x),covariantCoordinates (covariantDerivative W x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪poissonFullTensorDiv H x,W x⟫_ℝ∂ρ=0:=by
  let F(q:V):ℝ:=⟪covariantCoordinates (H q),covariantCoordinates (covariantDerivative W q)⟫_ℝ
  let P(q:V):ℝ:=⟪poissonFullTensorDiv H q,radialTangentField W q⟫_ℝ
  have hF:ContinuousOn F (sphere 0 1):=
    (covariantCoordinates_continuous.comp_continuousOn hH.continuous.continuousOn).inner
      (covariantCoordinates_continuous.comp_continuousOn (covariantDerivative_continuousOn_sphere hW))
  have hR:ContinuousOn (radialTangentField W) (sphere 0 1):=by
    intro q hq
    have h1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
    have h0:q≠0:=by intro h; simp [h] at h1
    exact (contDiffAt_radialTangentField h0 hW.contDiffAt).continuousAt.continuousWithinAt
  have hP:ContinuousOn P (sphere 0 1):=(poissonFullTensorDiv_continuousOn_sphere hH).inner hR
  have hI₁:Integrable F (YauGap.Harmonic.sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact hF.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  have hI₂:Integrable P (YauGap.Harmonic.sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact hP.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top
  have hSt:=poisson_fullTensor_wholeSphere_stokes hH hTan hW
  change (∫ q,F q+P q∂YauGap.Harmonic.sphereVolume n)=0 at hSt
  rw [integral_add hI₁ hI₂] at hSt
  have hEq:(∫ x:S,⟪poissonFullTensorDiv H x,W x⟫_ℝ∂ρ)=∫ x:S,P x∂ρ:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ⟪poissonFullTensorDiv H (x:V),W x⟫_ℝ=⟪poissonFullTensorDiv H (x:V),radialTangentField W x⟫_ℝ
      rw [radialTangentField_of_tangent_on_sphere (mem_sphere_zero_iff_norm.mp x.property)
        (hWt x (mem_sphere_zero_iff_norm.mp x.property))]
  rw [hEq]
  change (∫ x:S,F x∂ρ)+(∫x:S,P x∂ρ)=0
  rw [integral_sphericalProbability_ambient_ae F hI₁.aestronglyMeasurable,
    integral_sphericalProbability_ambient_ae P hI₂.aestronglyMeasurable,←mul_add,hSt,mul_zero]

/-- The rotation of a genuine smooth test remains a genuine tangent test. -/
theorem rotateTensor_sphere_tangent (e:V≃ₗᵢ[ℝ]V){H:V→B}
    (hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)
    (q:V)(hq:‖q‖=1)(u:V):
    ⟪q,rotateTensor e H q u⟫_ℝ=0:=by
  have hq':‖e.symm q‖=1:=(e.symm.norm_map _).trans hq
  change ⟪q,e (H (e.symm q) (e.symm u))⟫_ℝ=0
  conv_lhs=>rw [←e.apply_symm_apply q]
  rw [e.inner_map_map]
  simpa only [e.apply_symm_apply] using hTan (e.symm q) hq' (e.symm u)

theorem rotateSphereTensor_inv_restrict (U:G)(H:V→B)(y:S):
    rotateSphereTensor U⁻¹ (fun x:S=>H x) y=
      covariantCoordinates (rotateTensor (Unitary.linearIsometryEquiv U.1).symm H y):=by
  let e:=Unitary.linearIsometryEquiv U.1
  have heInv:Unitary.linearIsometryEquiv (U⁻¹).1=e.symm:=by
    change Unitary.linearIsometryEquiv (U.1⁻¹)=(Unitary.linearIsometryEquiv U.1)⁻¹
    rw [map_inv]
  rw [rotateSphereTensor,inv_inv,heInv,rotateTensor]
  rfl

theorem rotateSphereVector_inv_div (U:G){H:V→B}(hH:ContDiff ℝ ∞ H)(y:S):
    rotateSphereVector U⁻¹ (fun x:S=>poissonFullTensorDiv H x) y=
      poissonFullTensorDiv (rotateTensor (Unitary.linearIsometryEquiv U.1).symm H) y:=by
  let e:=Unitary.linearIsometryEquiv U.1
  have hy:‖e (y:V)‖=1:=(e.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.property)
  have h:=poissonFullTensorDiv_rotate e.symm hH (e (y:V)) hy
  rw [e.symm_apply_apply] at h
  rw [rotateSphereVector,inv_inv]
  exact h.symm

end YauGap.Rotation
