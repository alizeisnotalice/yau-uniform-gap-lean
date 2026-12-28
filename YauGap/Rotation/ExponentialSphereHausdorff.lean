module
public import YauGap.Rotation.ExponentialUniformKernel
public import YauGap.Hodge.SphereScalar
public import YauGap.Rotation.ExponentialTangentOrbit

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology InnerProductSpace MeasureTheory ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "F" => LocalAmbient n
local notation "S" => RoundSphere n

/-- The cone probability and the normalized Euclidean Hausdorff surface
measure agree by genuine compact transitive Haar uniqueness. -/
theorem roundVolume_eq_euclideanHausdorff :
    roundVolume n=(μHE[n+1]:Measure S):=by
  let ι:S→F:=Subtype.val
  have hEmb : MeasurableEmbedding ι:=MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  ext s hs
  rw [roundVolume,hEmb.comap_apply]
  exact (isometry_subtypeVal.euclideanHausdorffMeasure_image s)

private def roundSphereIsometry (e:F≃ₗᵢ[ℝ] F):S≃ᵢS where
  toEquiv:= {
    toFun:=sphereIsometryMap e
    invFun:=sphereIsometryMap e.symm
    left_inv:=fun x=>Subtype.ext (e.symm_apply_apply (x:F))
    right_inv:=fun x=>Subtype.ext (e.apply_symm_apply (x:F)) }
  isometry_toFun:=Isometry.of_dist_eq fun x y=>e.dist_map _ _

theorem measurePreserving_roundVolume (e:F≃ₗᵢ[ℝ] F):
    MeasurePreserving (sphereIsometryMap e) (roundVolume n) (roundVolume n):=by
  rw [roundVolume_eq_euclideanHausdorff]
  exact (roundSphereIsometry e).measurePreserving_euclideanHausdorffMeasure _

def roundProbability (n:ℕ):Measure (RoundSphere n):=(roundVolume n univ)⁻¹ • roundVolume n

instance roundProbability_isProbability : IsProbabilityMeasure (roundProbability n) where
  measure_univ:=by
    have h0:roundVolume n univ≠0:=by
      intro h
      have hP:=roundVolume_mass_pos n
      simp [Measure.real,h] at hP
    rw [roundProbability,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

private instance roundUnitaryAction:MulAction (orthogonalStabilizer (0:F)) S where
  smul U:=sphereIsometryMap (Unitary.linearIsometryEquiv U.1)
  one_smul x:=Subtype.ext rfl
  mul_smul U V x:=Subtype.ext rfl

theorem sphericalProbability_eq_roundProbability (y:S) {w:F}
    (hw:‖w‖=1) (hyw:⟪(y:F),w⟫_ℝ=0):
    sphericalProbability F=roundProbability n:=by
  let G:=orthogonalStabilizer (0:F)
  let μ:=compactHaarProbability G
  haveI : IsMulRightInvariant μ := orthogonalStabilizer_haar_rightInvariant (0:F) μ
  have hEval:Measurable (fun g:G=>g•y):=measurable_rotationEvaluation y
  have hAction:Measurable (fun p:G×S=>p.1•p.2):=
    ((((isometry_stabilizerValue (0:F)).continuous.comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).measurable
  have hInv (g:G):MeasurePreserving (fun x:S=>g•x) (roundProbability n) (roundProbability n):=
    (measurePreserving_roundVolume (Unitary.linearIsometryEquiv g.1)).smul_measure _
  have hTrans (x:S):∃ g:G,g•y=x:=
    ⟨sphericalRotationRepresentative y w x,rotationEvaluation_sphericalRotationRepresentative y hw hyw x⟩
  have h1 := invariant_probability_eq_orbit_pushforward y (μ:=μ) hEval hAction hInv hTrans
  have h2 := rotationEvaluation_haar_map y hw hyw (μ:=μ)
  exact h2.symm.trans h1.symm

theorem sphericalProbability_eq_roundProbability_all (n:ℕ):
    sphericalProbability (LocalAmbient n)=roundProbability n:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let y:RoundSphere n:=⟨b 0,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  exact sphericalProbability_eq_roundProbability y (b.orthonormal.1 1) (b.orthonormal.2 Fin.zero_ne_one)

/-- Scalar ambient integrals use the exact original Hausdorff sphere volume,
up to the explicitly fixed positive normalizer. -/
theorem integral_roundProbability_ambient (f:F→ℝ) (hf:Measurable f):
    (∫ q:S,f q ∂sphericalProbability F)=
      ((roundVolume n).real univ)⁻¹ * (∫ q,f q ∂YauGap.Harmonic.sphereVolume n) := by
  rw [sphericalProbability_eq_roundProbability_all,roundProbability,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,←map_roundVolume,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  rfl

end YauGap.Rotation
