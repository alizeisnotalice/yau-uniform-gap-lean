module

public import YauGap.Rotation.ExponentialUniformKernel

@[expose] public section

open MeasureTheory Metric NormedSpace Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local notation "S" => sphere (0 : F) 1
local notation "G" => orthogonalStabilizer (0 : F)

/-- The spherical distance between two unit vectors. -/
def sphericalRotationDistance (y x : S) : ℝ := Real.arccos ⟪(y : F), (x : F)⟫_ℝ

/-- Use the central great-circle direction away from the diagonal and antipode, and
a prescribed unit tangent on those two exceptional inputs. -/
def sphericalPlaneDirection (y : S) (v : F) (x : S) : F := by
  classical
  exact if (x : F) = (y : F) ∨ (x : F) = -(y : F) then v
    else ‖perpComponent (y : F) (x : F)‖⁻¹ • perpComponent (y : F) (x : F)

omit [FiniteDimensional ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] in
theorem sphericalPlaneDirection_unit_tangent (y : S) {v : F} (hv : ‖v‖ = 1)
    (hyv : ⟪(y : F), v⟫_ℝ = 0) (x : S) :
    ‖sphericalPlaneDirection y v x‖ = 1 ∧ ⟪(y : F), sphericalPlaneDirection y v x⟫_ℝ = 0 := by
  classical
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hx : ‖(x : F)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  by_cases h : (x : F) = (y : F) ∨ (x : F) = -(y : F)
  · simpa only [sphericalPlaneDirection, ite_eq_left h] using And.intro hv hyv
  let c := ⟪(y : F), (x : F)⟫_ℝ
  let W := perpComponent (y : F) (x : F)
  have hc₁ : -1 < c := by
    have hxy : (x : F) + (y : F) ≠ 0 :=
      fun hn ↦ h (Or.inr (eq_neg_of_add_eq_zero_left hn))
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hxy)
    rw [norm_add_sq_real, hx, hy, one_pow, real_inner_comm (y : F) (x : F)] at hp
    change 0 < 1 + 2 * c + 1 at hp
    linarith
  have hc₂ : c < 1 := by
    have hxy : (x : F) - (y : F) ≠ 0 := sub_ne_zero.mpr (fun hn ↦ h (Or.inl hn))
    have hp := sq_pos_of_pos (norm_pos_iff.mpr hxy)
    rw [norm_sub_sq_real, hx, hy, one_pow, real_inner_comm (y : F) (x : F)] at hp
    change 0 < 1 - 2 * c + 1 at hp
    linarith
  have hW₂ : ‖W‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_perpComponent_sq hy, hx, one_pow, real_inner_comm]
  have hWpos : 0 < ‖W‖ := by
    have hp := mul_pos (sub_pos.mpr hc₂) (show 0 < 1 + c by linarith)
    have hpos : 0 < ‖W‖ ^ 2 := by nlinarith only [hW₂, hp]
    exact lt_of_le_of_ne (norm_nonneg W) (fun hn ↦ by rw [← hn] at hpos; norm_num at hpos)
  have hyW : ⟪(y : F), W⟫_ℝ = 0 := by
    change ⟪(y : F), (x : F) - ⟪(x : F), (y : F)⟫_ℝ • (y : F)⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy, one_pow,
      mul_one, real_inner_comm (y : F) (x : F), sub_self]
  rw [sphericalPlaneDirection, ite_eq_right h]
  change ‖‖W‖⁻¹ • W‖ = 1 ∧ ⟪(y : F), ‖W‖⁻¹ • W⟫_ℝ = 0
  constructor
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hWpos.le, inv_mul_cancel₀ hWpos.ne']
  · rw [real_inner_smul_right, hyW, mul_zero]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The globally measurable representative is the central planar rotation in each
of the spherical fibers. -/
theorem sphericalRotationRepresentative_eq_planeRotation (y : S) (v : F) (x : S) :
    sphericalRotationRepresentative y v x =
      planeRotation (y : F) (sphericalPlaneDirection y v x) (sphericalRotationDistance y x) := by
  classical
  apply (isometry_stabilizerValue (0 : F)).injective
  change exp (sphereRepresentativeGenerator (y : F) v (x : F)) =
    exp (sphericalRotationDistance y x • planarGenerator (y : F) (sphericalPlaneDirection y v x))
  rw [sphereRepresentativeGenerator, sphericalRotationDistance, sphericalPlaneDirection]
  by_cases hneg : (x : F) = -(y : F)
  · have hy := mem_sphere_zero_iff_norm.mp y.property
    rw [ite_eq_left hneg, ite_eq_left (Or.inr hneg), hneg, inner_neg_right,
      real_inner_self_eq_norm_sq, hy, one_pow, Real.arccos_neg_one]
  by_cases heq : (x : F) = (y : F)
  · have hy := mem_sphere_zero_iff_norm.mp y.property
    rw [ite_eq_right hneg, ite_eq_left (Or.inl heq), heq, real_inner_self_eq_norm_sq, hy, one_pow,
      Real.arccos_one, zero_smul, zero_smul]
  · rw [ite_eq_right hneg, ite_eq_right (not_or.mpr ⟨heq, hneg⟩)]

/-- The actual fiber obtained by restricting the Haar disintegration to the
short-rotation ball. -/
def sphericalShortFiber (y : S) (v : F) (t : ℝ) (x : S) : Set (orthogonalStabilizer (y : F)) :=
  (fun U ↦ sphericalRotationRepresentative y v x * stabilizerInclusion (y : F) U) ⁻¹'
    shortRotationBall F t

omit [MeasurableSpace F] [BorelSpace F] in
theorem sphericalShortFiber_eq (y : S) (v : F) (t : ℝ) (x : S) :
    sphericalShortFiber y v t x =
      shortFiberSection (y : F) (sphericalPlaneDirection y v x) t (sphericalRotationDistance y x) := by
  rw [sphericalShortFiber, sphericalRotationRepresentative_eq_planeRotation]
  rfl

/-- The scalar kernel of the short Haar average on the actual round sphere. -/
def sphericalShortHaarKernel (μ : Measure G) {y : S} (ν : Measure (orthogonalStabilizer (y : F)))
    (v : F) (t : ℝ) (x : S) : ℝ :=
  (ν (sphericalShortFiber y v t x)).toReal / (μ (shortRotationBall F t)).toReal

/-- The angular conditional average in actual group coordinates. -/
def sphericalShortHaarAngle {y : S} (ν : Measure (orthogonalStabilizer (y : F)))
    (v : F) (t : ℝ) (x : S) (u z : F) : ℝ :=
  (∫ U in sphericalShortFiber y v t x,
    (1 - ⟪u, stabilizerValue 0
      (sphericalRotationRepresentative y v x * stabilizerInclusion (y : F) U) z⟫_ℝ ^ 2) ∂ν) /
      (ν (sphericalShortFiber y v t x)).toReal

/-- The target normal transported back by the inverse central rotation. -/
def transportTargetNormal (y : S) (v : F) (x : S) (u : F) : F :=
  (star (stabilizerValue 0 (sphericalRotationRepresentative y v x))) u

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem norm_transportTargetNormal (y : S) (v : F) (x : S) (u : F) :
    ‖transportTargetNormal y v x u‖ = ‖u‖ := by
  let R := sphericalRotationRepresentative y v x
  change ‖(star (stabilizerValue 0 R)) u‖ = ‖u‖
  exact ContinuousLinearMap.norm_map_of_mem_unitary (R.1⁻¹).property u

omit [MeasurableSpace F] [BorelSpace F] in
theorem sphericalShortHaarAngle_eq {y : S} (ν : Measure (orthogonalStabilizer (y : F)))
    (v : F) (t : ℝ) (x : S) (u z : F) :
    sphericalShortHaarAngle ν v t x u z =
      shortHaarAngularAverage ν (sphericalPlaneDirection y v x) t (sphericalRotationDistance y x)
        (transportTargetNormal y v x u) z := by
  unfold sphericalShortHaarAngle shortHaarAngularAverage
  rw [sphericalShortFiber_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with U
  let R := stabilizerValue 0 (sphericalRotationRepresentative y v x)
  change 1 - ⟪u, R (stabilizerValue (y : F) U z)⟫_ℝ ^ 2 =
    1 - ⟪(star R) u, stabilizerValue (y : F) U z⟫_ℝ ^ 2
  exact congrArg (fun a : ℝ ↦ 1 - a ^ 2)
    (ContinuousLinearMap.adjoint_inner_left R (stabilizerValue (y : F) U z) u).symm

/-- The short group-ball average pushes forward to a density on the sphere whose
unnormalized value is exactly the stabilizer-section mass. -/
theorem lintegral_rotationEvaluation_short [Nontrivial F] (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν : Measure (orthogonalStabilizer (y : F))} [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] {t : ℝ} (hB : MeasurableSet (shortRotationBall F t))
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U in shortRotationBall F t, f (rotationEvaluation y U) ∂μ) =
      ∫⁻ x : S, f x * ν (sphericalShortFiber y v t x) ∂sphericalProbability F := by
  have h := lintegral_short_rotation_haar y hv hyv (μ := μ) (ν := ν)
    (hf.comp (measurable_rotationEvaluation y)) hB
  simp only [Function.comp_apply] at h
  rw [h]
  apply lintegral_congr
  intro x
  have he (U : orthogonalStabilizer (y : F)) :
      rotationEvaluation y (sphericalRotationRepresentative y v x * stabilizerInclusion (y : F) U) = x := by
    apply Subtype.ext
    change stabilizerValue 0 (sphericalRotationRepresentative y v x) (stabilizerValue (y : F) U y) = x
    rw [show stabilizerValue (y : F) U y = y from U.property]
    exact congrArg Subtype.val (rotationEvaluation_sphericalRotationRepresentative y hv hyv x)
  change (∫⁻ U in sphericalShortFiber y v t x, f
    (rotationEvaluation y (sphericalRotationRepresentative y v x * stabilizerInclusion (y : F) U)) ∂ν) = _
  simp only [he, setLIntegral_const]

/-- The normalized short group-ball law uses the scalar spherical kernel as its
density with respect to the round probability measure. -/
theorem lintegral_sphericalShortHaarKernel [Nontrivial F] (y : S) {v : F}
    (hv : ‖v‖ = 1) (hyv : ⟪(y : F), v⟫_ℝ = 0)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν : Measure (orthogonalStabilizer (y : F))} [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] {t : ℝ} (hB : MeasurableSet (shortRotationBall F t))
    (hBt : μ (shortRotationBall F t) ≠ 0) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U in shortRotationBall F t, f (rotationEvaluation y U) ∂μ) / μ (shortRotationBall F t) =
      ∫⁻ x : S, f x * ENNReal.ofReal (sphericalShortHaarKernel μ ν v t x) ∂sphericalProbability F := by
  rw [lintegral_rotationEvaluation_short y hv hyv (ν := ν) hB hf, div_eq_mul_inv]
  rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hBt)]
  apply lintegral_congr
  intro x
  rw [sphericalShortHaarKernel, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top ν _) hBt), div_eq_mul_inv, mul_assoc]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The transported target normal has the same pairing with a source tangent
as the target normal paired with its planar parallel transport. -/
theorem inner_transportTargetNormal (y : S) {v : F} (hv : ‖v‖ = 1)
    (hyv : ⟪(y : F), v⟫_ℝ = 0) (x : S) (u : F) {z : F} (hyz : ⟪(y : F), z⟫_ℝ = 0) :
    ⟪transportTargetNormal y v x u, z⟫_ℝ = ⟪u, planarTransport (y : F)
      (sphericalPlaneDirection y v x) z (sphericalRotationDistance y x)⟫_ℝ := by
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  obtain ⟨hw, hyw⟩ := sphericalPlaneDirection_unit_tangent y hv hyv x
  unfold transportTargetNormal
  rw [sphericalRotationRepresentative_eq_planeRotation]
  let R := exp (sphericalRotationDistance y x • planarGenerator (y : F) (sphericalPlaneDirection y v x))
  change ⟪(star R) u, z⟫_ℝ = _
  rw [show star R = R.adjoint from rfl, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun Z : F ↦ ⟪u, Z⟫_ℝ)
    (exp_planarGenerator_eq_planarTransport hy hw hyw hyz (sphericalRotationDistance y x))


/-- Scalar and angular bounds for the actual short-rotation averaging kernel on the
round sphere. The angular term uses parallel transport along the central geodesic.
The constants are chosen once for each dimension. -/
theorem sphericalShortHaarKernel_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ cK CK cA CA : ℝ, 0 < δ ∧ 0 < cK ∧ 0 < CK ∧ 0 < cA ∧ 0 < CA ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [CompleteSpace F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (_b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y x : sphere (0 : F) 1)
        {v : F}, ‖v‖ = 1 → ⟪(y : F), v⟫_ℝ = 0 →
        ∀ {μ : Measure (orthogonalStabilizer (0 : F))}
          [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν : Measure (orthogonalStabilizer (y : F))}
          [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] {t : ℝ}, 0 < t → t < δ →
          let l := sphericalRotationDistance y x
          let W := edgeWeight n (l / t) / t ^ (n + 1)
          let K := sphericalShortHaarKernel μ ν v t x
          cK * W ≤ K ∧ K ≤ CK * W ∧
          (l < t → ∀ (u z : F), ‖u‖ = 1 → ‖z‖ = 1 → ⟪(y : F), z⟫_ℝ = 0 →
            let θsq := 1 - ⟪u, planarTransport (y : F) (sphericalPlaneDirection y v x) z l⟫_ℝ ^ 2
            let V := θsq + t ^ 2 * (1 - l / t)
            let M := sphericalShortHaarAngle ν v t x u z
            cA * V ≤ M ∧ M ≤ CA * V) := by
  obtain ⟨δ, cK, CK, cA, CA, hd, hcK, hCK, hcA, hCA, h⟩ := shortHaarKernel_uniform n hn
  refine ⟨δ, cK, CK, cA, CA, hd, hcK, hCK, hcA, hCA, ?_⟩
  intro F _ _ _ _ _ _ b y x v hv hyv μ _ _ ν _ _ t ht htd
  have hy := mem_sphere_zero_iff_norm.mp y.property
  obtain ⟨hw, hyw⟩ := sphericalPlaneDirection_unit_tangent y hv hyv x
  have hl : 0 ≤ sphericalRotationDistance y x := Real.arccos_nonneg _
  have hlπ : sphericalRotationDistance y x ≤ Real.pi := Real.arccos_le_pi _
  have hs := h b hy hw hyw (μ := μ) (ν := ν) ht htd hl hlπ
  dsimp only
  rw [sphericalShortHaarKernel, sphericalShortFiber_eq]
  refine ⟨hs.1, hs.2.1, fun hlt u z hu hz hyz ↦ ?_⟩
  rw [sphericalShortHaarAngle_eq, ← inner_transportTargetNormal y hv hyv x u hyz]
  exact hs.2.2 hlt (transportTargetNormal y v x u) z
    ((norm_transportTargetNormal y v x u).trans hu) hz (by rwa [real_inner_comm])


omit [FiniteDimensional ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] in
/-- The reference tangent for the globally measurable representative exists at
every base point in the dimensions of the theorem. -/
theorem exists_referenceSphericalTangent (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : S) :
    ∃ v : F, ‖v‖ = 1 ∧ ⟪(y : F), v⟫_ℝ = 0 := by
  let E := (ℝ ∙ (b 0 - (y : F)))ᗮ.reflection
  have h : E (b 0) = (y : F) := Submodule.reflection_sub (by
    rw [b.orthonormal.1 0, mem_sphere_zero_iff_norm.mp y.property])
  refine ⟨E (b 1), (E.norm_map (b 1)).trans (b.orthonormal.1 1), ?_⟩
  rw [← h, E.inner_map_map]
  exact b.orthonormal.2 Fin.zero_ne_one

end

end YauGap.Rotation
