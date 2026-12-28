module

public import YauGap.Limit.RescaledSphereFrame

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry

variable {d n : ℕ}

/-- An orthonormal frame onto the full tangent plane at the center of blow-up. -/
theorem exists_sphericalCoordinateIsometry {p : E (n + 2)} (hp : ‖p‖ = 1) :
    ∃ A : E (n + 1) →ₗᵢ[ℝ] E (n + 2), (∀ x, ⟪p, A x⟫_ℝ = 0) ∧
      ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val := by
  let U := (ℝ ∙ (-p))ᗮ
  let : Fact (Module.finrank ℝ (E (n + 2)) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hp₀ : -p ≠ 0 := by
    intro hp₀
    have h := congrArg norm hp₀
    simp [hp] at h
  have hdim : Module.finrank ℝ U = n + 1 :=
    Submodule.finrank_orthogonal_span_singleton hp₀
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hdim)
  let A := U.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨A, ?_, fun z => ⟨b.repr z, congrArg Subtype.val (b.repr.symm_apply_apply z)⟩⟩
  intro x
  have hf := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm x).property
  change ⟪-p, A x⟫_ℝ = 0 at hf
  simpa only [inner_neg_left, neg_eq_zero] using hf

/-- The ambient open set of the inverse stereographic map. -/
def sphericalCoordinateDomain (p : E (n + 2)) : Set (E (n + 2)) :=
  {q | innerSL ℝ (-p) q ≠ 1}

theorem isOpen_sphericalCoordinateDomain (p : E (n + 2)) :
    IsOpen (sphericalCoordinateDomain p) :=
  (isClosed_eq (innerSL ℝ (-p)).continuous continuous_const).isOpen_compl

theorem sphericalCoordinateChart_mem_domain {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E d →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) (x : E d) :
    sphericalCoordinateChart p A x ∈ sphericalCoordinateDomain p := by
  have hc : ⟪-p, sphericalCoordinateChart p A x⟫_ℝ = (‖x‖ ^ 2 - 4) / (‖x‖ ^ 2 + 4) := by
    simp [sphericalCoordinateChart, stereoInvFunAux_apply, real_inner_smul_right,
      inner_add_right, hA, hp, div_eq_mul_inv, mul_comm]
  change innerSL ℝ (-p) (sphericalCoordinateChart p A x) ≠ 1
  rw [innerSL_apply_apply, hc]
  exact ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith))

theorem contDiffOn_sphericalCoordinateInverse (p : E (n + 2))
    (A : E d →ₗᵢ[ℝ] E (n + 2)) :
    ContDiffOn ℝ ∞ (sphericalCoordinateInverse p A) (sphericalCoordinateDomain p) := by
  let U := (ℝ ∙ (-p))ᗮ
  let L : U →L[ℝ] E d := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp U.subtypeL
  exact L.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (v := -p) (n := ∞))

theorem measurable_sphericalCoordinateInverse (p : E (n + 2)) (A : E d →ₗᵢ[ℝ] E (n + 2)) :
    Measurable (sphericalCoordinateInverse p A) := by
  have hi : Measurable (fun q : E (n + 2) => innerSL ℝ (-p) q) := (innerSL ℝ (-p)).continuous.measurable
  have hS : Measurable (stereoToFun (-p)) := by
    change Measurable (fun q : E (n + 2) =>
      (2 / (1 - innerSL ℝ (-p) q)) • (ℝ ∙ (-p))ᗮ.orthogonalProjectionOnto q)
    exact (measurable_const.div (measurable_const.sub hi)).smul
      ((ℝ ∙ (-p))ᗮ.orthogonalProjectionOnto.continuous.measurable)
  have hL := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).continuous.measurable
  exact hL.comp (measurable_subtypeVal.comp hS)

theorem sphericalCoordinateChart_inverse_of_mem_domain {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E d →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val)
    {q : E (n + 2)} (hq : ‖q‖ = 1) (hqO : q ∈ sphericalCoordinateDomain p) :
    sphericalCoordinateChart p A (sphericalCoordinateInverse p A q) = q := by
  obtain ⟨x, hx⟩ := honto (stereoToFun (-p) q)
  have hq' : q ≠ -p := by
    intro h
    rw [h] at hqO
    apply hqO
    simp [hp]
  let q₀ : sphere (0 : E (n + 2)) 1 := ⟨q, mem_sphere_zero_iff_norm.mpr hq⟩
  have hSt := congrArg Subtype.val (stereo_left_inv (v := -p) (by simpa using hp) (x := q₀) hq')
  change stereoInvFunAux (-p) (stereoToFun (-p) q : E (n + 2)) = q at hSt
  have hY : sphericalCoordinateChart p A x = q := by
    change stereoInvFunAux (-p) (A x) = q
    rw [hx]
    exact hSt
  rw [← hY, sphericalCoordinateInverse_leftInverse hp hA]

/-- The tangent field is smooth throughout the open region of the ambient inverse. -/
theorem contDiffOn_sphericalCoordinateFrame (p : E (n + 2))
    (A : E d →ₗᵢ[ℝ] E (n + 2)) (v : E d) :
    ContDiffOn ℝ ∞ (sphericalCoordinateFrame p A v) (sphericalCoordinateDomain p) := by
  have hD := (contDiff_sphericalCoordinateChart p A).fderiv_right (m := ∞) (by simp)
  have hV := ((hD.clm_apply (contDiff_const (c := v))).comp_contDiffOn
    (contDiffOn_sphericalCoordinateInverse p A))
  exact hV.sub ((hV.inner ℝ contDiffOn_id).smul contDiffOn_id)

end YauGap.Limit
