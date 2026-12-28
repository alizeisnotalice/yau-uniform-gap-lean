module

public import YauGap.Limit.RescaledSphere
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Regularity of the spherical charts used for the blow-up -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Set
open scoped ContDiff InnerProductSpace Topology

variable {n m : ℕ}

/-- The smooth inverse on the image of the spherical chart, defined as
an ambient function even off that image. -/
def sphericalCoordinateInverse (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) (q : YauGap.E m) : YauGap.E n :=
  ContinuousLinearMap.adjoint A.toContinuousLinearMap (stereoToFun (-p) q : YauGap.E m)

theorem sphericalCoordinateInverse_leftInverse {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) :
    Function.LeftInverse (sphericalCoordinateInverse p A) (sphericalCoordinateChart p A) := by
  intro x
  let U := (ℝ ∙ (-p))ᗮ
  have horth : A x ∈ U := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right,
      real_inner_comm p (A x), hA, neg_zero]
  let u : U := ⟨A x, horth⟩
  have h : stereoToFun (-p) (sphericalCoordinateChart p A x) = u :=
    stereo_right_inv (v := -p) (by simp [hp]) u
  rw [sphericalCoordinateInverse, h]
  change ContinuousLinearMap.adjoint A.toContinuousLinearMap (A x) = x
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact A.inner_map_map v x

theorem contDiffAt_sphericalCoordinateInverse_image {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) (x : YauGap.E n) :
    ContDiffAt ℝ ∞ (sphericalCoordinateInverse p A) (sphericalCoordinateChart p A x) := by
  let Y := sphericalCoordinateChart p A
  let U := (ℝ ∙ (-p))ᗮ
  let L : U →L[ℝ] YauGap.E n := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp U.subtypeL
  have hanti : ⟪-p, Y x⟫_ℝ = (‖x‖ ^ 2 - 4) / (‖x‖ ^ 2 + 4) := by
    simp [Y, sphericalCoordinateChart, stereoInvFunAux_apply, real_inner_smul_right,
      inner_add_right, hA, hp, div_eq_mul_inv, mul_comm]
  have hne : innerSL ℝ (-p) (Y x) ≠ 1 := by
    rw [innerSL_apply_apply, hanti]
    have hd : 0 < ‖x‖ ^ 2 + 4 := by positivity
    exact ne_of_lt ((div_lt_one hd).mpr (by linarith))
  have hO : IsOpen {z : YauGap.E m | innerSL ℝ (-p) z ≠ (1 : ℝ)} :=
    isClosed_eq (innerSL ℝ (-p)).continuous continuous_const |>.isOpen_compl
  have hS : ContDiffAt ℝ ∞ (stereoToFun (-p)) (Y x) :=
    (contDiffOn_stereoToFun (v := -p) (n := ∞)).contDiffAt (hO.mem_nhds hne)
  exact L.contDiff.contDiffAt.comp _ hS

/-- The original embedded sphere is covered near the center by a regular
inverse stereographic chart once an orthonormal tangent frame is fixed.
The regularity statement also applies to an orthogonal restriction. -/
theorem regular_sphericalCoordinateChart {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) :
    Area.Regular univ (sphericalCoordinateChart p A) := by
  let Y := sphericalCoordinateChart p A
  let G := sphericalCoordinateInverse p A
  have hY := contDiff_sphericalCoordinateChart p A
  have hG : Function.LeftInverse G Y := sphericalCoordinateInverse_leftInverse hp hA
  refine ⟨isOpen_univ, hY.contDiffOn, ?_, hG.injective.injOn⟩
  intro x _
  have hGd : DifferentiableAt ℝ G (Y x) :=
    (contDiffAt_sphericalCoordinateInverse_image hp hA x).differentiableAt (by simp)
  have hl : G ∘ Y = id := funext hG
  have hdiff := fderiv_comp x hGd (hY.differentiable (by simp) x)
  rw [hl, fderiv_id] at hdiff
  have hleft : Function.LeftInverse (fderiv ℝ G (Y x)) (fderiv ℝ Y x) := by
    intro v
    have hh := congrArg (fun L' : YauGap.E n →L[ℝ] YauGap.E n => L' v) hdiff
    exact hh.symm
  exact hleft.injective

end YauGap.Limit
