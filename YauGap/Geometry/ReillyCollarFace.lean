module

public import YauGap.Geometry.ReillyNormalStrip
public import YauGap.Geometry.ReillyFaceGeometry

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- Express the spherical normal strip in a Euclidean box with normal coordinate `i`. -/
def euclideanSphericalNormalStrip (X ν : LocalModel n → LocalAmbient n) (i : Fin (n + 1)) :
    LocalModel (n + 1) → LocalAmbient n :=
  sphericalNormalStrip X ν ∘ coordinateFaceSplit i

theorem euclideanSphericalNormalStrip_zero (X ν : LocalModel n → LocalAmbient n)
    (i : Fin (n + 1)) (x : LocalModel n) :
    euclideanSphericalNormalStrip X ν i (coordinateFaceLift i 0 x) = X x := by
  rw [euclideanSphericalNormalStrip, Function.comp_apply, coordinateFaceSplit_coordinateFaceLift,
    sphericalNormalStrip_zero]

theorem fderiv_euclideanSphericalNormalStrip_zero
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 1 X x) (hν : ContDiffAt ℝ 1 ν x)
    (i : Fin (n + 1)) (w : LocalModel (n + 1)) :
    fderiv ℝ (euclideanSphericalNormalStrip X ν i) (coordinateFaceLift i 0 x) w =
      fderiv ℝ X x (coordinateFaceSplit i w).1 + w i • ν x := by
  let p := coordinateFaceLift i 0 x
  have hsplit : coordinateFaceSplit i p = (x, 0) := coordinateFaceSplit_coordinateFaceLift i 0 x
  have hF : DifferentiableAt ℝ (sphericalNormalStrip X ν) (coordinateFaceSplit i p) := by
    rw [hsplit]
    exact (contDiffAt_sphericalNormalStrip hX hν).differentiableAt_one
  have hD : HasFDerivAt (coordinateFaceSplit i) (coordinateFaceSplit i).toContinuousLinearMap p :=
    (coordinateFaceSplit i).hasFDerivAt
  rw [euclideanSphericalNormalStrip, fderiv_comp p hF hD.differentiableAt, hD.fderiv,
    ContinuousLinearMap.comp_apply, hsplit]
  change fderiv ℝ (sphericalNormalStrip X ν) (x, 0) (coordinateFaceSplit i w) = _
  rw [fderiv_sphericalNormalStrip_zero hX.differentiableAt_one hν.differentiableAt_one,
    coordinateFaceSplit_apply_snd]

/-- The increasing-coordinate unit conormal of the zero face of a spherical normal strip
is the given spherical normal. Its negative is the outward normal of the positive half-strip. -/
theorem chartUpperFaceNormal_euclideanSphericalNormalStrip_zero
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 1 X x) (hν : ContDiffAt ℝ 1 ν x)
    (himm : Injective (fderiv ℝ X x)) (hνnorm : ‖ν x‖ = 1)
    (hνmem : ν x ∈ sphericalNormalSpace X x) (i : Fin (n + 1)) :
    chartUpperFaceNormal (euclideanSphericalNormalStrip X ν i) (coordinateFaceLift i 0 x) i =
      ν x := by
  have hdiff := fderiv_euclideanSphericalNormalStrip_zero hX hν i
  have hInj : Injective (fderiv ℝ (euclideanSphericalNormalStrip X ν i)
      (coordinateFaceLift i 0 x)) := by
    intro v w hEq
    apply (coordinateFaceSplit i).injective
    apply fderiv_sphericalNormalStrip_zero_injective
      hX.differentiableAt_one hν.differentiableAt_one himm hνnorm hνmem
    simpa only [fderiv_sphericalNormalStrip_zero hX.differentiableAt_one hν.differentiableAt_one,
      coordinateFaceSplit_apply_snd, ← hdiff] using hEq
  have hs : coordinateFaceSplit i (coordinateFaceLift i 1 0) = (0, 1) :=
    coordinateFaceSplit_coordinateFaceLift i 1 0
  have hs' : coordinateFaceLift i 1 (0 : LocalModel n) i = 1 := by
    rw [coordinateFaceLift_eq_insertNth]
    change i.insertNth (α := fun _ => ℝ) 1 (fun j => (0 : LocalModel n) j) i = 1
    simp only [Fin.insertNth_apply_same]
  have hmem : ν x ∈ LinearMap.range
      (fderiv ℝ (euclideanSphericalNormalStrip X ν i) (coordinateFaceLift i 0 x)).toLinearMap := by
    refine ⟨coordinateFaceLift i 1 0, ?_⟩
    change fderiv ℝ (euclideanSphericalNormalStrip X ν i) _ _ = _
    rw [hdiff, hs, hs']
    simp
  symm
  apply eq_chartUpperFaceNormal_of_inner hInj i hmem hνnorm
  intro w
  have horth : ⟪fderiv ℝ X x (coordinateFaceSplit i w).1, ν x⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans ((Submodule.mem_orthogonal' _ _).mp hνmem.1 _ ⟨_, rfl⟩)
  rw [hdiff, inner_add_left, real_inner_smul_left, horth, real_inner_self_eq_norm_sq, hνnorm]
  simp

end

end YauGap.Geometry
