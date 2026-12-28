module

public import YauGap.Geometry.ReillySphereField

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- An orthonormal frame at a unit sphere point, with the position vector first. -/
theorem exists_position_orthonormalFrame {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    ∃ e : Fin (n + 1) → LocalAmbient n, Orthonormal ℝ (Fin.cons q e) := by
  let T := sphereTangentPlane q
  have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hT : Module.finrank ℝ T = n + 1 := by
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    simp [h] at hq
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr hT)
  let e (i : Fin (n + 1)) : LocalAmbient n := b i
  refine ⟨e, ?_⟩
  change Orthonormal ℝ (Matrix.vecCons q e)
  refine orthonormal_vecCons_iff.mpr ⟨hq, ?_, b.orthonormal⟩
  intro i
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property

/-- The spherical gradient of a radially constant extension has divergence equal
to its Euclidean Laplacian at sphere points. -/
theorem sphereDivergence_sphereProjectedGradient_of_radial
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hf : ContDiffAt ℝ 2 f q) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    sphereDivergence (sphereProjectedGradient f) q = Laplacian.laplacian f q := by
  obtain ⟨e, he⟩ := exists_position_orthonormalFrame hq
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk _ _
  rw [sphereDivergence_eq_frame (sphereProjectedGradient f) he,
    sphereDivergenceInFrame_gradient e hf he]
  have h0 : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = (0 : ℝ) * f y :=
    hE.mono fun _ hy => by rw [zero_mul, hy]
  rw [sphericalFrameLaplacian_eq_of_euler e hf 0 h0]
  change frameLaplacian eFull f q - _ * fderiv ℝ f q q = _
  rw [hE.self_of_nhds, mul_zero, sub_zero, ← hB, frameLaplacian_eq_laplacian_at B hf]

/-- The Green energy vector field of a scalar function on the sphere. -/
def sphereGreenField (f : LocalAmbient n → ℝ) (q : LocalAmbient n) : LocalAmbient n :=
  f q • sphereProjectedGradient f q

/-- The divergence of `f ∇_S f` is the squared gradient plus `f Δ_S f`. -/
theorem sphereDivergence_sphereGreenField {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hq : ‖q‖ = 1) (hf : ContDiffAt ℝ ∞ f q) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    sphereDivergence (sphereGreenField f) q = f q * Laplacian.laplacian f q + ‖gradient f q‖ ^ 2 := by
  have hG := (contDiffAt_sphereProjectedGradient_of_contDiffAt hf).differentiableAt (by simp)
  change sphereDivergence (fun y => f y • sphereProjectedGradient f y) q = _
  rw [sphereDivergence_smul hG (hf.differentiableAt (by simp))
    ((real_inner_comm _ _).trans (inner_sphereProjectedGradient_position hq)),
    sphereDivergence_sphereProjectedGradient_of_radial hq (hf.of_le (by simp)) hE,
    sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero hE.self_of_nhds,
    ← inner_gradient_left, real_inner_self_eq_norm_sq]

theorem inner_sphereGreenField_eq_normalDerivative
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (hν : ν x ∈ sphericalNormalSpace X x) :
    ⟪sphereGreenField f (X x), ν x⟫_ℝ = f (X x) * normalDerivative X ν f x := by
  have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hν.2
  rw [sphereGreenField, real_inner_smul_left]
  exact congrArg (fun r : ℝ => f (X x) * r) (inner_roundGradient_of_tangent f horth)

end

end YauGap.Geometry
