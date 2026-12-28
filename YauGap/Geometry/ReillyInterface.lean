module

public import YauGap.Geometry.ReillyDivergence
public import YauGap.Geometry.ReillyFlux
public import YauGap.Geometry.ReillyTrace

@[expose] public section

open scoped BigOperators InnerProductSpace Topology
open Filter Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

private theorem roundHessian_symm {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) (u v : LocalAmbient n) :
    roundHessian f q u v = roundHessian f q v u := by
  have h := hf.isSymmSndFDerivAt (by simp) u v
  unfold roundHessian
  rw [h, real_inner_comm u v]

/-- The spherical Hessian of an ambient extension as an ambient bilinear form. -/
def roundHessianForm {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) : LocalAmbient n →ₗ[ℝ] LocalAmbient n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (roundHessian f q)
    (roundHessian_add_left f q)
    (fun c u v => roundHessian_smul_left f q u v c)
    (fun u v w => by
      rw [roundHessian_symm hf u (v + w), roundHessian_add_left,
        roundHessian_symm hf v u, roundHessian_symm hf w u])
    (fun c u v => by
      rw [roundHessian_symm hf u (c • v), roundHessian_smul_left, roundHessian_symm hf v u]
      rfl)

/-- An adapted tangent frame contains the chosen unit normal followed by the tangential
orthonormal basis of the hypersurface. -/
def adaptedSphereFrame {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (ν : LocalAmbient n)
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)) :
    Fin (n + 1) → LocalAmbient n :=
  Fin.cons ν (fun a => (b a : LocalAmbient n))

theorem orthonormal_adaptedSphereFrame
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n} {ν : LocalAmbient n}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (hνnorm : ‖ν‖ = 1) (hν : ν ∈ sphericalNormalSpace X x)
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)) :
    Orthonormal ℝ (Fin.cons (X x) (adaptedSphereFrame ν b)) := by
  have hb : Orthonormal ℝ (fun a => (b a : LocalAmbient n)) := b.orthonormal
  have hv : Orthonormal ℝ (adaptedSphereFrame ν b) := by
    change Orthonormal ℝ (Matrix.vecCons ν (fun a => (b a : LocalAmbient n)))
    apply orthonormal_vecCons_iff.mpr
    exact ⟨hνnorm, fun a => (Submodule.mem_orthogonal' _ _).mp hν.1 _ (b a).property, hb⟩
  change Orthonormal ℝ (Matrix.vecCons (X x) (adaptedSphereFrame ν b))
  apply orthonormal_vecCons_iff.mpr
  refine ⟨hs.self_of_nhds, ?_, hv⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hν.2
  · obtain ⟨u, hu⟩ := (b j).property
    change ⟪X x, (b j : LocalAmbient n)⟫_ℝ = 0
    rw [← hu]
    exact inner_position_derivative_eq_zero hX hs u

theorem roundTraceAtBoundary_eq_sphericalHessianTrace
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (himm : Function.Injective (fderiv ℝ X x)) (hf : ContDiffAt ℝ 2 f (X x))
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)) :
    roundTraceAtBoundary X ν f x = sphericalHessianTrace (adaptedSphereFrame (ν x) b) f (X x) := by
  have ht := metricTrace_bilinear_eq_sum_orthonormal himm b (roundHessianForm hf)
  change metricTrace (localGram X x) (fun i j => roundHessian f (X x)
    (fderiv ℝ X x (coordinateVector i)) (fderiv ℝ X x (coordinateVector j))) =
      ∑ a, roundHessian f (X x) (b a : LocalAmbient n) (b a : LocalAmbient n) at ht
  unfold roundTraceAtBoundary sphericalHessianTrace
  rw [ht, Fin.sum_univ_succ]
  change _ = roundHessian f (X x) (ν x) (ν x) +
    ∑ a, roundHessian f (X x) (b a : LocalAmbient n) (b a : LocalAmbient n)
  exact add_comm _ _

/-- The pointwise normal trace of the Reilly vector field from the interior calculation
equals the outward flux used in the two-sided boundary cancellation. -/
theorem inner_adaptedReillyField_eq_boundaryFlux
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) (hE : ∀ᶠ q in 𝓝 (X x), fderiv ℝ f q q = 0)
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)) :
    ⟪sphereReillyField (Fin.cons (X x) (adaptedSphereFrame (ν x) b)) f (X x), ν x⟫_ℝ =
      reillyBoundaryFlux X ν f x := by
  let q := X x
  let e := adaptedSphereFrame (ν x) b
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  obtain ⟨hνnorm, hνmem⟩ := hν.2.self_of_nhds
  have he : Orthonormal ℝ eFull := orthonormal_adaptedSphereFrame hX hs hνnorm hνmem b
  have hSpan : Submodule.span ℝ (Set.range eFull) = ⊤ :=
    he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk he hSpan.ge
  have hνq : ⟪q, ν x⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνmem.2
  have h0 : fderiv ℝ f q q = 0 := hE.self_of_nhds
  have hE0 : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = (0 : ℝ) * f y :=
    hE.mono fun _ hy => by rw [zero_mul, hy]
  have hTrace : roundTraceAtBoundary X ν f x = frameLaplacian eFull f q := by
    rw [roundTraceAtBoundary_eq_sphericalHessianTrace himm hf b]
    rw [sphericalHessianTrace_eq_sphericalFrameLaplacian e he hf,
      sphericalFrameLaplacian_eq_of_euler e hf 0 hE0]
    change frameLaplacian eFull f q - _ * fderiv ℝ f q q = _
    rw [h0, mul_zero, sub_zero]
  have hFlux := inner_sphereReillyField_of_tangent B hf hνq h0
  rw [hB] at hFlux
  change ⟪sphereReillyField eFull f q, ν x⟫_ℝ = _
  rw [hFlux, ← hTrace]
  unfold reillyBoundaryFlux roundHessian normalDerivative
  change _ = _ - (_ - fderiv ℝ f q q * _)
  rw [h0, zero_mul, sub_zero]
  rfl

end

end YauGap.Geometry
