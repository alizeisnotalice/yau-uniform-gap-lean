module

public import YauGap.Geometry.LocalImmersion

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The normal space inside the tangent space of the ambient unit sphere. -/
def sphericalNormalSpace (X : LocalModel n → LocalAmbient n) (x : LocalModel n) :
    Submodule ℝ (LocalAmbient n) :=
  (LinearMap.range (fderiv ℝ X x).toLinearMap)ᗮ ⊓ (Submodule.span ℝ {X x})ᗮ

theorem finrank_sphericalNormalSpace {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) :
    Module.finrank ℝ (sphericalNormalSpace X x) = 1 := by
  let K := LinearMap.range (fderiv ℝ X x).toLinearMap
  let S := (Submodule.span ℝ {X x})ᗮ
  have hKS : K ≤ S := by
    rintro _ ⟨u, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_position_derivative_eq_zero hX hs u)
  have hnx : X x ≠ 0 := by
    intro h
    have hunit : ‖X x‖ = 1 := hs.self_of_nhds
    simp [h] at hunit
  have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hK : Module.finrank ℝ K = n :=
    (LinearMap.finrank_range_of_inj himm).trans finrank_euclideanSpace_fin
  have hS : Module.finrank ℝ S = n + 1 :=
    Submodule.finrank_orthogonal_span_singleton hnx
  change Module.finrank ℝ (Kᗮ ⊓ S : Submodule ℝ (LocalAmbient n)) = 1
  apply Submodule.finrank_add_inf_finrank_orthogonal' hKS
  rw [hK, hS]

/-- A regular parametrization into the unit sphere admits a unit spherical normal at its point. -/
theorem exists_unit_sphericalNormal {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) :
    ∃ ν : LocalAmbient n, ‖ν‖ = 1 ∧ ν ∈ sphericalNormalSpace X x := by
  have hN : sphericalNormalSpace X x ≠ ⊥ := by
    intro h
    have hr := finrank_sphericalNormalSpace hX hs himm
    rw [h, finrank_bot] at hr
    exact Nat.zero_ne_one hr
  obtain ⟨ν, hν, hν0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  refine ⟨‖ν‖⁻¹ • ν, ?_, (sphericalNormalSpace X x).smul_mem _ hν⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg ν),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν0)]

end

end YauGap.Geometry
