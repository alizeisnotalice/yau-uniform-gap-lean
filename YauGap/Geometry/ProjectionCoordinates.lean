module

public import YauGap.Geometry.LocalImmersion

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix
open Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The tangent projection written using the inverse of the induced Gram matrix. -/
def gramProjection (X : LocalModel n → LocalAmbient n) (x : LocalModel n) (w : LocalAmbient n) :
    LocalAmbient n :=
  let v (i : Fin n) := fderiv ℝ X x (coordinateVector i)
  let b (i : Fin n) := ⟪v i, w⟫_ℝ
  ∑ i, ((localGram X x)⁻¹ *ᵥ b) i • v i

theorem tangentProjection_eq_gramProjection {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (himm : Function.Injective (fderiv ℝ X x)) (w : LocalAmbient n) :
    tangentProjection X x w = gramProjection X x w := by
  let D := (fderiv ℝ X x).toLinearMap
  let v (i : Fin n) := D (coordinateVector i)
  let b (i : Fin n) := ⟪v i, w⟫_ℝ
  let a := (localGram X x)⁻¹ *ᵥ b
  let z := gramProjection X x w
  have hz : z = ∑ i, a i • v i := rfl
  have hspan : Submodule.span ℝ (range v) = LinearMap.range D := by
    change Submodule.span ℝ (range (D ∘ coordinateVector)) = LinearMap.range D
    rw [Set.range_comp, ← Submodule.map_span]
    change Submodule.map D
      (Submodule.span ℝ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) = _
    rw [(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, Submodule.map_top]
  have ha : localGram X x *ᵥ a = b := by
    change localGram X x *ᵥ (localGram X x)⁻¹ *ᵥ b = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (localGram_det_ne_zero himm)), Matrix.one_mulVec]
  have hi (i : Fin n) : ⟪v i, z⟫_ℝ = ⟪v i, w⟫_ℝ := by
    calc
      ⟪v i, z⟫_ℝ = (localGram X x *ᵥ a) i := by
        rw [hz, inner_sum, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => by
          rw [real_inner_smul_right]
          change a j * ⟪v i, v j⟫_ℝ = ⟪v i, v j⟫_ℝ * a j
          exact mul_comm _ _
      _ = ⟪v i, w⟫_ℝ := congr_fun ha i
  change (LinearMap.range D).starProjection w = z
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hspan, hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hker : Submodule.span ℝ (range v) ≤ (innerSL ℝ (w - z)).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ⟪w - z, v i⟫_ℝ = 0
      rw [real_inner_comm (v i) (w - z), inner_sub_right, hi, sub_self]
    intro y hy
    exact hker (by simpa only [hspan] using hy)

end

end YauGap.Geometry
