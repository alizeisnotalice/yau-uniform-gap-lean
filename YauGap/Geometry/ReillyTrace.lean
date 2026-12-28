module

public import YauGap.Geometry.ReillyChartDivergence

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- The inverse-Gram contraction of the restriction of an ambient bilinear tensor is its
ordinary trace in an orthonormal basis of the hypersurface tangent space. -/
theorem metricTrace_bilinear_eq_sum_orthonormal
    {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (himm : Function.Injective (fderiv ℝ X x))
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap))
    (B : LocalModel m →ₗ[ℝ] LocalModel m →ₗ[ℝ] ℝ) :
    metricTrace (Area.chartGram X x) (fun i j =>
      B (fderiv ℝ X x (coordinateVector i)) (fderiv ℝ X x (coordinateVector j))) =
      ∑ a, B (b a : LocalModel m) (b a : LocalModel m) := by
  let K := LinearMap.range (fderiv ℝ X x).toLinearMap
  let v (i : Fin n) := fderiv ℝ X x (coordinateVector i)
  let vK (i : Fin n) : K := ⟨v i, coordinateVector i, rfl⟩
  let bV (a : Fin n) : LocalModel m := b a
  let g := Area.chartGram X x
  let C (a j : Fin n) := ⟪v j, bV a⟫_ℝ
  have hrepr (j : Fin n) : ∑ a, C a j • bV a = v j := by
    have h := congrArg K.subtype (b.sum_repr' (vK j))
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    change ∑ a, ⟪bV a, v j⟫_ℝ • bV a = v j at h
    simp only [C]
    simpa only [real_inner_comm (v j)] using h
  have hB (i j : Fin n) :
      B (v i) (v j) = ∑ a, C a j * B (v i) (bV a) := by
    have h := congrArg (B (v i)) (hrepr j)
    simpa only [map_sum, map_smul, smul_eq_mul] using h.symm
  have hproj (a : Fin n) :
      ∑ i, ((g⁻¹ *ᵥ C a) i) * B (v i) (bV a) = B (bV a) (bV a) := by
    obtain ⟨w, hw⟩ := (b a).property
    change fderiv ℝ X x w = bV a at hw
    have hcoeff (i : Fin n) : (g⁻¹ *ᵥ C a) i = w i := by
      change (∑ j, g⁻¹ i j * ⟪v j, bV a⟫_ℝ) = w i
      rw [← hw]
      simp_rw [real_inner_comm (fderiv ℝ X x w)]
      exact inverseGram_inner_tangent_coordinate himm w i
    have hZ : (∑ i, ((g⁻¹ *ᵥ C a) i) • v i) = bV a := by
      simp_rw [hcoeff]
      have hwSum : ∑ i, w i • coordinateVector i = w :=
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
      have hh := congrArg (fderiv ℝ X x) hwSum
      simp only [map_sum, map_smul] at hh
      exact hh.trans hw
    have h := congrArg (fun w => B w (bV a)) hZ
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using h
  calc
    metricTrace g (fun i j => B (v i) (v j)) =
        ∑ i, ∑ j, ∑ a, g⁻¹ i j * (C a j * B (v i) (bV a)) := by
      simp_rw [metricTrace, hB, smul_eq_mul, Finset.mul_sum]
    _ = ∑ i, ∑ a, ∑ j, g⁻¹ i j * (C a j * B (v i) (bV a)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, g⁻¹ i j * (C a j * B (v i) (bV a)) := Finset.sum_comm
    _ = ∑ a, ∑ i, ((g⁻¹ *ᵥ C a) i) * B (v i) (bV a) := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
    _ = _ := Finset.sum_congr rfl fun a _ => hproj a

end

end YauGap.Geometry
