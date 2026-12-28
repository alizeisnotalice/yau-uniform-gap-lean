module

public import YauGap.Green.Extension
public import YauGap.Green.Identity

/-! # Smooth ambient representative of the intrinsic Laplacian -/

@[expose] public noncomputable section

namespace YauGap.Green

open Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace Matrix

variable {n : ℕ} {M : Set (E (n+2))} {U : Set (E n)} {X : E n → E (n+2)}
  {f F : E (n+2) → ℝ} {u : E n}

/-- An ambient component of the tangent gradient is intrinsically smooth. -/
theorem smoothAlong_gradient_component (M : Set (E (n+2))) (hf : ContDiff ℝ ∞ f)
    (w : E (n+2)) : SmoothAlong M (fun y => ⟪w, surfaceGradient M f y⟫_ℝ) := by
  intro U X h u hu
  have hc := (innerSL ℝ w).contDiff.contDiffAt.comp u (smooth_gradAlong h hu hf)
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds hu] with y hy
  simp only [comp_apply, gradAlong, push_gradCoeffs h hy (hf.differentiable (by simp) _),
    innerSL_apply_apply]

theorem inner_surfaceGradient_eq_sum (h : Patch M U X) (hu : u ∈ U)
    (hF : ContDiff ℝ ∞ F) (w : E (n+2)) :
    ⟪w, surfaceGradient M F (X u)⟫_ℝ =
      ∑ i, ∑ j, (Area.chartGram X u)⁻¹ i j *
        (fderiv ℝ (F ∘ X) u (coordinateVector i) *
          ⟪w, fderiv ℝ X u (coordinateVector j)⟫_ℝ) := by
  rw [← push_gradCoeffs h hu (hF.differentiable (by simp) _), Finset.sum_comm]
  simp only [gradCoeffs, map_sum, map_smul, inner_sum, real_inner_smul_right,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [chartGram_inv_entry_comm X u i j, ← mul_assoc]
  rfl


theorem gradient_component_derivative (h : Patch M U X) (hu : u ∈ U)
    (hf : ContDiff ℝ ∞ f) (w : E (n+2))
    (heq : EqOn F (fun x => ⟪w, surfaceGradient M f x⟫_ℝ) M) (v : E n) :
    fderiv ℝ (F ∘ X) u v = ⟪fderiv ℝ (gradAlong X f) u v, w⟫_ℝ := by
  have he : F ∘ X =ᶠ[𝓝 u] (innerSL ℝ w) ∘ (gradAlong X f) := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    simp only [comp_apply, gradAlong, push_gradCoeffs h hy (hf.differentiable (by simp) _),
      innerSL_apply_apply]
    exact heq (Area.patch_image_subset h (Subset.refl U) (mem_image_of_mem X hy))
  have hd := (smooth_gradAlong h hu hf).differentiableAt (by simp)
  rw [he.fderiv_eq, ((innerSL ℝ w).comp_hasFDerivAt hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

theorem laplacian_of_components (hf : ContDiff ℝ ∞ f)
    {G : Fin (n+2) → E (n+2) → ℝ} (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (he : ∀ k, EqOn (G k) (fun x => ⟪coordinateVector k, surfaceGradient M f x⟫_ℝ) M) :
    IsLaplacian M f (fun x => ∑ k, ⟪coordinateVector k, surfaceGradient M (G k) x⟫_ℝ) := by
  intro U X h u hu
  rw [← chartDivergence_gradAlong h hu hf]
  have hk (k : Fin (n+2)) :
      ⟪coordinateVector k, surfaceGradient M (G k) (X u)⟫_ℝ =
        ∑ i, ∑ j, (Area.chartGram X u)⁻¹ i j *
          (⟪fderiv ℝ (gradAlong X f) u (coordinateVector i), coordinateVector k⟫_ℝ *
            ⟪coordinateVector k, fderiv ℝ X u (coordinateVector j)⟫_ℝ) := by
    rw [inner_surfaceGradient_eq_sum h hu (hG k)]
    simp_rw [gradient_component_derivative h hu hf _ (he k)]
  dsimp only
  simp_rw [hk]
  conv_rhs => rw [Finset.sum_comm]
  unfold chartDivergence metricTrace
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg ((Area.chartGram X u)⁻¹ i j * ·)
    ((EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_inner_mul_inner _ _).symm


/-- The chart Laplacians agree and have a common smooth ambient representative.
This uses no spectral hypothesis on the test function. -/
theorem exists_smooth_laplacian (hM : Hypersurface M) (hf : ContDiff ℝ ∞ f) :
    ∃ L, ContDiff ℝ ∞ L ∧ IsLaplacian M f L := by
  choose G hG he using fun k : Fin (n+2) =>
    exists_extension hM (smoothAlong_gradient_component M hf (coordinateVector k))
  have hΔ := laplacian_of_components hf hG he
  choose B hB hb using fun k : Fin (n+2) =>
    exists_extension hM (smoothAlong_gradient_component M (hG k) (coordinateVector k))
  refine ⟨fun x => ∑ k, B k x, ContDiff.sum fun k _ => hB k, ?_⟩
  intro U X h u hu
  have hx := Area.patch_image_subset h (Subset.refl U) (mem_image_of_mem X hu)
  exact (hΔ U X h u hu).trans (Finset.sum_congr rfl fun k _ => (hb k hx).symm)

end YauGap.Green
