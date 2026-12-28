module

public import YauGap.Limit.RescaledStereoChart
public import YauGap.Limit.RescaledConnection
public import YauGap.Geometry.ReillyHarmonicField

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace Topology
open Filter Function InnerProductSpace

namespace YauGap.Limit

open Geometry

variable {d n m : ℕ}

theorem exists_sphere_isometry_map {p q : E (n + 2)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ B : E (n + 2) ≃ₗᵢ[ℝ] E (n + 2), B p = q := by
  obtain ⟨ep, hep⟩ := exists_position_orthonormalFrame hp
  obtain ⟨eq, heq⟩ := exists_position_orthonormalFrame hq
  let b₁ := OrthonormalBasis.mk hep (hep.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let b₂ := OrthonormalBasis.mk heq (heq.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb₁ : b₁ 0 = p := congrFun (OrthonormalBasis.coe_mk _ _) 0
  have hb₂ : b₂ 0 = q := congrFun (OrthonormalBasis.coe_mk _ _) 0
  refine ⟨b₁.repr.trans b₂.repr.symm, ?_⟩
  rw [← hb₁, ← hb₂, LinearIsometryEquiv.trans_apply, b₁.repr_self, ← b₂.repr_self, b₂.repr.symm_apply_apply]

private theorem fderiv_comp_linearIsometry {X : E d → E n} (hX : Differentiable ℝ X)
    (B : E n →ₗᵢ[ℝ] E m) (x : E d) :
    fderiv ℝ (B ∘ X) x = B.toContinuousLinearMap ∘L fderiv ℝ X x :=
  (B.toContinuousLinearMap.hasFDerivAt.comp x (hX x).hasFDerivAt).fderiv

theorem chartConnectionCoord_comp_isometry {X : E d → E n}
    (hX : ContDiff ℝ 2 X) (B : E n →ₗᵢ[ℝ] E m) (x v : E d) (j : Fin d) :
    chartConnectionCoord (B ∘ X) x v j = chartConnectionCoord X x v j := by
  have hdiff := hX.differentiable (by simp)
  have h₂ : localSecond (B ∘ X) x v v = B (localSecond X x v v) := by
    have h := DFunLike.congr_fun (B.toContinuousLinearMap.iteratedFDeriv_comp_left hX.contDiffAt
      (x := x) (by norm_num : (2 : ℕ∞ω) ≤ 2)) ![v, v]
    change iteratedFDeriv ℝ 2 (B ∘ X) x ![v, v] =
      B (iteratedFDeriv ℝ 2 X x ![v, v]) at h
    simpa [localSecond, iteratedFDeriv_two_apply] using h
  simp only [chartConnectionCoord, chartGram_comp_isometry hdiff B,
    fderiv_comp_linearIsometry hdiff B, ContinuousLinearMap.comp_apply, h₂,
    LinearIsometry.coe_toContinuousLinearMap, B.inner_map_map]

/-- Ambient rotations preserve the size of the differential's deviation from its
central value. Thus one fixed reference chart controls all moving charts. -/
theorem norm_fderiv_comp_isometry_sub_center {X : E d → E n}
    (hX : Differentiable ℝ X) (B : E n →ₗᵢ[ℝ] E m) (x : E d) :
    ‖fderiv ℝ (B ∘ X) x - fderiv ℝ (B ∘ X) 0‖ =
      ‖fderiv ℝ X x - fderiv ℝ X 0‖ := by
  rw [fderiv_comp_linearIsometry hX B, fderiv_comp_linearIsometry hX B,
    ← ContinuousLinearMap.comp_sub, B.norm_toContinuousLinearMap_comp]

/-- The volume densities of rotated charts have the same uniform convergence as a
fixed stereographic chart. -/
theorem rotated_rescaled_chartJacobian_tendsto {X : E d → E n}
    (hX : ContDiff ℝ 1 X) (hGram : Area.chartGram X 0 = 1)
    (B : ℕ → E n →ₗᵢ[ℝ] E m) {K : Set (E d)} (hK : Bornology.IsBounded K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i x => Area.jacobian (B i ∘ X) (r i • x))
      (fun _ => 1) atTop K := by
  have he (i : ℕ) (x : E d) : Area.jacobian (B i ∘ X) x = Area.jacobian X x := by
    unfold Area.jacobian
    rw [chartGram_comp_isometry (hX.differentiable (by simp)) (B i)]
  simp only [he]
  exact rescaled_chartJacobian_tendsto hX.contDiffAt hGram hK hr

/-- Rotation and dilation of the fixed reference chart leave the vanishing rescaled
Christoffel estimate valid at moving centers. -/
theorem rotated_rescaled_chartConnection_tendsto {X : E d → E n}
    (hX : ContDiff ℝ 2 X) (hGram : Area.chartGram X 0 = 1)
    (B : ℕ → E n →ₗᵢ[ℝ] E m) {K : Set (E d)} (hK : Bornology.IsBounded K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ᶠ i in atTop, r i ≠ 0)
    (v : E d) (j : Fin d) :
    TendstoUniformlyOn (fun i x => chartConnectionCoord (fun z => B i (X (r i • z))) x v j)
      (fun _ => 0) atTop K := by
  have he (i : ℕ) (x : E d) : chartConnectionCoord (fun z => B i (X (r i • z))) x v j =
      chartConnectionCoord (fun z => X (r i • z)) x v j := by
    exact chartConnectionCoord_comp_isometry
      (hX.comp ((r i • ContinuousLinearMap.id ℝ (E d)).contDiff)) (B i) x v j
  simp only [he]
  exact rescaled_chartConnectionCoord_tendsto hX hGram hK hr hr₀ v j

end YauGap.Limit
