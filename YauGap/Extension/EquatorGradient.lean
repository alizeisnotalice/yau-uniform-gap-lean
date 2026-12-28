module

public import YauGap.Harmonic.SpherePoincare
public import YauGap.Geometry.ReillySphereField
public import YauGap.RayleighHilbert

/-! # Transfer of differential forms between the sphere and an isometric equator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Harmonic Geometry

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)} {x : E (n+2)}
  {F G : E ((n+1)+2) → ℝ} {f : E (n+2) → ℝ}

/-- Identifies the actual vector gradient, including its direction. -/
theorem equator_gradient (hi : i '' unitSphere n = equator (n+1))
    (hx : x ∈ unitSphere n) (hF : DifferentiableAt ℝ F (i x)) :
    surfaceGradient (equator (n+1)) F (i x) = i (roundGradient (F ∘ i) x) := by
  have hM := hypersurface_equator (n+1) (Nat.succ_pos n)
  obtain ⟨U, Y, hY, u, hu, hy⟩ := hM.2.2.2.1 (i x) (hi.subset ⟨x, hx, rfl⟩)
  let X := i.toContinuousLinearMap.adjoint ∘ Y
  have hdY := (hY.2.1.contDiffAt (hY.1.mem_nhds hu)).differentiableAt (by simp)
  have hdX : DifferentiableAt ℝ X u := i.toContinuousLinearMap.adjoint.differentiableAt.comp u hdY
  have hxu : X u = x := by simp only [X, comp_apply, hy, adjoint_isometry_apply]
  have hp : ∀ᶠ z in 𝓝 u, ‖X z‖ = 1 ∧ i (X z) = Y z := by
    filter_upwards [hY.1.mem_nhds hu] with z hz
    obtain ⟨w, hw, he⟩ := hi.symm.subset (Area.patch_image_subset hY Subset.rfl ⟨z,hz,rfl⟩)
    have h : X z = w := by change i.toContinuousLinearMap.adjoint (Y z) = w; rw [← he, adjoint_isometry_apply]
    rw [h]
    exact ⟨hw, he⟩
  have he : i ∘ X =ᶠ[𝓝 u] Y := hp.mono fun _ hz => hz.2
  have hfi (y) : fderiv ℝ i y = i.toContinuousLinearMap := i.toContinuousLinearMap.fderiv
  have hdi (y) : DifferentiableAt ℝ i y := i.toContinuousLinearMap.differentiableAt
  have hder (v : E (n+1)) : i (fderiv ℝ X u v) = fderiv ℝ Y u v := by
    rw [← he.fderiv_eq, fderiv_comp _ (hdi _) hdX,
      hfi, ContinuousLinearMap.comp_apply]
    rfl
  have hinj : Injective (fderiv ℝ X u) := fun a b h =>
    hY.2.2.1 u hu (by rw [← hder, ← hder, h])
  have hr := range_fderiv_eq_sphereTangentPlane hdX (hp.mono fun _ hz => hz.1) hinj
  rw [hxu] at hr
  let v := roundGradient (F ∘ i) x
  have hv : v ∈ LinearMap.range (fderiv ℝ X u).toLinearMap := by
    rw [hr]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_roundProjection_eq_zero hx _)
  let R := LinearMap.range (fderiv ℝ Y u).toLinearMap
  let d := surfaceGradient (equator (n+1)) F (i x) - i v
  have hm : d ∈ R := by
    apply R.sub_mem
    · rw [surfaceGradient, ← hy, surfaceTangent_eq_chart hY hu]
      exact Submodule.starProjection_apply_mem _ _
    · obtain ⟨a, ha⟩ := hv
      exact ⟨a, (hder a).symm.trans (congrArg i ha)⟩
  obtain ⟨a, ha⟩ := hm
  have ha' : ⟪x, fderiv ℝ X u a⟫_ℝ = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    change fderiv ℝ X u a ∈ sphereTangentPlane x
    rw [← hr]
    exact ⟨a, rfl⟩
  have hinner : ⟪surfaceGradient (equator (n+1)) F (i x), fderiv ℝ Y u a⟫_ℝ =
      fderiv ℝ F (i x) (fderiv ℝ Y u a) := by
    rw [← hy] at hF ⊢
    rw [inner_surfaceGradient_chartDiff hY hu hF, fderiv_comp _ hF hdY,
      ContinuousLinearMap.comp_apply]
  have hz : ⟪d, fderiv ℝ Y u a⟫_ℝ = 0 := by
    dsimp only [d, v]
    rw [inner_sub_left, hinner, ← hder, i.inner_map_map,
      inner_roundGradient_of_tangent _ ha', fderiv_comp _ hF (hdi _),
      hfi, ContinuousLinearMap.comp_apply]
    exact sub_self _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((congrArg (fun y => ⟪d, y⟫_ℝ) ha.symm).trans hz))

end YauGap.Extension
