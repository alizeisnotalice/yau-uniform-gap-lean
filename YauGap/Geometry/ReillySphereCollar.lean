module

public import YauGap.Geometry.ReillyNormalStrip
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The tangent hyperplane to the unit sphere at `q`, represented as a subspace. -/
abbrev sphereTangentPlane (q : LocalAmbient n) := (Submodule.span ℝ {q})ᗮ

theorem sphereTangentPlane_projection_decomposition {q : LocalAmbient n}
    (hq : ‖q‖ = 1) (y : LocalAmbient n) :
    y = ((sphereTangentPlane q).orthogonalProjectionOnto y : LocalAmbient n) + ⟪q, y⟫_ℝ • q := by
  change y = (Submodule.span ℝ {q})ᗮ.starProjection y + ⟪q, y⟫_ℝ • q
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hq,
    sub_add_cancel]

theorem sphereTangentPlane_projection_norm_sq {q : LocalAmbient n}
    (hq : ‖q‖ = 1) (y : LocalAmbient n) :
    ‖y‖ ^ 2 = ‖(sphereTangentPlane q).orthogonalProjectionOnto y‖ ^ 2 + ⟪q, y⟫_ℝ ^ 2 := by
  let z := (sphereTangentPlane q).orthogonalProjectionOnto y
  have hz : ⟪(z : LocalAmbient n), q⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  calc
    ‖y‖ ^ 2 = ‖(z : LocalAmbient n) + ⟪q, y⟫_ℝ • q‖ ^ 2 :=
      congrArg (fun v : LocalAmbient n => ‖v‖ ^ 2)
        (sphereTangentPlane_projection_decomposition hq y)
    _ = ‖z‖ ^ 2 + ⟪q, y⟫_ℝ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hz]
      simp [norm_smul, Real.norm_eq_abs, hq, sq_abs]

/-- Orthogonal projection onto the tangent hyperplane is injective on the open unit hemisphere. -/
theorem sphereTangentPlane_projection_injective_on_hemisphere {q y z : LocalAmbient n}
    (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hypos : 0 < ⟪q, y⟫_ℝ) (hzpos : 0 < ⟪q, z⟫_ℝ)
    (hproj : (sphereTangentPlane q).orthogonalProjectionOnto y =
      (sphereTangentPlane q).orthogonalProjectionOnto z) : y = z := by
  have hy₂ := sphereTangentPlane_projection_norm_sq hq y
  have hz₂ := sphereTangentPlane_projection_norm_sq hq z
  rw [hy, hproj] at hy₂
  rw [hz] at hz₂
  have hsq : ⟪q, y⟫_ℝ ^ 2 = ⟪q, z⟫_ℝ ^ 2 := by linarith
  have hradial : ⟪q, y⟫_ℝ = ⟪q, z⟫_ℝ := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hypos.le, Real.sqrt_sq hzpos.le] at h
  calc
    y = ((sphereTangentPlane q).orthogonalProjectionOnto y : LocalAmbient n) + ⟪q, y⟫_ℝ • q :=
      sphereTangentPlane_projection_decomposition hq y
    _ = z := by rw [hproj, hradial, ← sphereTangentPlane_projection_decomposition hq z]

private theorem finrank_sphereTangentPlane {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    Module.finrank ℝ (sphereTangentPlane q) = n + 1 := by
  have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply Submodule.finrank_orthogonal_span_singleton
  intro h
  simp [h] at hq

/-- The normal strip gives a local coordinate system on the sphere. The inverse is smooth
as an ambient map, and is a two-sided inverse on ambient neighborhoods restricted to the sphere. -/
theorem exists_sphericalNormalStrip_coordinates_with_regular_neighborhood
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ X y)) :
    ∃ (ν : LocalModel n → LocalAmbient n) (Y : LocalAmbient n → LocalModel n × ℝ),
      ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) (x, (0 : ℝ)) ∧
      ContDiffAt ℝ ∞ Y (X x) ∧
      Y (X x) = (x, 0) ∧
      (fun p => Y (sphericalNormalStrip X ν p)) =ᶠ[𝓝 (x, (0 : ℝ))] id ∧
      (∀ᶠ y in 𝓝 (X x), ‖y‖ = 1 → sphericalNormalStrip X ν (Y y) = y) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), ‖sphericalNormalStrip X ν p‖ = 1) ∧
      (∀ u, sphericalNormalStrip X ν (u, 0) = X u) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), Injective (fderiv ℝ (sphericalNormalStrip X ν) p)) ∧
      ((∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ X u) →
        (∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) p) ∧
        (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ ν u ∧ ‖ν u‖ = 1 ∧ ν u ∈ sphericalNormalSpace X u)) := by
  obtain ⟨ν, hν, hνnear, hνsmooth⟩ := exists_smoothLocalUnitNormal_of_eventually_contDiffAt hX hs himm
  let F := sphericalNormalStrip X ν
  let Q := (sphereTangentPlane (X x)).orthogonalProjectionOnto
  let p₀ := (x, (0 : ℝ))
  let g := Q ∘ F
  let A := fderiv ℝ F p₀
  have hF : ContDiffAt ℝ ∞ F p₀ := contDiffAt_sphericalNormalStrip hX hν
  have hF₀ : F p₀ = X x := sphericalNormalStrip_zero X ν x
  have hFnear : ∀ᶠ p in 𝓝 p₀, ‖F p‖ = 1 := by
    have hfst : Tendsto Prod.fst (𝓝 p₀) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [hfst.eventually hs, hfst.eventually hνnear] with p hp hνp
    exact sphericalNormalStrip_norm hp hνp.1
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνp.2.2) p.2
  have hXi := hX.differentiableAt (by simp)
  have hνi := hν.differentiableAt (by simp)
  have hAi : Injective A := fderiv_sphericalNormalStrip_zero_injective
    hXi hνi himm.self_of_nhds hνnear.self_of_nhds.1 hνnear.self_of_nhds.2
  have hAtan (p : LocalModel n × ℝ) : A p ∈ sphereTangentPlane (X x) := by
    change fderiv ℝ (sphericalNormalStrip X ν) (x, (0 : ℝ)) p ∈ sphereTangentPlane (X x)
    rw [fderiv_sphericalNormalStrip_zero hXi hνi]
    exact Submodule.add_mem _
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (inner_position_derivative_eq_zero hXi hs p.1))
      (Submodule.smul_mem _ _ hνnear.self_of_nhds.2.2)
  let L := Q.comp A
  have hLi : Injective L := by
    intro p r h
    apply hAi
    have h' := congrArg Subtype.val h
    change (sphereTangentPlane (X x)).starProjection (A p) =
      (sphereTangentPlane (X x)).starProjection (A r) at h'
    rwa [Submodule.starProjection_eq_self_iff.mpr (hAtan p),
      Submodule.starProjection_eq_self_iff.mpr (hAtan r)] at h'
  have hdim : Module.finrank ℝ (LocalModel n × ℝ) =
      Module.finrank ℝ (sphereTangentPlane (X x)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_sphereTangentPlane hs.self_of_nhds]
  have hLs : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLi
  let eL := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLi)
    (LinearMap.range_eq_top.mpr hLs)
  have hg : ContDiffAt ℝ ∞ g p₀ := Q.contDiff.contDiffAt.comp p₀ hF
  have hgD : HasFDerivAt g eL.toContinuousLinearMap p₀ :=
    Q.comp_hasFDerivAt (hF.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hgD (by simp)
  have hp₀ : p₀ ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hgD (by simp)
  have hg₀ : g p₀ = Q (X x) := congrArg Q hF₀
  have he₀ : e p₀ = Q (X x) := hg₀
  have hY₀ : e.symm (Q (X x)) = p₀ := by rw [← he₀, e.left_inv hp₀]
  have hY : ContDiffAt ℝ ∞ (e.symm ∘ Q) (X x) := by
    have h := hg.to_localInverse hgD (by simp)
    rw [hg₀] at h
    exact h.comp (X x) Q.contDiff.contDiffAt
  refine ⟨ν, e.symm ∘ Q, hF, hY, hY₀, e.eventually_left_inverse hp₀, ?_, hFnear,
    sphericalNormalStrip_zero X ν, ?_, ?_⟩
  rotate_left
  · let I := {D : (LocalModel n × ℝ) →L[ℝ] LocalAmbient n | Injective D}
    have hI : I ∈ 𝓝 A := ContinuousLinearMap.isOpen_injective.mem_nhds hAi
    exact (hF.continuousAt_fderiv (by simp)).eventually_mem hI
  · intro hXnear
    have hfst : Tendsto Prod.fst (𝓝 p₀) (𝓝 x) := continuous_fst.continuousAt
    constructor
    · filter_upwards [hfst.eventually hXnear, hfst.eventually (hνsmooth hXnear)] with p hp hνp
      exact contDiffAt_sphericalNormalStrip hp hνp
    · exact (hνsmooth hXnear).and hνnear
  have ht : Tendsto (e.symm ∘ Q) (𝓝 (X x)) (𝓝 p₀) := by
    rw [← hY₀]
    exact hY.continuousAt
  have hnear : ∀ᶠ y in 𝓝 (X x), 0 < ⟪X x, y⟫_ℝ := by
    apply (isOpen_lt continuous_const (innerSL ℝ (X x)).continuous).mem_nhds
    change 0 < ⟪X x, X x⟫_ℝ
    simp [hs.self_of_nhds]
  have hFpos : ∀ᶠ p in 𝓝 p₀, 0 < ⟪X x, F p⟫_ℝ := by
    have htF : Tendsto F (𝓝 p₀) (𝓝 (X x)) := by
      rw [← hF₀]
      exact hF.continuousAt
    exact htF.eventually hnear
  have hQt : Tendsto Q (𝓝 (X x)) (𝓝 (e p₀)) := by
    rw [he₀]
    exact Q.continuous.continuousAt
  filter_upwards [hnear, ht.eventually hFnear, ht.eventually hFpos,
    hQt.eventually (e.eventually_right_inverse' hp₀)] with y hy hunit hpos hQ
  intro hys
  exact sphereTangentPlane_projection_injective_on_hemisphere hs.self_of_nhds
    hunit hys hpos hy hQ

/-- The normal strip and an ambient smooth inverse give local coordinates on the sphere. -/
theorem exists_sphericalNormalStrip_coordinates
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ X y)) :
    ∃ (ν : LocalModel n → LocalAmbient n) (Y : LocalAmbient n → LocalModel n × ℝ),
      ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) (x, (0 : ℝ)) ∧
      ContDiffAt ℝ ∞ Y (X x) ∧
      Y (X x) = (x, 0) ∧
      (fun p => Y (sphericalNormalStrip X ν p)) =ᶠ[𝓝 (x, (0 : ℝ))] id ∧
      (∀ᶠ y in 𝓝 (X x), ‖y‖ = 1 → sphericalNormalStrip X ν (Y y) = y) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), ‖sphericalNormalStrip X ν p‖ = 1) ∧
      (∀ u, sphericalNormalStrip X ν (u, 0) = X u) := by
  obtain ⟨ν, Y, hF, hY, hY₀, hleft, hright, hsphere, hzero, _, _⟩ :=
    exists_sphericalNormalStrip_coordinates_with_regular_neighborhood hX hs himm
  exact ⟨ν, Y, hF, hY, hY₀, hleft, hright, hsphere, hzero⟩

end

end YauGap.Geometry
