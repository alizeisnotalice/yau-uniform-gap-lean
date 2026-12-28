module

public import YauGap.Geometry.ProjectionCoordinates
public import YauGap.Geometry.SphericalNormal

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Matrix Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

theorem contDiffAt_det_of_entries
    {A : LocalModel n → Matrix (Fin n) (Fin n) ℝ} {x : LocalModel n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => hA (σ i) i))

theorem contDiffAt_inverse_entry
    {A : LocalModel n → Matrix (Fin n) (Fin n) ℝ} {x : LocalModel n}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) (hdet : (A x).det ≠ 0)
    (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) x := by
  have hAdj : ContDiffAt ℝ ∞ (fun y => (A y).adjugate i j) x := by
    simp_rw [Matrix.adjugate_apply]
    apply contDiffAt_det_of_entries
    intro a b
    by_cases h : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne h] using hA a b
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_det_of_entries hA).inv hdet).mul hAdj

/-- In a regular chart the tangent projection of a fixed ambient vector depends smoothly
on the base point. The Gram inverse is differentiated only where the determinant is nonzero. -/
theorem contDiffAt_tangentProjection_apply
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x)
    (himm : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ X y)) (w : LocalAmbient n) :
    ContDiffAt ℝ ∞ (fun y => tangentProjection X y w) x := by
  let v (i : Fin n) (y : LocalModel n) := fderiv ℝ X y (coordinateVector i)
  have hv (i : Fin n) : ContDiffAt ℝ ∞ (v i) x :=
    (ContinuousLinearMap.apply ℝ (LocalAmbient n) (coordinateVector i)).contDiff.contDiffAt.comp x
      (hX.fderiv_right (by simp))
  have hg (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => localGram X y i j) x :=
    (hv i).inner ℝ (hv j)
  have hInv (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => (localGram X y)⁻¹ i j) x :=
    contDiffAt_inverse_entry hg (localGram_det_ne_zero himm.self_of_nhds) i j
  let b (y : LocalModel n) (i : Fin n) := ⟪v i y, w⟫_ℝ
  have hb (i : Fin n) : ContDiffAt ℝ ∞ (fun y => b y i) x :=
    (hv i).inner ℝ contDiffAt_const
  have ha (i : Fin n) : ContDiffAt ℝ ∞
      (fun y => ((localGram X y)⁻¹ *ᵥ b y) i) x := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum (fun j _ => (hInv i j).mul (hb j))
  have hp : ContDiffAt ℝ ∞ (fun y => gramProjection X y w) x :=
    ContDiffAt.sum (fun i _ => (ha i).smul (hv i))
  exact hp.congr_of_eventuallyEq (himm.mono fun _ hy => tangentProjection_eq_gramProjection hy w)

/-- Construct a unit normal near a regular spherical chart point. When the chart is smooth
throughout a neighborhood, the same normal field is smooth throughout a neighborhood. -/
theorem exists_smoothLocalUnitNormal_of_eventually_contDiffAt
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ X y)) :
    ∃ ν : LocalModel n → LocalAmbient n, ContDiffAt ℝ ∞ ν x ∧
      (∀ᶠ y in 𝓝 x, ‖ν y‖ = 1 ∧ ν y ∈ sphericalNormalSpace X y) ∧
      ((∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ X y) → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ν y) := by
  have hXd := hX.differentiableAt (by simp)
  obtain ⟨w, hwNorm, hwMem⟩ := exists_unit_sphericalNormal hXd hs himm.self_of_nhds
  let A (y : LocalModel n) := w - tangentProjection X y w - ⟪w, X y⟫_ℝ • X y
  have hA (y : LocalModel n) (hyX : ContDiffAt ℝ ∞ X y)
      (hyimm : ∀ᶠ z in 𝓝 y, Function.Injective (fderiv ℝ X z)) : ContDiffAt ℝ ∞ A y := by
    exact (contDiffAt_const.sub (contDiffAt_tangentProjection_apply hyX hyimm w)).sub
      ((contDiffAt_const.inner ℝ hyX).smul hyX)
  have hAx : A x = w := by
    have hT : tangentProjection X x w = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff
        (LinearMap.range (fderiv ℝ X x).toLinearMap)).mpr hwMem.1
    have hR : ⟪w, X x⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwMem.2
    simp only [A, hT, hR, sub_zero, zero_smul]
  have hAne : A x ≠ 0 := by
    rw [hAx]
    intro hw0
    simp [hw0] at hwNorm
  let ν (y : LocalModel n) := ‖A y‖⁻¹ • A y
  have hν (y : LocalModel n) (hyA : A y ≠ 0) (hAy : ContDiffAt ℝ ∞ A y) :
      ContDiffAt ℝ ∞ ν y :=
    ((hAy.norm ℝ hyA).inv (norm_ne_zero_iff.mpr hyA)).smul hAy
  have hAnear : ∀ᶠ y in 𝓝 x, A y ≠ 0 := (hA x hX himm).continuousAt.eventually_ne hAne
  refine ⟨ν, hν x hAne (hA x hX himm), ?_, ?_⟩
  swap
  · intro hXnear
    filter_upwards [hAnear, hXnear, himm.eventually_nhds] with y hy hyX hyimm
    exact hν y hy (hA y hyX hyimm)
  have hX1 : ContDiffAt ℝ 1 X x := hX.of_le (by simp)
  filter_upwards [hAnear, hs.eventually_nhds, hX1.eventually (by decide)] with y hy hys hyX
  let K := LinearMap.range (fderiv ℝ X y).toLinearMap
  let P := tangentProjection X y
  have hPy := tangentProjection_position_eq_zero hyX.differentiableAt_one hys
  have hXorth : X y ∈ Kᗮ := (Submodule.starProjection_apply_eq_zero_iff K).mp hPy
  have hRad : ⟪P w, X y⟫_ℝ = 0 := by
    change ⟪K.starProjection w, X y⟫_ℝ = 0
    rw [Submodule.inner_starProjection_left_eq_right]
    change ⟪w, tangentProjection X y (X y)⟫_ℝ = 0
    rw [hPy, inner_zero_right]
  have hAMem : A y ∈ sphericalNormalSpace X y := by
    change w - P w - ⟪w, X y⟫_ℝ • X y ∈ Kᗮ ∧
      w - P w - ⟪w, X y⟫_ℝ • X y ∈ (Submodule.span ℝ {X y})ᗮ
    refine ⟨Kᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal (K := K) w)
      (Kᗮ.smul_mem _ hXorth), ?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hRad, sub_zero,
      real_inner_self_eq_norm_sq, hys.self_of_nhds, one_pow, mul_one, sub_self]
  refine ⟨?_, (sphericalNormalSpace X y).smul_mem _ hAMem⟩
  change ‖‖A y‖⁻¹ • A y‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- A smooth regular parametrization into the unit sphere carries a smooth unit normal
at each chart point, with unit length and normality throughout a neighborhood. -/
theorem exists_smoothLocalUnitNormal
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ X y)) :
    ∃ ν : LocalModel n → LocalAmbient n, ContDiffAt ℝ ∞ ν x ∧
      ∀ᶠ y in 𝓝 x, ‖ν y‖ = 1 ∧ ν y ∈ sphericalNormalSpace X y := by
  obtain ⟨ν, hν, hnear, _⟩ := exists_smoothLocalUnitNormal_of_eventually_contDiffAt hX hs himm
  exact ⟨ν, hν, hnear⟩

end

end YauGap.Geometry
