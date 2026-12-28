module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators InnerProductSpace Topology
open Filter Matrix Set

namespace YauGap.Geometry

noncomputable section

abbrev LocalModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev LocalAmbient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

variable {n : ℕ}

abbrev coordinateVector (i : Fin n) : LocalModel n := EuclideanSpace.basisFun (Fin n) ℝ i

/-- The Gram matrix of the metric induced by a local parametrization. -/
def localGram (X : LocalModel n → LocalAmbient n) (x : LocalModel n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ fun i => fderiv ℝ X x (coordinateVector i)

theorem localGram_posDef {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : Function.Injective (fderiv ℝ X x)) : (localGram X x).PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map'
    (fderiv ℝ X x).toLinearMap (LinearMap.ker_eq_bot.mpr hX)

theorem localGram_det_ne_zero {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : Function.Injective (fderiv ℝ X x)) : (localGram X x).det ≠ 0 :=
  (localGram_posDef hX).det_pos.ne'

/-- The ambient orthogonal projection onto the image of the tangent map. -/
def tangentProjection (X : LocalModel n → LocalAmbient n) (x : LocalModel n) :
    LocalAmbient n →L[ℝ] LocalAmbient n :=
  (LinearMap.range (fderiv ℝ X x).toLinearMap).starProjection

@[simp]
theorem tangentProjection_tangent (X : LocalModel n → LocalAmbient n)
    (x u : LocalModel n) : tangentProjection X x (fderiv ℝ X x u) = fderiv ℝ X x u :=
  Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩

/-- Inverse-metric contraction of a vector-valued coordinate tensor. -/
def metricTrace {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (g : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → F) : F :=
  ∑ i, ∑ j, g⁻¹ i j • T i j

theorem metricTrace_add {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (g : Matrix (Fin n) (Fin n) ℝ) (T S : Fin n → Fin n → F) :
    metricTrace g (fun i j => T i j + S i j) = metricTrace g T + metricTrace g S := by
  simp only [metricTrace, smul_add, Finset.sum_add_distrib]

theorem metricTrace_sub {F : Type*} [AddCommGroup F] [Module ℝ F]
    (g : Matrix (Fin n) (Fin n) ℝ) (T S : Fin n → Fin n → F) :
    metricTrace g (fun i j => T i j - S i j) = metricTrace g T - metricTrace g S := by
  simp only [metricTrace, smul_sub, Finset.sum_sub_distrib]

theorem map_metricTrace {F G : Type*} [AddCommMonoid F] [Module ℝ F] [AddCommMonoid G] [Module ℝ G]
    (L : F →ₗ[ℝ] G) (g : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → F) :
    L (metricTrace g T) = metricTrace g (fun i j => L (T i j)) := by
  simp only [metricTrace, map_sum, map_smul]

theorem metricTrace_metric_smul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (g : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit g.det) (hs : g.IsHermitian) (z : F) :
    metricTrace g (fun i j => g i j • z) = (n : ℝ) • z := by
  unfold metricTrace
  simp_rw [smul_smul, ← Finset.sum_smul]
  suffices heq : ∑ i, ∑ j, g⁻¹ i j * g i j = (n : ℝ) by rw [heq]
  have hg : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g h
  trans ∑ i : Fin n, (g⁻¹ * g) i i
  · apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hij := congr_fun (congr_fun hs.eq i) j
    simpa [Matrix.conjTranspose_apply] using hij.symm
  · rw [hg]
    simp

/-- The second derivative in constant coordinate directions. -/
def localSecond {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : LocalModel n → F) (x u v : LocalModel n) : F :=
  fderiv ℝ (fderiv ℝ X) x u v

theorem localSecond_comp_left {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (L : LocalAmbient n →L[ℝ] ℝ) (u v : LocalModel n) :
    localSecond (L ∘ X) x u v = L (localSecond X x u v) := by
  let w : Fin 2 → LocalModel n := Fin.cons u (fun _ => v)
  have h := L.iteratedFDeriv_comp_left hX (i := 2) (by norm_num)
  have hw := congr_arg (fun A : (LocalModel n [×2]→L[ℝ] ℝ) => A w) h
  simpa [w, localSecond, iteratedFDeriv_two_apply] using hw

/-- The second fundamental form of the parametrization in the ambient Euclidean space. -/
def euclideanSecondFundamental (X : LocalModel n → LocalAmbient n) (x u v : LocalModel n) :
    LocalAmbient n :=
  localSecond X x u v - tangentProjection X x (localSecond X x u v)

/-- Coordinate expression for the induced Laplace–Beltrami operator on the inclusion. -/
def inclusionLaplacian (X : LocalModel n → LocalAmbient n) (x : LocalModel n) : LocalAmbient n :=
  metricTrace (localGram X x)
    fun i j => euclideanSecondFundamental X x (coordinateVector i) (coordinateVector j)

/-- Coordinates of the tangent projection of an ambient vector. -/
def tangentCoordinate (X : LocalModel n → LocalAmbient n) (x : LocalModel n)
    (w : LocalAmbient n) : LocalModel n :=
  Classical.choose (Submodule.starProjection_apply_mem (LinearMap.range (fderiv ℝ X x).toLinearMap) w)

theorem fderiv_tangentCoordinate (X : LocalModel n → LocalAmbient n) (x : LocalModel n)
    (w : LocalAmbient n) : fderiv ℝ X x (tangentCoordinate X x w) = tangentProjection X x w :=
  Classical.choose_spec
    (Submodule.starProjection_apply_mem (LinearMap.range (fderiv ℝ X x).toLinearMap) w)

/-- The induced scalar Laplacian, applied to the pullback of a function to the parameter domain. -/
def localLaplacian (X : LocalModel n → LocalAmbient n) (f : LocalModel n → ℝ)
    (x : LocalModel n) : ℝ :=
  let traceSecond := metricTrace (localGram X x) fun i j => localSecond X x (coordinateVector i)
    (coordinateVector j)
  metricTrace (localGram X x) (fun i j => localSecond f x (coordinateVector i) (coordinateVector j))
    - fderiv ℝ f x (tangentCoordinate X x traceSecond)

theorem localLaplacian_comp_linear {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (L : LocalAmbient n →L[ℝ] ℝ) :
    localLaplacian X (L ∘ X) x = L (inclusionLaplacian X x) := by
  unfold localLaplacian inclusionLaplacian euclideanSecondFundamental
  dsimp only
  simp_rw [localSecond_comp_left hX L]
  rw [L.fderiv_comp_left (hX.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply,
    fderiv_tangentCoordinate]
  rw [metricTrace_sub, map_sub]
  let T (i j : Fin n) := localSecond X x (coordinateVector i) (coordinateVector j)
  exact congrArg₂ (· - ·) (map_metricTrace L.toLinearMap (localGram X x) T).symm
    (congrArg L (map_metricTrace (tangentProjection X x).toLinearMap (localGram X x) T))

/-- The spherical second fundamental form, with the radial component removed. -/
def sphericalSecondFundamental (X : LocalModel n → LocalAmbient n) (x u v : LocalModel n) :
    LocalAmbient n :=
  euclideanSecondFundamental X x u v - ⟪euclideanSecondFundamental X x u v, X x⟫_ℝ • X x

/-- The trace of the spherical second fundamental form. -/
def sphericalMeanCurvature (X : LocalModel n → LocalAmbient n) (x : LocalModel n) :
    LocalAmbient n :=
  metricTrace (localGram X x)
    fun i j => sphericalSecondFundamental X x (coordinateVector i) (coordinateVector j)

/-- Differentiating the unit-sphere constraint gives orthogonality to the position vector. -/
theorem inner_position_derivative_eq_zero {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (u : LocalModel n) : ⟪X x, fderiv ℝ X x u⟫_ℝ = 0 := by
  have hinner := hX.hasFDerivAt.inner ℝ hX.hasFDerivAt
  have heq : (fun y => ⟪X y, X y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hs.mono fun y hy => by
      change ⟪X y, X y⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq heq).fderiv
  have happ := congr_arg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hinner.fderiv.symm.trans hzero)
  change ⟪X x, fderiv ℝ X x u⟫_ℝ + ⟪fderiv ℝ X x u, X x⟫_ℝ = 0 at happ
  rw [real_inner_comm (X x) (fderiv ℝ X x u)] at happ
  linarith

/-- Twice differentiating the unit-sphere constraint determines the radial second derivative. -/
theorem inner_position_second_eq_neg {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (u v : LocalModel n) :
    ⟪X x, localSecond X x u v⟫_ℝ = -⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ := by
  have hd : DifferentiableAt ℝ X x := hX.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hderiv := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const (c := v) (x := x))
  have hinner := hd.hasFDerivAt.inner ℝ hderiv
  have hz : (fun y => ⟪X y, fderiv ℝ X y v⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hX.eventually (by decide), hs.eventually_nhds] with y hy hsy
    exact inner_position_derivative_eq_zero (hy.differentiableAt (by norm_num)) hsy v
  have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz).fderiv
  have happ := congr_arg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hinner.fderiv.symm.trans hzero)
  change ⟪X x, (fderiv ℝ X x) 0 + localSecond X x u v⟫_ℝ +
    ⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ = 0 at happ
  simp only [map_zero, zero_add] at happ
  exact eq_neg_of_add_eq_zero_left happ

theorem tangentProjection_position_eq_zero {X : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1) :
    tangentProjection X x (X x) = 0 := by
  apply (Submodule.starProjection_apply_eq_zero_iff
    (LinearMap.range (fderiv ℝ X x).toLinearMap)).mpr
  rintro _ ⟨u, rfl⟩
  exact (real_inner_comm _ _).trans (inner_position_derivative_eq_zero hX hs u)

theorem inner_euclideanSecondFundamental_position_eq_neg {X : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (u v : LocalModel n) :
    ⟪euclideanSecondFundamental X x u v, X x⟫_ℝ =
      -⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ := by
  have hp := tangentProjection_position_eq_zero (hX.differentiableAt (by norm_num)) hs
  have hproj : ⟪tangentProjection X x (localSecond X x u v), X x⟫_ℝ =
      ⟪localSecond X x u v, tangentProjection X x (X x)⟫_ℝ :=
    Submodule.inner_starProjection_left_eq_right _ _ _
  rw [euclideanSecondFundamental, inner_sub_left, hproj, hp, inner_zero_right, sub_zero,
    real_inner_comm]
  exact inner_position_second_eq_neg hX hs u v

theorem sphericalSecondFundamental_eq_add {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1) (u v : LocalModel n) :
    sphericalSecondFundamental X x u v =
      euclideanSecondFundamental X x u v + ⟪fderiv ℝ X x u, fderiv ℝ X x v⟫_ℝ • X x := by
  rw [sphericalSecondFundamental, inner_euclideanSecondFundamental_position_eq_neg hX hs,
    neg_smul, sub_neg_eq_add]

theorem sphericalMeanCurvature_eq_add {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) :
    sphericalMeanCurvature X x = inclusionLaplacian X x + (n : ℝ) • X x := by
  unfold sphericalMeanCurvature
  simp_rw [sphericalSecondFundamental_eq_add hX hs]
  rw [metricTrace_add]
  change inclusionLaplacian X x +
      metricTrace (localGram X x) (fun i j => localGram X x i j • X x) = _
  rw [metricTrace_metric_smul _ (isUnit_iff_ne_zero.mpr (localGram_det_ne_zero himm))
    (Matrix.isHermitian_gram _ _)]

theorem sphericalMeanCurvature_eq_zero_iff {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) :
    sphericalMeanCurvature X x = 0 ↔ inclusionLaplacian X x = -(n : ℝ) • X x := by
  rw [sphericalMeanCurvature_eq_add hX hs himm, add_eq_zero_iff_eq_neg, neg_smul]

theorem localLaplacian_congr {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    {f g : LocalModel n → ℝ} (h : f =ᶠ[𝓝 x] g) : localLaplacian X f x = localLaplacian X g x := by
  unfold localLaplacian localSecond
  rw [h.fderiv_eq, h.fderiv.fderiv_eq]

theorem localLaplacian_const_add (X : LocalModel n → LocalAmbient n) (f : LocalModel n → ℝ)
    (x : LocalModel n) (c : ℝ) : localLaplacian X (fun y => c + f y) x = localLaplacian X f x := by
  have h : fderiv ℝ (fun y => c + f y) = fderiv ℝ f :=
    funext fun y => fderiv_const_add c
  simp only [localLaplacian, localSecond, h]

/-- The scalar Laplacian of squared chord distance on a minimal immersion into the unit sphere. -/
theorem localLaplacian_chord_sq {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hmin : sphericalMeanCurvature X x = 0)
    (p : LocalAmbient n) (hp : ‖p‖ = 1) :
    localLaplacian X (fun y => ‖X y - p‖ ^ 2) x =
      2 * (n : ℝ) - (n : ℝ) * ‖X x - p‖ ^ 2 := by
  let L : LocalAmbient n →L[ℝ] ℝ := (-2 : ℝ) • innerSL ℝ p
  have hdist : (fun y => ‖X y - p‖ ^ 2) =ᶠ[𝓝 x] fun y => 2 + (L ∘ X) y := by
    filter_upwards [hs] with y hy
    change ‖X y - p‖ ^ 2 = 2 + (-2 : ℝ) * ⟪p, X y⟫_ℝ
    rw [norm_sub_sq_real, hy, hp, real_inner_comm p (X y)]
    ring
  have hdistx : ‖X x - p‖ ^ 2 = 2 + L (X x) := hdist.self_of_nhds
  rw [localLaplacian_congr hdist, localLaplacian_const_add, localLaplacian_comp_linear hX,
    (sphericalMeanCurvature_eq_zero_iff hX hs himm).mp hmin, hdistx, map_smul]
  change -(n : ℝ) * ((-2 : ℝ) * ⟪p, X x⟫_ℝ) =
    2 * (n : ℝ) - (n : ℝ) * (2 + (-2 : ℝ) * ⟪p, X x⟫_ℝ)
  ring

/-- The chord-square differential is bounded by twice the chord distance in the induced metric. -/
theorem abs_fderiv_chord_sq_le {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (p : LocalAmbient n) (u : LocalModel n) :
    |fderiv ℝ (fun y => ‖X y - p‖ ^ 2) x u| ≤ 2 * ‖X x - p‖ * ‖fderiv ℝ X x u‖ := by
  have h := (hasStrictFDerivAt_norm_sq (X x - p)).hasFDerivAt.comp x
    (hX.hasFDerivAt.sub_const p)
  change HasFDerivAt (fun y => ‖X y - p‖ ^ 2)
    ((2 • innerSL ℝ (X x - p)).comp (fderiv ℝ X x)) x at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply, two_smul]
  change |⟪X x - p, fderiv ℝ X x u⟫_ℝ + ⟪X x - p, fderiv ℝ X x u⟫_ℝ| ≤ _
  rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |⟪X x - p, fderiv ℝ X x u⟫_ℝ| ≤ 2 * (‖X x - p‖ * ‖fderiv ℝ X x u‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end

end YauGap.Geometry
