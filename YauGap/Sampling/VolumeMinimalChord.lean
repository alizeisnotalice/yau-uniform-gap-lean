module

public import YauGap.Green.Identity
public import YauGap.Geometry.Compatibility
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The ambient squared chord distance used for both radial comparison
and heat. -/
noncomputable def volumeSquaredChord (p x : E (n + 2)) : ℝ := ‖x - p‖ ^ 2

theorem contDiff_volumeSquaredChord (p : E (n + 2)) : ContDiff ℝ ∞ (volumeSquaredChord p) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

/-- The chart computation gives the global intrinsic Laplacian on the
actual closed minimal hypersurface. -/
theorem isLaplacian_volumeSquaredChord (hM : Hypersurface M) (p : E (n + 2)) (hp : ‖p‖ = 1) :
    Green.IsLaplacian M (volumeSquaredChord p)
      (fun x => 2 * (n : ℝ) - (n : ℝ) * volumeSquaredChord p x) := by
  intro U X hX u hu
  have h_smooth : ContDiffAt ℝ 2 X u :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hu)).of_le (by simp)
  have h_mem : ∀ᶠ v in 𝓝 u, v ∈ U := hX.1.mem_nhds hu
  have h_sphere : ∀ᶠ v in 𝓝 u, ‖X v‖ = 1 :=
    h_mem.mono fun v hv =>
      hM.2.2.1 (X v) (Area.patch_image_subset hX (Subset.refl U) (mem_image_of_mem X hv))
  have h_min : sphericalMeanCurvature X u = 0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hX u hu
  exact localLaplacian_chord_sq h_smooth h_sphere (hX.2.2.1 u hu) h_min p hp

theorem surfaceGradient_volumeSquaredChord_norm_sq_le (hM : Hypersurface M)
    (p : E (n + 2)) {x : E (n + 2)} (hx : x ∈ M) :
    ‖surfaceGradient M (volumeSquaredChord p) x‖ ^ 2 ≤ 4 * volumeSquaredChord p x := by
  obtain ⟨U, X, hX, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  have h_grad :
      gradient (volumeSquaredChord p) (X u) = (2 : ℝ) • (X u - p) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left]
    have h_id : DifferentiableAt ℝ (id : E (n + 2) → E (n + 2)) (X u) := differentiableAt_id
    have h_diff := (hasStrictFDerivAt_norm_sq (X u - p)).hasFDerivAt.comp (X u)
      (h_id.hasFDerivAt.sub_const p)
    change HasFDerivAt (volumeSquaredChord p)
      ((2 • innerSL ℝ (X u - p)).comp (fderiv ℝ id (X u))) (X u) at h_diff
    rw [fderiv_id, ContinuousLinearMap.comp_id] at h_diff
    rw [h_diff.fderiv]
    simp [two_smul, inner_add_left, inner_sub_left]
  rw [surfaceGradient, surfaceTangent_eq_chart hX hu, h_grad, tangent]
  have h_bound := (LinearMap.range (fderiv ℝ X u).toLinearMap).norm_starProjection_apply_le
    ((2 : ℝ) • (X u - p))
  calc
    _ ≤ ‖(2 : ℝ) • (X u - p)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_bound _
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      unfold volumeSquaredChord
      ring

/-- The scalar chain rule commutes with orthogonal projection onto the
actual hypersurface tangent space. -/
theorem surfaceGradient_volume_comp_scalar
    (φ : ℝ → ℝ) (q : E (n + 2) → ℝ) (x : E (n + 2))
    (hφ : DifferentiableAt ℝ φ (q x)) (hq : DifferentiableAt ℝ q x) :
    surfaceGradient M (φ ∘ q) x = deriv φ (q x) • surfaceGradient M q x := by
  unfold surfaceGradient
  rw [← map_smul]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  rw [(hφ.hasDerivAt.comp_hasFDerivAt x hq.hasFDerivAt).fderiv]
  rfl

/-- The radial weak equation obtained by testing Green's identity with a
smooth scalar function of squared chord distance. A constant
multiplicative normalization of area is allowed, including zero. -/
theorem integral_volumeSquaredChord_radial_test (hM : Hypersurface M)
    (p : E (n + 2)) (hp : ‖p‖ = 1) (c : ℝ≥0∞)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let μ := c • surfaceMeasure M
    let q := volumeSquaredChord p
    (∫ x, φ (q x) * ((n : ℝ) * (2 - q x)) ∂μ) =
      -(∫ x, deriv φ (q x) * ‖surfaceGradient M q x‖ ^ 2 ∂μ) := by
  let q := volumeSquaredChord p
  let g := φ ∘ q
  let L (x : E (n + 2)) := 2 * (n : ℝ) - (n : ℝ) * q x
  have hq := contDiff_volumeSquaredChord p
  have hG : ContDiff ℝ ∞ g := hφ.comp hq
  have hL : Continuous L := continuous_const.sub (continuous_const.mul hq.continuous)
  have h_green := Green.green_first hM hq hL.continuousOn
    (isLaplacian_volumeSquaredChord hM p hp) hG
  have h_chain (x : E (n + 2)) :
      surfaceGradient M g x = deriv φ (q x) • surfaceGradient M q x := by
    exact surfaceGradient_volume_comp_scalar φ q x (hφ.differentiable (by simp) (q x))
      (hq.differentiable (by simp) x)
  unfold dirichletForm at h_green
  simp only [h_chain, real_inner_smul_right] at h_green
  change (∫ x, deriv φ (q x) * ⟪surfaceGradient M q x, surfaceGradient M q x⟫_ℝ ∂surfaceMeasure M) =
    -(∫ x, g x * L x ∂surfaceMeasure M) at h_green
  simp only [real_inner_self_eq_norm_sq] at h_green
  change (∫ x, φ (q x) * ((n : ℝ) * (2 - q x)) ∂(c • surfaceMeasure M)) =
    -(∫ x, deriv φ (q x) * ‖surfaceGradient M q x‖ ^ 2 ∂(c • surfaceMeasure M))
  have h_eq : (fun x => φ (q x) * ((n : ℝ) * (2 - q x))) = fun x => g x * L x := by
    funext x
    dsimp [g, L, Function.comp_def]
    ring
  rw [h_eq, integral_smul_measure, integral_smul_measure, h_green, smul_neg, neg_neg]

end YauGap.Sampling
