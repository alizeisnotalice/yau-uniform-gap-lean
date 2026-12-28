module

public import YauGap.Sampling.VolumeSphereSmooth

@[expose] public section

namespace YauGap.Sampling

open Filter Metric Set
open scoped Gradient InnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative of the normal graph chart at its center is the
inclusion of the orthogonal tangent hyperplane. -/
theorem fderiv_sphereVolumeChart_zero (x : F) :
    fderiv ℝ (sphereVolumeChart x) 0 = ((ℝ ∙ x)ᗮ : Submodule ℝ F).subtypeL := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  have h_sq : HasFDerivAt (fun u : T => ‖u‖ ^ 2) (0 : T →L[ℝ] ℝ) (0 : T) := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : T)).hasFDerivAt
  have h_arg : HasFDerivAt (fun u : T => 1 - ‖u‖ ^ 2) (0 : T →L[ℝ] ℝ) (0 : T) :=
    by simpa only [neg_zero] using h_sq.const_sub (1 : ℝ)
  have h_sqrt_raw := (Real.hasDerivAt_sqrt (x := 1) one_ne_zero).comp_hasFDerivAt_of_eq 0 h_arg (by simp)
  have h_sqrt : HasFDerivAt (fun u : T => Real.sqrt (1 - ‖u‖ ^ 2)) (0 : T →L[ℝ] ℝ) (0 : T) := by
    simpa only [smul_zero, Function.comp_def] using h_sqrt_raw
  have h_chart := (h_sqrt.smul_const x).add T.subtypeL.hasFDerivAt
  change fderiv ℝ (fun u : T => Real.sqrt (1 - ‖u‖ ^ 2) • x + (u : F)) 0 = T.subtypeL
  simpa only [ContinuousLinearMap.zero_smulRight, zero_add, Pi.add_def,
    Submodule.subtypeL_apply] using h_chart.fderiv

/-- Equal sphere restrictions have the same tangential gradient. The
proof tests their derivatives along the actual sphere chart; agreement
of ambient extensions off the sphere is unnecessary. -/
theorem sphereVolumeGradient_eq_of_eventuallyEq_on_sphere (x : F) (hx : ‖x‖ = 1)
    (a b : F → ℝ) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h_eq : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → a y = b y) :
    sphereVolumeGradient a x = sphereVolumeGradient b x := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
  let C := sphereVolumeChart x
  have hC₀ : C 0 = x := sphereVolumeChart_zero x
  have hd : DifferentiableAt ℝ C 0 := (contDiffAt_sphereVolumeChart x 0 (by simp)).differentiableAt (by simp)
  have hC_tendsto : Tendsto C (𝓝 0) (𝓝 x) := by
    have h := hd.continuousAt.tendsto
    rwa [hC₀] at h
  have hCd : fderiv ℝ C 0 = T.subtypeL := fderiv_sphereVolumeChart_zero x
  have h_Cnorm : ∀ᶠ v : T in 𝓝 0, ‖C v‖ = 1 := by
    filter_upwards [ball_mem_nhds (0 : T) zero_lt_one] with u hu
    exact norm_sphereVolumeChart_eq_one x hx u (by simpa only [dist_zero_right] using (mem_ball.1 hu).le)
  have h_comp : a ∘ C =ᶠ[𝓝 0] b ∘ C := by
    filter_upwards [hC_tendsto.eventually h_eq, h_Cnorm] with u hu hu_norm
    exact hu hu_norm
  have h_fderiv := h_comp.fderiv_eq (𝕜 := ℝ)
  have h_a : HasFDerivAt (a ∘ C) ((fderiv ℝ a x).comp T.subtypeL) 0 := by
    have ha' : DifferentiableAt ℝ a (C 0) := by rwa [hC₀]
    have h_raw := ha'.hasFDerivAt.comp (0 : T) hd.hasFDerivAt
    simpa only [hC₀, hCd] using h_raw
  have h_b : HasFDerivAt (b ∘ C) ((fderiv ℝ b x).comp T.subtypeL) 0 := by
    have hb' : DifferentiableAt ℝ b (C 0) := by rwa [hC₀]
    have h_raw := hb'.hasFDerivAt.comp (0 : T) hd.hasFDerivAt
    simpa only [hC₀, hCd] using h_raw
  rw [h_a.fderiv, h_b.fderiv] at h_fderiv
  let d := sphereVolumeGradient a x - sphereVolumeGradient b x
  have h_orth' (f : F → ℝ) : ⟪x, sphereVolumeGradient f x⟫_ℝ = 0 := by
    rw [sphereVolumeGradient, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hx, one_pow, mul_one, real_inner_comm, sub_self]
  have h_orth : ⟪x, d⟫_ℝ = 0 := by dsimp only [d]; rw [inner_sub_right, h_orth', h_orth', sub_self]
  let v : T := ⟨d, Submodule.mem_orthogonal_singleton_iff_inner_right.2 h_orth⟩
  have h_apply := DFunLike.congr_fun h_fderiv v
  change fderiv ℝ a x d = fderiv ℝ b x d at h_apply
  have hd_sq : ‖d‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪sphereVolumeGradient a x - sphereVolumeGradient b x, d⟫_ℝ = 0
    simp only [sphereVolumeGradient, inner_sub_left, real_inner_smul_left, h_orth, mul_zero,
      sub_zero, inner_gradient_left, h_apply, sub_self]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg d]))

end YauGap.Sampling
