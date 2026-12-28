module

public import YauGap.Sampling.VolumeMinimalChord
public import YauGap.Sampling.VolumeHeatScalarChain

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory Set YauGap.Geometry
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n+2))}

theorem isLaplacian_local_linear (hM : Hypersurface M) (b : E (n+2)) :
    Green.IsLaplacian M (fun y=>⟪b,y⟫_ℝ) (fun y=>-(n:ℝ)*⟪b,y⟫_ℝ) := by
  intro U X hX u hu
  have hd : ContDiffAt ℝ 2 X u :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hu)).of_le (by simp)
  have hunit : ∀ᶠ v in 𝓝 u, ‖X v‖ = 1 :=
    Filter.Eventually.mono (hX.1.mem_nhds hu) fun v hv =>
      hM.2.2.1 (X v) (Area.patch_image_subset hX (Subset.refl U) (mem_image_of_mem X hv))
  have hm : sphericalMeanCurvature X u=0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hX u hu
  have h:=localLaplacian_comp_linear hd (innerSL ℝ b)
  rw [(sphericalMeanCurvature_eq_zero_iff hd hunit (hX.2.2.1 u hu)).mp hm,
      map_smul] at h
  exact h

theorem local_surfaceGradient_linear (M : Set (E (n+2))) (b y : E (n+2)) :
    surfaceGradient M (fun y=>⟪b,y⟫_ℝ) y=surfaceTangent M y b := by
  unfold surfaceGradient
  congr 1
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left]
  exact DFunLike.congr_fun (innerSL ℝ b).hasFDerivAt.fderiv z

theorem local_surfaceGradient_chord (M : Set (E (n+2))) (p y : E (n+2)) :
    surfaceGradient M (volumeSquaredChord p) y=(2:ℝ) • surfaceTangent M y (y-p) := by
  unfold surfaceGradient
  rw [←map_smul]
  congr 1
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left,real_inner_smul_left]
  have h := (hasStrictFDerivAt_norm_sq (y-p)).hasFDerivAt.comp y
      (differentiableAt_id.hasFDerivAt.sub_const p)
  change HasFDerivAt (volumeSquaredChord p)
    ((2 • innerSL ℝ (y-p)).comp (fderiv ℝ id y)) y at h
  rw [fderiv_id,ContinuousLinearMap.comp_id] at h
  rw [h.fderiv]
  simp [inner_sub_left]

theorem local_surfaceGradient_product (M : Set (E (n+2))) (f g : E (n+2)→ℝ)
    (x : E (n+2)) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    surfaceGradient M (fun y=>f y*g y) x=f x • surfaceGradient M g x+g x • surfaceGradient M f x := by
  unfold surfaceGradient
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,inner_gradient_left]
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change (fderiv ℝ (f*g) x) v=_
  rw [h.fderiv]
  rfl

theorem local_surfaceTangent_pair (hM : Hypersurface M) {y : E (n+2)} (hy : y∈M)
    (b z : E (n+2)) :
    ⟪surfaceTangent M y b,surfaceTangent M y z⟫_ℝ=⟪b,surfaceTangent M y z⟫_ℝ := by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hX hu]
  unfold tangent
  rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (by simp)]

/-- The exact scalar identity behind the second row of radial cancellation.
No bound on the second fundamental form is used. -/
theorem local_radial_stationary_linear (hM : Hypersurface M)
    (p b : E (n+2)) (c : ℝ≥0∞) (A : ℝ→ℝ) (hA : ContDiff ℝ ∞ A) :
    let μ := c • surfaceMeasure M
    let q := volumeSquaredChord p
    (∫ y,2*deriv A (q y)*⟪b,surfaceTangent M y (y-p)⟫_ℝ ∂μ)=
      (n:ℝ)*∫ y,A (q y)*⟪b,y⟫_ℝ ∂μ := by
  let f : E (n+2)→ℝ := fun y=>⟪b,y⟫_ℝ
  let q := volumeSquaredChord p
  let g := A∘q
  have hf : ContDiff ℝ ∞ f := (innerSL ℝ b).contDiff
  have hq := contDiff_volumeSquaredChord p
  have hg := hA.comp hq
  have h := Green.green_first hM hf (continuous_const.mul
      (innerSL ℝ b).continuous).continuousOn
      (isLaplacian_local_linear hM b) hg
  unfold dirichletForm at h
  have he : (∫ y,⟪surfaceGradient M f y,surfaceGradient M g y⟫_ℝ ∂surfaceMeasure M)=
      ∫ y,2*deriv A (q y)*⟪b,surfaceTangent M y (y-p)⟫_ℝ ∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n] : Measure (E (n+2)))) hM.1.measurableSet] with y hy
    rw [local_surfaceGradient_linear,
      surfaceGradient_volume_comp_scalar A q y (hA.differentiable (by simp) (q y))
        (hq.differentiable (by simp) y),
      local_surfaceGradient_chord,smul_smul,real_inner_smul_right,
      local_surfaceTangent_pair hM hy]
    ring
  rw [he] at h
  have hR : (fun y:E (n+2)=>g y*(-(n:ℝ)*⟪b,y⟫_ℝ))=
      (fun y=>-(n:ℝ)*(A (q y)*⟪b,y⟫_ℝ)) := by funext y; dsimp [g,Function.comp_def];ring
  change _=-(∫ y,g y*(-(n:ℝ)*⟪b,y⟫_ℝ) ∂surfaceMeasure M) at h
  rw [hR,integral_const_mul,neg_mul,neg_neg] at h
  dsimp only
  rw [integral_smul_measure,integral_smul_measure,h,smul_eq_mul,smul_eq_mul]
  ring

/-- The exact scalar identity behind the third row: use the product of
a radial weight with a translated linear coordinate as a Green test. -/
theorem local_radial_stationary_mixed (hM : Hypersurface M)
    (p b : E (n+2)) (hp : ‖p‖=1) (c : ℝ≥0∞)
    (A : ℝ→ℝ) (hA : ContDiff ℝ ∞ A) :
    let μ := c • surfaceMeasure M
    let q := volumeSquaredChord p
    (∫ y,4*deriv A (q y)*⟪b,y-p⟫_ℝ*‖surfaceTangent M y (y-p)‖^2+
      2*A (q y)*⟪b,surfaceTangent M y (y-p)⟫_ℝ ∂μ)=
      -(∫ y,A (q y)*⟪b,y-p⟫_ℝ*((n:ℝ)*(2-q y)) ∂μ) := by
  let q := volumeSquaredChord p
  let f : E (n+2)→ℝ := fun y=>⟪b,y-p⟫_ℝ
  let g : E (n+2)→ℝ := fun y=>A (q y)*f y
  have hq := contDiff_volumeSquaredChord p
  have hf : ContDiff ℝ ∞ f := (innerSL ℝ b).contDiff.comp (contDiff_id.sub contDiff_const)
  have hAq := hA.comp hq
  have hg : ContDiff ℝ ∞ g := hAq.mul hf
  have h := Green.green_first hM hq
      (show ContinuousOn (fun y=>2*(n:ℝ)-(n:ℝ)*q y) M from
        (continuous_const.sub (continuous_const.mul hq.continuous)).continuousOn)
      (isLaplacian_volumeSquaredChord hM p hp) hg
  unfold dirichletForm at h
  have he : (∫ y,⟪surfaceGradient M q y,surfaceGradient M g y⟫_ℝ ∂surfaceMeasure M)=
      ∫ y,4*deriv A (q y)*⟪b,y-p⟫_ℝ*‖surfaceTangent M y (y-p)‖^2+
        2*A (q y)*⟪b,surfaceTangent M y (y-p)⟫_ℝ ∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n] : Measure (E (n+2)))) hM.1.measurableSet] with y hy
    have hF : surfaceGradient M f y=surfaceTangent M y b := by
      rw [show f=(fun y=>⟪b,y⟫_ℝ-⟪b,p⟫_ℝ) by funext y;exact inner_sub_right _ _ _,
        surfaceGradient_sub_const,local_surfaceGradient_linear]
    change ⟪surfaceGradient M q y,surfaceGradient M (fun y=>(A∘q) y*f y) y⟫_ℝ=_
    rw [local_surfaceGradient_product M _ _ y (hAq.differentiable (by simp) y)
      (hf.differentiable (by simp) y),hF,
      surfaceGradient_volume_comp_scalar A q y (hA.differentiable (by simp) (q y))
        (hq.differentiable (by simp) y),
      local_surfaceGradient_chord,inner_add_right]
    simp only [real_inner_smul_left,real_inner_smul_right,smul_smul,real_inner_self_eq_norm_sq]
    have hPair : ⟪surfaceTangent M y (y-p),surfaceTangent M y b⟫_ℝ=
        ⟪b,surfaceTangent M y (y-p)⟫_ℝ :=
      (real_inner_comm _ _).trans (local_surfaceTangent_pair hM hy b (y-p))
    rw [hPair]
    dsimp [f,q,Function.comp_def]
    ring
  rw [he] at h
  dsimp only
  rw [integral_smul_measure,integral_smul_measure,h,smul_neg]
  congr 2
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp [g,f,q]
  ring

end YauGap.Sampling
