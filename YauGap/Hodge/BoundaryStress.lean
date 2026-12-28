module

public import YauGap.Hodge.MixedDivergence
public import YauGap.Geometry.ReillyIntrinsicBoundary
public import YauGap.Geometry.ReillyInterface

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- Across a minimal interface, equality of the scalar trace and of the round
Laplacian forces equality of the normal-normal Hessian component. The mixed
jump is the tangential derivative of the actual normal-charge jump. -/
theorem boundaryHessianNormalJump {X ν : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x)
    (hs : ∀ᶠ y in 𝓝 x, ‖X y‖=1) (himm : Function.Injective (fderiv ℝ X x))
    (hν : IsLocalUnitNormal X ν x) (hmin : sphericalMeanCurvature X x=0)
    {f g b : LocalAmbient n → ℝ} (hf : ContDiffAt ℝ 2 f (X x))
    (hg : ContDiffAt ℝ 2 g (X x)) (hb : DifferentiableAt ℝ b (X x))
    (hTrace : f ∘ X =ᶠ[𝓝 x] g ∘ X)
    (hL : roundTraceAtBoundary X ν f x = roundTraceAtBoundary X ν g x)
    (hCharge : normalDerivative X ν f - normalDerivative X ν g =ᶠ[𝓝 x] b ∘ X)
    {Y : LocalAmbient n} (hY : ⟪Y,X x⟫_ℝ=0) :
    roundHessian f (X x) Y (ν x)-roundHessian g (X x) Y (ν x) =
      fderiv ℝ (b ∘ X) x (tangentCoordinate X x Y) := by
  have hXd := hX.differentiableAt (by norm_num)
  obtain ⟨hνnorm,hνmem⟩ := hν.2.self_of_nhds
  have hMean := boundaryMeanCurvature_eq_zero_of_sphericalMeanCurvature hX hs himm hν hmin
  have hLL : localLaplacian X (f ∘ X) x = localLaplacian X (g ∘ X) x := localLaplacian_congr hTrace
  rw [roundTraceAtBoundary_eq hX hs himm hν hf,roundTraceAtBoundary_eq hX hs himm hν hg,
    hMean,zero_mul,add_zero,zero_mul,add_zero,hLL] at hL
  have hNN : roundHessian f (X x) (ν x) (ν x)=roundHessian g (X x) (ν x) (ν x) :=
    add_left_cancel hL
  let u := tangentCoordinate X x Y
  have hYdecomp : Y = fderiv ℝ X x u+⟪ν x,Y⟫_ℝ • ν x := by
    dsimp [u]
    rw [fderiv_tangentCoordinate]
    exact sphereTangent_decompose hXd hs himm hνnorm hνmem hY
  have horth : ⟪fderiv ℝ X x u,ν x⟫_ℝ=0 :=
    (Submodule.mem_orthogonal _ _).mp hνmem.1 _ ⟨u,rfl⟩
  have hfder : fderiv ℝ (f ∘ X) x = fderiv ℝ (g ∘ X) x := hTrace.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hf.differentiableAt (by simp)) hXd,
    fderiv_comp x (hg.differentiableAt (by simp)) hXd] at hfder
  have hNtan : ⟪X x,fderiv ℝ ν x u⟫_ℝ=0 := normalField_derivative_position_orthogonal hXd hν u
  have hNnorm := inner_position_derivative_eq_zero hν.1 (hν.2.mono fun _ hy => hy.1) u
  have hNdec := sphereTangent_decompose hXd hs himm hνnorm hνmem (real_inner_comm _ _ |>.trans hNtan)
  rw [hNnorm,zero_smul,add_zero] at hNdec
  have hDN : fderiv ℝ f (X x) (fderiv ℝ ν x u)= fderiv ℝ g (X x) (fderiv ℝ ν x u) := by
    have he := DFunLike.congr_fun hfder (tangentCoordinate X x (fderiv ℝ ν x u))
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,fderiv_tangentCoordinate,
      ← hNdec] at he
    exact he
  have hNormalDer (v : LocalModel n) : fderiv ℝ (normalDerivative X ν f) x v -
      fderiv ℝ (normalDerivative X ν g) x v = fderiv ℝ (b ∘ X) x v := by
    have hdf := differentiableAt_normalDerivative hXd hν.1 hf
    have hdg := differentiableAt_normalDerivative hXd hν.1 hg
    have he := hCharge.fderiv_eq (𝕜 := ℝ)
    rw [(hdf.hasFDerivAt.sub hdg.hasFDerivAt).fderiv] at he
    exact DFunLike.congr_fun he v
  conv_lhs => rw [hYdecomp,roundHessian_add_left,roundHessian_smul_left,
    roundHessian_add_left,roundHessian_smul_left,hNN,
    roundHessian_tangent_normal hXd hν.1 hf u horth,
    roundHessian_tangent_normal hXd hν.1 hg u horth,hDN]
  have h := hNormalDer u
  linarith only [h]

/-- Replace the mixed normal jump by the intrinsic gradient of the actual scalar
charge at a hypersurface point. -/
theorem boundaryHessianNormalJump_intrinsic (hM : Hypersurface M)
    {U : Set (LocalModel n)} {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hP : Patch M U X) (hx : x ∈ U) (hν : IsLocalUnitNormal X ν x)
    {f g b : LocalAmbient n → ℝ} (hf : ContDiffAt ℝ 2 f (X x))
    (hg : ContDiffAt ℝ 2 g (X x)) (hb : DifferentiableAt ℝ b (X x))
    (hTrace : f ∘ X =ᶠ[𝓝 x] g ∘ X)
    (hL : roundTraceAtBoundary X ν f x = roundTraceAtBoundary X ν g x)
    (hCharge : normalDerivative X ν f - normalDerivative X ν g =ᶠ[𝓝 x] b ∘ X)
    {Y : LocalAmbient n} (hY : ⟪Y,X x⟫_ℝ=0) :
    roundHessian f (X x) Y (ν x)-roundHessian g (X x) Y (ν x) =
      ⟪surfaceGradient M b (X x),Y⟫_ℝ := by
  have hX : ContDiffAt ℝ 2 X x := (hP.2.1.contDiffAt (hP.1.mem_nhds hx)).of_le (by simp)
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hP.1.mem_nhds hx
  have hs : ∀ᶠ y in 𝓝 x, ‖X y‖=1 :=
    hU.mono fun y hy => hM.2.2.1 _ (Area.patch_image_subset hP Subset.rfl ⟨y,hy,rfl⟩)
  have hmin : sphericalMeanCurvature X x=0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hP x hx
  rw [boundaryHessianNormalJump hX hs (hP.2.2.1 x hx) hν hmin hf hg hb hTrace hL hCharge hY,
    ← inner_surfaceGradient_chartDiff hP hx hb,fderiv_tangentCoordinate,
    surfaceGradient,surfaceTangent_eq_chart hP hx]
  change ⟪tangentProjection X x (gradient b (X x)),tangentProjection X x Y⟫_ℝ =
    ⟪tangentProjection X x (gradient b (X x)),Y⟫_ℝ
  rw [tangentProjection,Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm

end

end YauGap.Hodge
