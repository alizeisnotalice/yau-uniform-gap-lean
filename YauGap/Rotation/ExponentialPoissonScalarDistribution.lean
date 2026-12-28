module
public import YauGap.Rotation.ExponentialScalarSmoothPair
public import YauGap.Hodge.LaplaceRange

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem sphereDivergence_radial_roundGradient {g:V→ℝ}(hg:ContDiff ℝ ∞ g){q:V}(hq:‖q‖=1):
    sphereDivergence (radialTangentField (roundGradient g)) q=roundLaplacian g q:=by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hR:ContDiffAt ℝ ∞ (radialTangentField (roundGradient g)) q:=
    contDiffAt_radialTangentField hq0 (contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt)
  have hG:ContDiffAt ℝ ∞ (roundGradient g) q:=contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt
  have hEq:∀ᶠ y in 𝓝 q,‖y‖=1→ radialTangentField (roundGradient g) y-roundGradient g y=0:=
    Eventually.of_forall fun y hy=>by
      have he:radialTangentField (roundGradient g) y=roundGradient g y:=radialTangentField_of_tangent_on_sphere (W:=roundGradient g) hy (inner_sphereProjectedGradient_position hy)
      rw [he,sub_self]
  have h:=sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    ((hR.sub hG).differentiableAt (by simp)) hEq
  rw [sphereDivergence_sub (hR.differentiableAt (by simp)) (hG.differentiableAt (by simp))] at h
  exact sub_eq_zero.mp h

/-- Literal compensated Poisson distribution for the actual continuous
glued potential on the entire normalized round sphere. -/
theorem normalized_poisson_scalar_distribution {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(hb:ContDiff ℝ ∞ b)(hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ):
    (∫x:S,poissonScalarField M c f x*(-roundLaplacian φ x)∂ρ)=
      (∫x:S,b x*φ x∂sphericalSurfaceMeasure M)-d*(∫x:S,φ x∂ρ):=by
  have hSmooth:ContDiff ℝ ∞ (roundGradient φ):=contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
  have hGrad:=normalized_poisson_scalar_gradient hM hc hf hTrace hSmooth
    (fun q hq=>inner_sphereProjectedGradient_position hq)
  have hD:(∫x:S,poissonScalarField M c f x*sphereDivergence (radialTangentField (roundGradient φ)) x∂ρ)=
      ∫x:S,poissonScalarField M c f x*roundLaplacian φ x∂ρ:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change poissonScalarField M c f x*sphereDivergence (radialTangentField (roundGradient φ)) x=_
      rw [sphereDivergence_radial_roundGradient hφ (mem_sphere_zero_iff_norm.mp x.property)]
  rw [hD] at hGrad
  have hWeak:=normalized_poisson_scalar_weak hM hc hf hE hL hb hCharge hφ
  simp_rw [mul_neg,integral_neg]
  linarith only [hWeak,hGrad]

theorem gradient_comp_isometry (e:V≃ₗᵢ[ℝ]V){φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ)(q:V):
    gradient (φ∘e) q=e.symm (gradient φ (e q)):=by
  apply (ext_inner_left ℝ)
  intro v
  calc
    ⟪v,gradient (φ∘e) q⟫_ℝ=fderiv ℝ (φ∘e) q v:=inner_gradient_right
    _=fderiv ℝ φ (e q) (e v):=by
      have h:= (hφ.differentiable (by simp) (e q)).hasFDerivAt.comp q e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      have he:=congrArg (fun L:V→L[ℝ]ℝ=>L v) h.fderiv
      exact he
    _=⟪e v,gradient φ (e q)⟫_ℝ:=inner_gradient_right.symm
    _=_:=by rw [←e.inner_map_map v (e.symm (gradient φ (e q))),e.apply_symm_apply]

theorem roundGradient_comp_isometry (e:V≃ₗᵢ[ℝ]V){φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ):
    roundGradient (φ∘e)=rotateVector e.symm (roundGradient φ):=by
  funext q
  unfold roundGradient rotateVector
  rw [gradient_comp_isometry e hφ,LinearIsometryEquiv.symm_symm]
  have hh:=roundProjection_rotation e.symm (e q) (gradient φ (e q))
  rw [e.symm_apply_apply] at hh
  exact hh

theorem roundLaplacian_comp_isometry (e:V≃ₗᵢ[ℝ]V){φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ){q:V}(hq:‖q‖=1):
    roundLaplacian (φ∘e) q=roundLaplacian φ (e q):=by
  have hSmooth:ContDiff ℝ ∞ (φ∘e):=hφ.comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hG:ContDiff ℝ ∞ (roundGradient φ):=contDiff_iff_contDiffAt.mpr fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
  rw [←sphereDivergence_radial_roundGradient hSmooth hq,←sphereDivergence_radial_roundGradient hφ ((e.norm_map q).trans hq),
    roundGradient_comp_isometry e hφ]
  have h:=sphereDivergence_radial_rotate e.symm hG (q:=e q) ((e.norm_map q).trans hq)
  simpa only [e.symm_apply_apply] using h

end YauGap.Rotation
