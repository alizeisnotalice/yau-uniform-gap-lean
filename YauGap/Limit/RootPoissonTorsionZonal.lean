module
public import YauGap.Limit.RootPoissonTorsionCutoff
public import YauGap.Hodge.Green
public import YauGap.Geometry.ReillyRadialNormalization
public import YauGap.Geometry.ReillyHarmonicField

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Limit

def rootTorsionZonal {n:ℕ}(a:ℝ)(p q:LocalAmbient n):ℝ :=
  rootTorsionCutoff n a ((1+⟪p,q⟫_ℝ)/2)

theorem rootTorsionZonal_smooth {n:ℕ}{a:ℝ}(ha:a<1)(p:LocalAmbient n):
    ContDiff ℝ ∞ (rootTorsionZonal a p):=
  (rootTorsionCutoff_smooth n ha).comp ((contDiff_const.add (innerSL ℝ p).contDiff).div_const _)

theorem rootTorsionZonal_roundLaplacian {n:ℕ}{a:ℝ}(ha:a<1){p q:LocalAmbient n}
    (hp:‖p‖=1)(hq:‖q‖=1)(ht:(1+⟪p,q⟫_ℝ)/2<a):
    roundLaplacian (rootTorsionZonal a p) q=1:=by
  let g:=fun z:ℝ=>rootTorsionCutoff n a ((1+z)/2)
  have hg:ContDiff ℝ ∞ g:=(rootTorsionCutoff_smooth n ha).comp
    ((contDiff_const.add contDiff_id).div_const _)
  have hA (z:ℝ):HasDerivAt (fun z:ℝ=>(1+z)/2) (1/2) z:=by
    simpa using ((hasDerivAt_id z).const_add 1).div_const 2
  have h1:deriv g=fun z=>deriv (rootTorsionCutoff n a) ((1+z)/2)*(1/2):=by
    funext z
    exact (((rootTorsionCutoff_smooth n ha).differentiable (by simp) _).hasDerivAt.comp z (hA z)).deriv
  have h2(z:ℝ):deriv (deriv g) z=deriv (deriv (rootTorsionCutoff n a)) ((1+z)/2)*(1/4):=by
    rw [h1]
    have hd:=((contDiff_infty_iff_deriv.mp (rootTorsionCutoff_smooth n ha)).2.differentiable (by simp))
    have hh:=((hd _).hasDerivAt.comp z (hA z)).mul_const (1/2)
    change HasDerivAt (fun y=>deriv (rootTorsionCutoff n a) ((1+y)/2)*(1/2)) _ z at hh
    rw [hh.deriv]
    ring
  change roundLaplacian (fun y=>g ⟪p,y⟫_ℝ) q=1
  rw [roundLaplacian_zonal (hg.of_le (by simp)) hq,hp,one_pow,h2,h1]
  dsimp only
  rw [rootTorsionCutoff_deriv n ha ht,rootTorsionCutoff_second n ha ht]
  have H:=rootTorsion_ode n (ht.trans ha)
  convert H using 1 <;> ring

theorem rootTorsionZonal_laplacian {n:ℕ}{a:ℝ}(ha:a<1){p q:LocalAmbient n}
    (hp:‖p‖=1)(hq:‖q‖=1)(ht:(1+⟪p,q⟫_ℝ)/2<a):
    Laplacian.laplacian (radialExtension (rootTorsionZonal a p)) q=1:=by
  let f:=rootTorsionZonal a p
  let F:=radialExtension f
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hf:=rootTorsionZonal_smooth ha p
  have hF:ContDiffAt ℝ ∞ F q:=contDiffAt_radialExtension hq0 hf.contDiffAt
  have hD:=sphereDivergence_sphereProjectedGradient_of_radial hq (hF.of_le (by simp))
    (Eventually.of_forall (fderiv_radialExtension_self f))
  have hW: DifferentiableAt ℝ (sphereProjectedGradient F) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hF).differentiableAt (by simp)
  have hV: DifferentiableAt ℝ (roundGradient f) q :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hEq:∀ᶠ y in 𝓝 q, ‖y‖=1→sphereProjectedGradient F y-roundGradient f y=0:=by
    apply Eventually.of_forall
    intro y hy
    rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (fderiv_radialExtension_self f y),
      gradient_radialExtension_eq_sphereProjectedGradient hy (hf.differentiable (by simp) y)]
    exact sub_self _
  have h:=sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq (hW.sub hV) hEq
  change sphereDivergence (fun y=>sphereProjectedGradient F y-roundGradient f y) q=0 at h
  rw [sphereDivergence_sub hW hV,hD] at h
  exact (sub_eq_zero.mp h).trans (rootTorsionZonal_roundLaplacian ha hp hq ht)

end YauGap.Limit
