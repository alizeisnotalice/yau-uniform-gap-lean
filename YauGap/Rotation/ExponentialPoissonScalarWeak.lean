module
public import YauGap.Rotation.ExponentialPoissonChargeMass
public import YauGap.Hodge.Green

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "vol" => YauGap.Harmonic.sphereVolume n

def poissonScalarField (M:Set V)(c:YauGap.Separation.Round n→Bool)(f:Bool→V→ℝ)(x:S):ℝ:=
  glueSphereRegions M c f x

theorem poissonScalar_measurable_bounded {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q):
    Measurable (poissonScalarField M c f) ∧ ∃ C:ℝ,0≤C∧∀x:S,‖poissonScalarField M c f x‖≤C:=
  gluedSphere_measurable_bounded hM hc (fun s q hq=>(hf s q hq).continuousAt.continuousWithinAt)

/-- Actual compensated scalar Poisson equation against every smooth scalar
test, from chamber Stokes. -/
theorem normalized_poisson_scalar_weak {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {g:V→ℝ}(hg:ContDiff ℝ ∞ g):
    (∫x:S,⟪poissonVectorField M c f x,roundGradient g x⟫_ℝ∂ρ)+d*(∫x:S,g x∂ρ)=
      ∫x:S,b x*g x∂sphericalSurfaceMeasure M:=by
  let B:=sphereProjectedGradient ∘ f
  have hB(s:Bool)(q:V)(hq:q∈closure (YauGap.Separation.region M c s)):
      ContDiffAt ℝ ∞ (B s) q:=contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq)
  have hSt:=integral_sphereRegions_stokes hM hc hB (fun _ _ hq=>inner_sphereProjectedGradient_position hq) hg
  let P(q:V):ℝ:=⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,roundGradient g q⟫_ℝ
  have hSide(s:Bool)(q:V)(hq:q∈YauGap.Separation.region M c s):
      sphereDivergenceTest (glueSphereRegions M c B)
        (glueSphereRegions M c (sphereDivergence∘B)) g q=P q+d*g q:=by
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (YauGap.Separation.region_subset M c s hq).1
    unfold P
    rw [sphereDivergenceTest,eqOn_glueSphereRegions B s hq,eqOn_glueSphereRegions (sphereDivergence∘B) s hq,
      eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) s hq]
    change g q*sphereDivergence (sphereProjectedGradient (f s)) q+
      fderiv ℝ g q (sphereProjectedGradient (f s) q)=
      ⟪radialTangentField (gradient (f s)) q,roundGradient g q⟫_ℝ+d*g q
    rw [sphereDivergence_sphereProjectedGradient_of_radial hq1 ((hf s q (subset_closure hq)).of_le (by simp))
      (hE s q (subset_closure hq)),hL s q hq,radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq1,
      ←inner_gradient_left]
    change g q*d+⟪gradient g q,sphereProjectedGradient (f s) q⟫_ℝ=
      ⟪sphereProjectedGradient (f s) q,roundGradient g q⟫_ℝ+d*g q
    have hG:⟪sphereProjectedGradient (f s) q,roundGradient g q⟫_ℝ=
        ⟪gradient g q,sphereProjectedGradient (f s) q⟫_ℝ:=
      (real_inner_comm _ _).trans ((inner_roundGradient_of_tangent g (inner_sphereProjectedGradient_position hq1)).trans (show ⟪gradient g q,sphereProjectedGradient (f s) q⟫_ℝ=fderiv ℝ g q (sphereProjectedGradient (f s) q) from inner_gradient_left).symm)
    rw [hG]
    ring
  have hBulk:EqOn (sphereDivergenceTest (glueSphereRegions M c B) (glueSphereRegions M c (sphereDivergence∘B)) g)
      (fun q=>P q+d*g q) (sphere 0 1\M):=by
    intro q hq
    have hq':q∈YauGap.Separation.region M c false∪YauGap.Separation.region M c true:=by rwa [YauGap.Separation.region_union]
    exact hq'.elim (hSide false q) (hSide true q)
  have hFlux:EqOn (fun q=>g q*sphereRegionJump M c B q) (fun q=>b q*g q) M:=by
    intro q hq
    have hOrth:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hq).2.2.1
    change g q*⟪roundGradient (f false) q-roundGradient (f true) q,outwardSphereNormal M c q⟫_ℝ=b q*g q
    rw [hCharge hq,inner_sub_left,inner_roundGradient_of_tangent _ hOrth,inner_roundGradient_of_tangent _ hOrth,sphereTraceCharge,map_neg]
    ring
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet hFlux,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at hSt
  have hPc(s:Bool):ContinuousOn (fun q=>⟪radialTangentField (gradient (f s)) q,roundGradient g q⟫_ℝ)
      (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqS
    have hq0:q≠0:=by intro h; simp [h] at hq1
    have H:ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
      apply contDiffAt_radialTangentField hq0
      rw [radialRetraction_eq_self_of_norm_eq_one hq1]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (H.continuousAt.inner (contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt).continuousAt).continuousWithinAt
  have hPi:Integrable P vol:=by
    have H:=integrableOn_glueSphereRegions hM hc hPc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    exact H.congr (ae_of_all _ fun q=>by unfold P glueSphereRegions Set.piecewise;split <;> rfl)
  have hgi:Integrable g vol:=YauGap.Harmonic.integrable_sphereVolume_of_continuous hg.continuous
  have hBgi:Integrable (fun q=>b q*g q) (surfaceMeasure M):=surface_integrable_of_continuousOn hM
    (hb.continuous.mul hg.continuous).continuousOn
  change (∫q,P q+d*g q∂vol)=∫q,b q*g q∂surfaceMeasure M at hSt
  rw [integral_add hPi (hgi.const_mul d),integral_const_mul] at hSt
  change (∫x:S,P x∂ρ)+d*(∫x:S,g x∂ρ)=_
  rw [integral_sphericalProbability_ambient_ae P hPi.aestronglyMeasurable,integral_sphericalProbability_ambient_ae g hgi.aestronglyMeasurable,
    integral_sphericalSurfaceMeasure_ae hM _ hBgi.aestronglyMeasurable,←hSt]
  ring

end YauGap.Rotation
