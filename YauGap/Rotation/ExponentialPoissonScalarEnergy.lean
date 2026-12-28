module
public import YauGap.Rotation.ExponentialPoissonScalarWeak

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "vol" => YauGap.Harmonic.sphereVolume n

theorem normalized_poisson_scalar_energy {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M):
    (∫x:S,‖poissonVectorField M c f x‖^2∂ρ)+d*(∫x:S,poissonScalarField M c f x∂ρ)=
      ∫x:S,b x*poissonScalarField M c f x∂sphericalSurfaceMeasure M:=by
  classical
  let B(s:Bool)(q:V):V:=f s q • sphereProjectedGradient (f s) q
  have hB(s:Bool)(q:V)(hq:q∈closure (YauGap.Separation.region M c s)):ContDiffAt ℝ ∞ (B s) q:=
    (hf s q hq).smul (contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq))
  have hBt(s:Bool)(q:V)(hq:‖q‖=1):⟪q,B s q⟫_ℝ=0:=by
    unfold B
    rw [real_inner_smul_right,inner_sphereProjectedGradient_position hq,mul_zero]
  have hSt:=integral_sphereRegions_stokes hM hc hB hBt (g:=fun _=>1) contDiff_const
  have hConst:fderiv ℝ (fun _ : V=>(1:ℝ))=0:=funext fun q=>(hasFDerivAt_const (𝕜:=ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  let F(q:V):ℝ:=glueSphereRegions M c f q
  let p(q:V):ℝ:=‖glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q‖^2
  have hcD(s:Bool)(q:V)(hq:q∈YauGap.Separation.region M c s):glueSphereRegions M c (sphereDivergence∘B) q=p q+d*F q:=by
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (YauGap.Separation.region_subset M c s hq).1
    unfold F p
    rw [eqOn_glueSphereRegions (sphereDivergence∘B) s hq,eqOn_glueSphereRegions f s hq,
      eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) s hq]
    change sphereDivergence (fun y=>f s y • sphereProjectedGradient (f s) y) q=_
    rw [sphereDivergence_smul ((contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q (subset_closure hq))).differentiableAt (by simp))
      ((hf s q (subset_closure hq)).differentiableAt (by simp))
      ((real_inner_comm _ _).trans (inner_sphereProjectedGradient_position hq1)),
      sphereDivergence_sphereProjectedGradient_of_radial hq1 ((hf s q (subset_closure hq)).of_le (by simp))
        (hE s q (subset_closure hq)),hL s q hq,radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq1]
    change f s q*d+fderiv ℝ (f s) q (sphereProjectedGradient (f s) q)=‖sphereProjectedGradient (f s) q‖^2+d*f s q
    rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (hE s q (subset_closure hq)).self_of_nhds,←inner_gradient_left,real_inner_self_eq_norm_sq]
    ring
  have hBulk:EqOn (glueSphereRegions M c (sphereDivergence∘B)) (fun q=>p q+d*F q) (sphere 0 1\M):=by
    intro q hq
    have hq':q∈YauGap.Separation.region M c false∪YauGap.Separation.region M c true:=by rwa [YauGap.Separation.region_union]
    exact hq'.elim (hcD false q) (hcD true q)
  have hFlux:EqOn (sphereRegionJump M c B) (fun q=>b q*a q) M:=by
    intro q hq
    have hOrth:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hq).2.2.1
    change ⟪f false q • roundGradient (f false) q-f true q • roundGradient (f true) q,outwardSphereNormal M c q⟫_ℝ=b q*a q
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hTrace false hq,hTrace true hq,
      inner_roundGradient_of_tangent _ hOrth,inner_roundGradient_of_tangent _ hOrth,hCharge hq,sphereTraceCharge,map_neg]
    ring
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet hFlux,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at hSt
  have hFi:Integrable F vol:=by
    have H:=integrableOn_glueSphereRegions hM hc (fun s q hq=>(hf s q hq).continuousAt.continuousWithinAt)
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    exact H
  have hpc(s:Bool):ContinuousOn (fun q=>‖radialTangentField (gradient (f s)) q‖^2)
      (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqS
    have hq0:q≠0:=by intro h; simp [h] at hq1
    have H:ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
      apply contDiffAt_radialTangentField hq0
      rw [radialRetraction_eq_self_of_norm_eq_one hq1]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (H.continuousAt.norm.pow 2).continuousWithinAt
  have hpi:Integrable p vol:=by
    have H:=integrableOn_glueSphereRegions hM hc hpc
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    exact H.congr (ae_of_all _ fun q=>by unfold p glueSphereRegions Set.piecewise;split <;> rfl)
  have hBai:Integrable (fun q=>b q*a q) (surfaceMeasure M):=surface_integrable_of_continuousOn hM
    (hb.continuous.mul ha.continuous).continuousOn
  change (∫q,p q+d*F q∂vol)=∫q,b q*a q∂surfaceMeasure M at hSt
  rw [integral_add hpi (hFi.const_mul d),integral_const_mul] at hSt
  have hEq:(∫x:S,b x*poissonScalarField M c f x∂sphericalSurfaceMeasure M)=
      ∫x:S,b x*a x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    have hNot:(x:V)∉YauGap.Separation.region M c false:=fun h=>((YauGap.Separation.region_subset M c false) h).2 hx
    rw [poissonScalarField,glueSphereRegions,piecewise_eq_of_notMem _ _ _ hNot,hTrace true hx]
  rw [hEq]
  change (∫x:S,p x∂ρ)+d*(∫x:S,F x∂ρ)=_
  rw [integral_sphericalProbability_ambient_ae p hpi.aestronglyMeasurable,integral_sphericalProbability_ambient_ae F hFi.aestronglyMeasurable,
    integral_sphericalSurfaceMeasure_ae hM _ hBai.aestronglyMeasurable,←hSt]
  ring

end YauGap.Rotation
